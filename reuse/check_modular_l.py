"""Check the vendored weight-two cusp-form L-function proof within `lake env`."""

from pathlib import Path
import os
import re
import subprocess
from tempfile import TemporaryDirectory


reuse = Path(__file__).resolve().parent
vendor = reuse / "TauCetiLFunction"
modules = {
    path.relative_to(vendor).as_posix().removesuffix(".lean").replace("/", "."): path
    for path in vendor.rglob("*.lean")
}
assert "TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation" in modules
import_line = r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)"
deps = {
    name: set(re.findall(import_line, path.read_text(encoding="utf-8-sig"), re.M)) & modules.keys()
    for name, path in modules.items()
}
with TemporaryDirectory(prefix="abc-modular-l-") as target:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [target, os.getenv("LEAN_PATH")])))

    checked = set()
    while len(checked) < len(modules):
        ready = sorted(name for name in modules if name not in checked and deps[name] <= checked)
        assert ready, "Cycle in the vendored TauCeti import closure"
        for name in ready:
            path = modules[name]
            output = (Path(target) / path.relative_to(vendor)).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-j1", "-o", str(output), str(path)],
                           cwd=vendor, env=env, check=True)
        checked.update(ready)
    print(f"Verified {len(checked)} TauCeti modular L-function modules.", flush=True)
    for bridge in ["ModularLBridge.lean", "EllipticTwistGrowthBridge.lean"]:
        expected = re.findall(r"^#print axioms (\S+)", (reuse / bridge).read_text(encoding="utf-8"), re.M)
        assert expected
        run = subprocess.run(["lean", "-j1", "-DwarningAsError=true", str(reuse / bridge)],
                             cwd=reuse.parent, env=env, text=True, encoding="utf-8", capture_output=True)
        print(run.stdout, end="")
        print(run.stderr, end="")
        run.check_returncode()
        axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", run.stdout)
        names = re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)", run.stdout)
        assert len(names) == len(expected)
        assert all(any(name == decl or name.endswith("." + decl) for name in names) for decl in expected)
        assert all(set(re.split(r",\s*", row.strip())) <= {"propext", "Classical.choice", "Quot.sound"}
                   for row in axioms)

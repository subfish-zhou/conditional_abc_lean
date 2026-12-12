"""Compile the vendored Bochner proof and its adapter within `lake env`."""

from pathlib import Path
import os
import re
import subprocess

reuse = Path(__file__).resolve().parent
vendor = reuse / "lean-SCV"
modules = {
    path.relative_to(vendor).as_posix().removesuffix(".lean").replace("/", "."): path
    for path in vendor.rglob("*.lean")
}
assert "SeveralComplexVariables.TubeDomain.Bochner" in modules
deps = {
    name: {
        dependency for dependency in re.findall(
            r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)",
            path.read_text(encoding="utf-8-sig"),
            re.M,
        )
        if dependency in modules
    }
    for name, path in modules.items()
}
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join(
    [str(vendor), *(path for path in env.get("LEAN_PATH", "").split(os.pathsep) if path)]
)
checked = set()
while len(checked) < len(modules):
    ready = sorted(name for name in modules if name not in checked and deps[name] <= checked)
    assert ready, "Cycle in the vendored import closure"
    for name in ready:
        path = modules[name]
        subprocess.run(
            ["lean", "-o", str(path.with_suffix(".olean")), str(path)],
            cwd=vendor, env=env, check=True,
        )
    checked.update(ready)

subprocess.run(
    ["lean", str(reuse / "BochnerBridge.lean")], cwd=reuse.parent, env=env, check=True,
)

"""Check the TauCeti Tate algorithm and both reduction bridges within `lake env`."""

from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess


def main():
    reuse = Path(__file__).resolve().parent
    source = reuse / "TauCeti"
    modules = {
        path.relative_to(source).as_posix().removesuffix(".lean").replace("/", "."): path
        for path in source.rglob("*.lean")
    }
    targets = (
        "TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Conductor",
        "TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LocalIndex",
    )
    for name in targets:
        if name not in modules:
            raise RuntimeError(f"Missing vendored module {name}")

    dependencies = {
        name: {
            dependency for dependency in re.findall(
                r"^\s*(?:(?:public|private|meta)\s+)*import\s+(TauCeti\.[\w.]+)",
                path.read_text(encoding="utf-8-sig"),
                re.M,
            )
        }
        for name, path in modules.items()
    }
    with TemporaryDirectory() as temporary:
        build = Path(temporary)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            [str(build), *(str((Path.cwd() / path).resolve())
                           for path in env.get("LEAN_PATH", "").split(os.pathsep) if path)]
        )

        def compile_module(name):
            path = modules[name]
            target = (build / path.relative_to(source)).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(
                ["lean", "-j1", "-o", str(target), str(path.relative_to(source))],
                cwd=source, env=env, check=True,
            )

        checked = set()
        while len(checked) < len(modules):
            ready = sorted(name for name in modules if name not in checked
                           and dependencies[name] <= checked)
            if not ready:
                raise RuntimeError(f"Missing or cyclic imports: {sorted(modules.keys() - checked)}")
            for name in ready:
                compile_module(name)
            checked.update(ready)

        for module, expected_checks in (("FreyTateBridge", 3), ("CanonicalReductionBridge", 4)):
            run = subprocess.run(
                ["lean", "-j1", "-DwarningAsError=true", "-o", str(build / f"{module}.olean"),
                 str(reuse / f"{module}.lean")],
                cwd=reuse.parent, env=env, text=True, encoding="utf-8", capture_output=True,
            )
            print(run.stdout, end="")
            print(run.stderr, end="")
            run.check_returncode()
            axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", run.stdout)
            assert len(axioms) == expected_checks
            assert all(set(re.split(r",\s*", row.strip())) <= {"propext", "Classical.choice", "Quot.sound"}
                       for row in axioms)


if __name__ == "__main__":
    main()

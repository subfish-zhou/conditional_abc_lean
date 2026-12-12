"""Build the two vendored Dirichlet-character proofs and check their adapters."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


reuse = Path(__file__).resolve().parent
project = reuse.parent
gauss = reuse / "real-dirichlet-dbn-gauss"
tau = reuse / "TauCeti"
gauss_modules = (
    "GaussSupport",
    "GenChi4",
    "GaussQuad",
    "GaussPrime",
    "GaussCRT",
    "GaussPow",
    "GaussTwo",
    "GaussSign",
)


with TemporaryDirectory(prefix="abc-dirichlet-") as temporary:
    compiled = Path(temporary)
    env = os.environ.copy()
    previous_path = env.get("LEAN_PATH", "").split(os.pathsep)
    env["LEAN_PATH"] = os.pathsep.join(
        [str(compiled), str(project), *(path for path in previous_path if path)]
    )

    def check(module: Path, root: Path, *, strict: bool = False) -> None:
        output = (compiled / module).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        command = ["lean"]
        if strict:
            command.append("-DwarningAsError=true")
        command.extend(["-o", str(output), str(module)])
        subprocess.run(command, cwd=root, env=env, check=True)

    for name in gauss_modules:
        check(Path(name + ".lean"), gauss)
    check(Path("TauCeti/NumberTheory/DirichletCharacter/Conductor.lean"), tau, strict=True)
    check(Path("CoprimeDirichletProduct.lean"), reuse, strict=True)
    check(Path("SquarefreeJacobiChar.lean"), reuse, strict=True)
    check(Path("DirichletGaussBridge.lean"), reuse, strict=True)
    check(Path("JacobiSquareClasses.lean"), reuse, strict=True)
    check(Path("PrimitiveJacobiTwist.lean"), reuse, strict=True)
    check(Path("SquareClassGroup.lean"), reuse, strict=True)
    check(Path("JacobiReflectionMatrix.lean"), reuse, strict=True)

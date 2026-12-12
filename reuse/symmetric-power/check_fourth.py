"""Check the squarefree-conductor specialization of Li–Liu–Zhai Lemma 3.3."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


PROOF_SHA = "22db23177e03d6cee4813de1eb7b0faaf99216fed1b5caf252be6a9c003753a7"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-lib", type=Path, action="append",
                        help="regenerate from compiled pinned PaperLib and TauCeti; repeat for separate roots")
    parser.add_argument("--export", type=Path,
                        help="write the full dependency closure and replay it from an empty environment")
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    project = source.parent.parent
    paths = os.environ.get("LEAN_PATH")
    if not paths:
        parser.error("run with lake env python in the ABC project")
    bindir = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=project,
                                          text=True).strip()) / "bin"
    with tempfile.TemporaryDirectory(prefix="abc-sym4-") as tmp:
        stage = Path(tmp)
        proof = stage / "fourth.ndjson"

        def check_module(file, env):
            subprocess.run([str(bindir / "lean"), "-j", "2", "-DwarningAsError=true",
                            "-R", str(file.parent), "-o", str(stage / (file.stem + ".olean")),
                            str(file)], cwd=project, env=env, check=True)

        if args.native_lib:
            abc_lib = (project / ".lake/build/lib/lean").resolve()
            common = [path for path in paths.split(os.pathsep) if Path(path).resolve() != abc_lib]
            native = dict(os.environ, LEAN_PATH=os.pathsep.join(
                [str(stage), *(str(path.resolve()) for path in args.native_lib), *common]))
            for name in ["NativeSquarefreeFourth", "NativeSquarefreeAtConductor"]:
                check_module(source / (name + ".lean"), native)
            with proof.open("wb") as output:
                subprocess.run([str(bindir / "lean"), "--run", str(source / "ExportSquarefreeFourth.lean")],
                               cwd=project, env=native, stdout=output, check=True)
        else:
            with gzip.open(source / "native-fourth.ndjson.gz", "rb") as data, proof.open("wb") as out:
                shutil.copyfileobj(data, out)
            with proof.open("rb") as data:
                if hashlib.file_digest(data, "sha256").hexdigest() != PROOF_SHA:
                    raise ValueError("the upstream proof digest does not match")

        env = dict(os.environ, LEAN_PATH=str(stage) + os.pathsep + paths, ABC_FOURTH_SLICE=str(proof))
        check_module(source.parent / "paperlib/ImportNativeSlice.lean", env)
        check_module(source / "SquarefreeResidue.lean", env)
        subprocess.run([str(bindir / "leanchecker"), "--verbose", "SquarefreeResidue"],
                       cwd=project, env=env, check=True)
        if args.export:
            path = args.export.resolve()
            names = ["AbcLFunctions.TateLevelFrickeForms." + stem for stem in
                     ["residue_lower_squarefree", "residue_lower_squarefree_iStarZeroTwist",
                      "residue_lower_with_squarefree_conductor_twist",
                      "residue_lower_frey_of_sixteen_dvd", "theorem1_3_via_squarefree_twists",
                      "residue_lower_with_squarefree_conductor_twist_of_modularity",
                      "theorem1_3_of_exact_modularity", "paper_theorem1_3_from_hypotheses"]]
            with path.open("wb") as output:
                subprocess.run([str(bindir / "leanexport"), "SquarefreeResidue", "--", *names],
                               cwd=project, env=env, stdout=output, check=True)
            subprocess.run([str(bindir / "leanchecker"), "--from-export", str(path)],
                           cwd=project, env=env, check=True)


if __name__ == "__main__":
    main()

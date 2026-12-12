"""Verify the PaperLib modularity corollary in the ABC project's own environment."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

SLICE_SHA256 = "fbb071db4123edb89ec6222d15b56cca81542477f9cccef9f590a4e8e314cc91"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paperlib-lib", type=Path,
                        help="regenerate the proof from the pinned compiled PaperLib")
    parser.add_argument("--tau-lib", type=Path,
                        help="matching TauCeti library for proof regeneration")
    parser.add_argument("--export", type=Path,
                        help="also write and independently check a full proof export")
    args = parser.parse_args()
    if bool(args.paperlib_lib) != bool(args.tau_lib):
        parser.error("regeneration requires both upstream library directories")
    libpath = os.environ.get("LEAN_PATH")
    if not libpath:
        parser.error("run with lake env python from the ABC project")

    source = Path(__file__).resolve().parent
    project = source.parent.parent
    abc_lib = (project / ".lake/build/lib/lean").resolve()
    bin_dir = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=project,
                                            text=True).strip()) / "bin"
    with tempfile.TemporaryDirectory(prefix="abc-fricke-") as tmp:
        stage = Path(tmp)
        proof = stage / "native-fricke.ndjson"
        if args.paperlib_lib:
            shared = [p for p in libpath.split(os.pathsep) if Path(p).resolve() != abc_lib]
            native_paths = [str(stage), str(args.paperlib_lib.resolve()),
                            str(args.tau_lib.resolve()), *shared]
            native_env = dict(os.environ, LEAN_PATH=os.pathsep.join(native_paths))
            subprocess.run([str(bin_dir / "lean"), "-R", str(source), "-o",
                            str(stage / "NativeFricke.olean"), str(source / "NativeFricke.lean")],
                           cwd=project, env=native_env, check=True)
            with proof.open("wb") as out:
                subprocess.run([str(bin_dir / "lean"), "--run", str(source / "ExportNativeSlice.lean")],
                               cwd=project, env=native_env, stdout=out, check=True)
        else:
            with gzip.open(source / "native-fricke.ndjson.gz", "rb") as data, proof.open("wb") as out:
                shutil.copyfileobj(data, out)
            with proof.open("rb") as data:
                if hashlib.file_digest(data, "sha256").hexdigest() != SLICE_SHA256:
                    raise ValueError("pinned upstream proof digest mismatch")

        env = dict(os.environ, LEAN_PATH=str(stage) + os.pathsep + libpath,
                   ABC_FRICKE_SLICE=str(proof))
        for module in ["ImportNativeSlice", "PaperModularity"]:
            subprocess.run([str(bin_dir / "lean"), "-j", "2", "-DwarningAsError=true",
                            "-R", str(source), "-o", str(stage / (module + ".olean")),
                            str(source / (module + ".lean"))], cwd=project, env=env, check=True)
        subprocess.run([str(bin_dir / "leanchecker"), "--verbose", "PaperModularity"],
                       cwd=project, env=env, check=True)
        if args.export:
            path = args.export.resolve()
            targets = ["AbcLFunctions.PaperLibBridge." + n for n in
                       ["forms", "paper_theorem3_1", "paper_theorem1_3"]]
            with path.open("wb") as out:
                subprocess.run([str(bin_dir / "leanexport"), "PaperModularity", "--", *targets],
                               cwd=project, env=env, stdout=out, check=True)
            subprocess.run([str(bin_dir / "leanchecker"), "--from-export", str(path)],
                           cwd=project, env=env, check=True)


if __name__ == "__main__":
    main()

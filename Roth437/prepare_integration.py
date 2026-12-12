"""Prepare the parent project's Remark 4.2 source closure for the pinned Roth toolchain."""
from pathlib import Path
import re

package = Path(__file__).resolve().parent
project = package.parent
stage = package / ".lake" / "remark-sources"


def replace_exact(source, old, new, count=1):
    if source.count(old) != count:
        raise ValueError(f"Parent source changed near {old!r}")
    return source.replace(old, new)


def adapted(name, source):
    if name == "AbcLFunctions.LocalFactors":
        return replace_exact(source, "Complex.natCast_mul_natCast_cpow", "Complex.natCast_mul_cpow")
    if name == "AbcLFunctions.SmallFrey":
        return replace_exact(source, "∈ smallFreyTriples := by decide",
            "∈ smallFreyTriples := by\n  intro a b\n"
            "  fin_cases a <;> fin_cases b <;> norm_num [smallFreyTriples, Nat.Coprime, Nat.gcd]")
    if name == "FreyTateBridge":
        source = replace_exact(source, "DedekindDomain.LocalizationAtPrime",
                                      "DedekindDomain.Localization.AtPrime")
        source = replace_exact(source, "simpa using hx.symm", "simp")
        return replace_exact(source,
            "rw [hn, TauCeti.ReductionSymbol.algorithmicOggExponent_I _ (by omega)] at h",
            "simp only [hn, TauCeti.ReductionSymbol.algorithmicOggExponent_I "
            "(n := n+1) (by omega), sub_self, zero_add] at h", 2)
    return source


def place_bridge():
    full = (project / "AbcLFunctions/RidoutRationalPlaces.lean").read_text(encoding="utf-8")
    start = full.index("/-- Rational specialization")
    resume = full.index("/-- Match all local targets")
    end = full.index("end AbcLFunctions.AbcTriple")
    result = full[:start] + full[resume:end] + "end AbcLFunctions.AbcTriple\n"
    return replace_exact(result, "import AbcLFunctions.Remark42SUnits",
                         "import AbcLFunctions.SUnitRidout\nimport RationalMultiplaceRoth")


def write_changed(path, source):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or source != path.read_text(encoding="utf-8"):
        path.write_text(source, encoding="utf-8")


def prepare():
    pending = ["FreyTateBridge", "AbcLFunctions.Remark42Height", "AbcLFunctions.SUnitRidout"]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        path = Path(*name.split(".")).with_suffix(".lean")
        root = project / "reuse" if name == "FreyTateBridge" else project
        source = adapted(name, (root / path).read_text(encoding="utf-8"))
        write_changed(stage / path, source)
        pending.extend(re.findall(r"^import (AbcLFunctions\.[\w.]+)$", source, re.M))
    write_changed(stage / "ProjectRidout.lean", place_bridge())
    print(f"Prepared {len(seen)} parent modules and the rational-place bridge.")


if __name__ == "__main__":
    prepare()

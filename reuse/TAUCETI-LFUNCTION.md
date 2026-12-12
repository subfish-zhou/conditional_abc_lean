# TauCeti cusp-form L-function proof

The initial import into `TauCetiLFunction/` was the 29-file source dependency closure of
`TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation` at TauCeti commit
[`5cdecf40e99d5a5ad0833afff31f5b007d68a149`](https://github.com/TauCetiProject/TauCeti/tree/5cdecf40e99d5a5ad0833afff31f5b007d68a149).
The upstream Apache 2.0 license accompanies the sources.

The Lean 4.36.0 compatibility edits remove a duplicate special-linear-group declaration,
use the current projection and slash-action lemma names, and qualify scalar `zpow`
lemmas whose names overlap with matrix lemmas. The affected files are
`LinearAlgebra/Matrix/SpecialLinearGroup/Basic.lean`, `NumberTheory/HeckeRing/GLn/Basic.lean`,
`NumberTheory/ModularForms/Basic.lean`, `NumberTheory/ModularForms/Fricke/Involution.lean`,
`NumberTheory/ModularForms/Fricke/Normalized.lean` and
`NumberTheory/ModularForms/LFunction/FunctionalEquation.lean`.

`ModularLBridge.lean` shifts the completed L-function to the paper's unitary
normalization and derives its functional equation at a Fricke eigenvector. It also
identifies the shifted Dirichlet series with the classical L-function in the
initial half-plane. Given the full elliptic coefficient match, the theorem
`completedEllipticL_functionalEquation` transfers the functional equation to the
actual Hasse–Weil continuation. Check it with `lake env python reuse/check_modular_l.py`.
The same check verifies `EllipticTwistGrowthBridge.lean`. A Fricke attachment at the
curve's conductor supplies a strong Mellin functional-equation pair, with a derived
unit-norm eigenvalue. Given conductor divisibility by the least integral discriminant,
it supplies the compact incomplete-twist growth used by the first-moment proof.
The arithmetic attachment of a rational elliptic curve and identification of its
level, including at bad primes, are independent of this cusp-form theorem.

## Weight-two newforms at the Tate conductor

The level comparison in `AbcLFunctions.ModularLevelRecovery` also uses the nonzero bad-prime
coefficient when a prime divides the newform level exactly once. Six files from the same
`5cdecf40` revision supply it. They are `AtkinLehner/{LevelRaise,OldSpace,NewSpace,Sign}.lean`
and `Newforms/BadPrime/{Descent,AtkinLehner}.lean` under `TauCeti/NumberTheory/ModularForms/`.
The sole source adaptation in these six files qualifies scalar `_root_.zpow_neg` in
`AtkinLehner/LevelRaise.lean`.
[Upstream bad-prime theorem](https://github.com/TauCetiProject/TauCeti/blob/5cdecf40e99d5a5ad0833afff31f5b007d68a149/TauCeti/NumberTheory/ModularForms/Newforms/BadPrime/AtkinLehner.lean#L125)

`AbcLFunctions.ModularNewformAttachment` imports `Newforms.Fricke`,
`Newforms.FullEigenform` and `TrivialNebentypus` from the same pinned revision.
Their Lean dependencies required 225 additional source modules. Lake resolves 132 under
`reuse/TauCetiLFunction` and 93 under `reuse/TauCeti`. Both directories contain
the upstream Apache 2.0 license. The SHA-256 of the GitHub source archive is
`65908423dda3e4f4823665aa09351ab33d8606c1100567de12ca8f4936ff7b59`.
[TauCeti source](https://github.com/TauCetiProject/TauCeti/tree/5cdecf40e99d5a5ad0833afff31f5b007d68a149)

Eight additional source files need compatibility edits for Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All paths below start at `TauCeti/`.

| Sources | Changes |
| --- | --- |
| `LinearAlgebra/Matrix/{Divisibility,SmithNormalForm,Triangular}.lean` | Expose the scalar-multiple matrix entries and qualify matrix multiplication. |
| `MeasureTheory/Integral/Bochner/Basic.lean` | Construct the pointwise eventual inequality from its set inclusion. |
| `NumberTheory/ModularForms/AtkinLehner/Operator.lean` | Simplify the coefficient-map expressions with the current special linear group projection lemmas. |
| `NumberTheory/ModularForms/{Parity,Petersson/FiniteIndex}.lean` | Compare the functions pointwise after applying the slash action of minus the identity. |
| `NumberTheory/ModularForms/SturmBound.lean` | Give the coefficient projection an explicit polynomial type. |

Given a normalized newform at the algorithmic conductor with trivial character
and matching coefficients at every prime, `TateLevelFrickeForms.ofNewformsAtPrimes`
proves all Fourier coefficient identities and the weight-two Fricke relation.
`TateLevelFrickeForms.unique` proves that any two such attachments have equal
forms and equal eigenvalues.

`AbcLFunctions.ModularAdditivePrimes` imports one additional source, the pinned
`Newforms.BadPrime.Vanishing`. Its proof uses the descent of the operator
`U_p` to level `N / p` to show that a trivial-character newform has zero
coefficient at each prime with `p ^ 2 ∣ N`. At the same prime the elliptic
Euler polynomial is one by Tate's reduction classification. Consequently the
attachment requires coefficient matching only at the good and multiplicative
primes. [Bad-prime source](https://github.com/TauCetiProject/TauCeti/blob/5cdecf40e99d5a5ad0833afff31f5b007d68a149/TauCeti/NumberTheory/ModularForms/Newforms/BadPrime/Vanishing.lean#L101-L116)

The later TauCeti revision `7b375687` proves uniqueness for
`WeierstrassCurve.IsNewformOf`. That predicate takes a supplied form at a
positive level and requires agreement with the curve outside a finite set of
primes. The remaining input here requires existence for every rational elliptic
curve, equality of the level with its Tate conductor, and coefficient matching
at every good or multiplicative prime, even if it lies in that exceptional
set. The roadmap's proposed theorems `IsNewformOf.coeff_eq` and `modularity`
end in Lean placeholders at lines 116 and 150. The latter quantifies over a
positive level.
[Attachment and uniqueness](https://github.com/TauCetiProject/TauCeti/blob/7b3756870dafe2595ad49afcfcfc998c7cd47c2f/TauCeti/AlgebraicGeometry/EllipticCurve/Modularity/Newform.lean#L63-L71)
· [Roadmap theorems](https://github.com/TauCetiProject/TauCetiRoadmap/blob/cc01c423d28a7096740e95590e6f5fb0e4464e6f/TauCetiRoadmap/EllipticCurveModularity/Suggested.lean#L115-L150)

```sh
lake build +AbcLFunctions.ModularNewformAttachment +AbcLFunctions.ModularAttachmentUnique
```

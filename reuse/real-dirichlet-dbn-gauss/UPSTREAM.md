# Gauss sign proof

The eight Lean modules are from Peter W. Murphy's
[`real-dirichlet-dbn-lean` v1.0.0](https://zenodo.org/records/23840082).
The [released ZIP](https://zenodo.org/records/23840082/files/real-dirichlet-dbn-lean-1.0.0.zip?download=1)
has archive commit `b0a613a65bfafb30774c6fe7ef05934720644b23`, MD5
`61049e5342c3b3875f044390ef42dce7` and SHA-256
`d0529bd5763303bde2f2926698bff91929372eec8e1ee208ccc5a5dc498720d8`.
The Lean code is licensed under the included Apache-2.0 license.

`GaussCRT.lean`, `GaussPow.lean` and `GaussTwo.lean` are unchanged from
`lean/gauss/`. `GaussPrime.lean` and `GaussSign.lean` drop their final heat-flow
theorem. `GaussSupport.lean` extracts `hasSum_residue`, `bijective_fin_cast` and
`natCast_cpow_half` from `lean/gen/GenThetaFE.lean`. `GaussQuad.lean` and
`GenChi4.lean` import that support file in place of `GenThetaFE`.
`GenChi4.lean` also drops its final heat-flow theorem. The only proof
compatibility edit removes the first argument to `pow_cpow_nat_inv` in
`GaussQuad.lean` for this project's Mathlib pin.

From the project root after `lake build`, run
`lake env python reuse/check_dirichlet_arithmetic.py` to compile the source and
check the axioms of the imported theorems and their application.

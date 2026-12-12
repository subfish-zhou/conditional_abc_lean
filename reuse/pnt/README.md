# Bounds for ζ on Re s = 1

These eight Lean modules are extracted from the PrimeNumberTheoremAnd project at commit `471f10c8164d59ed782680c5cd5d884e632e43c9`, using the same Lean 4.36.0 and Mathlib revision as the main project. They are distributed under the included Apache 2.0 license. The extraction omits blueprint presentation commands, uses Mathlib tactics in place of the blueprint plugin, and stops ZetaBounds.lean after the proof of `ZetaInvBnd`. [Upstream source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/ZetaBounds.lean)

`ZetaUpperBnd` gives a logarithmic upper bound at heights exceeding three. `ZetaInvBnd` bounds the reciprocal by a constant times the seventh power of the logarithm. The paper-specific estimates include small nonzero heights and the Euler factors omitted at primes dividing twice the conductor.

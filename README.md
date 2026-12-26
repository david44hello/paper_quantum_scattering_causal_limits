# Causality and Passivity Enforce Universal Rate Limits on Thermal 3D Quantum Scattering and Chemical Reactions

Lean 4 proofs of the operator-Herglotz, Riccati–Hankel, Weyl limit-circle, Weber–Schafheitlin, Carathéodory, Redheffer, water-filling, and asymptotic core of Theorems 2.1, 2.2, 3.1, 3.2, and 4.1 of the paper with this title by Dave Goel (version 1 DOI `10.5281/zenodo.25639508`; concept DOI `10.5281/zenodo.25639507` always resolves to the latest version), with the theorem and equation numbers of version 1.

What is in this repository:

- [`lean/`](lean/README.md) — Lean 4 proof library (`QuantumScattering` and Apache-2.0 `CauchyMoments`), 10 proved and audited headline statements (`QuantumScattering/Paper/Statements.lean`), the independently compared challenge statement (`RegistryChallenge.lean`, comparing `thm_2_2_pwave_T0_ceiling`), verification scripts (`scripts/check.sh`, `scripts/audit.py`), claim map (`CLAIM_MAP.tsv`), and comparator configuration (`comparator.json`).
- `LICENSE` and `NOTICE` — Apache License 2.0 terms.

## Lean 4 Verification

Ten Lean 4 statements in `QuantumScattering/Paper/Statements.lean` formalize core operator-theoretic, ODE, special-function, Herglotz–Poisson, Carathéodory, Redheffer, water-filling, and asymptotic sub-results across Theorems 2.1, 2.2, 3.1, 3.2, and 4.1 with no custom or cited axioms declared. The standalone challenge file (`RegistryChallenge.lean`) compares `thm_2_2_pwave_T0_ceiling` (a scalar partial-wave part of Theorem 2.2(4): the finite-range `T → 0⁺` `T^{ℓ-1}` upper bounds for absorption `a_ℓ` and resonant weight `p_res = 4 P_ℓ Im H` with the constant of Eq. (2.13) for every `ℓ ≥ 1`, not for the total rate `K_ℓ^tot` or elastic rate, plus explicit passive `p`-wave (`ℓ = 1`) Robin ratio-`1` saturation of the inelastic part of Eq. (2.14)), which assumes holomorphy and passivity (`Im F ≥ 0`; the paper proves both in Theorem 2.1, Step 2 of the proof, while Lean proves neither) and `a.e.` radial boundary limits `F_bdy` on `(0, ∞)` for one scalar partial-wave DtN response `F : ℂ → ℂ` on `ℂ₊` (diagonal in `(ℓ, m)`, omitting non-spherical `m`-averaging) and proves `0 ≤ a_ℓ ≤ 1`, `a_ℓ ≤ p_res ≤ 4` a.e., and thermal integrability without assuming the causal Poisson bound, unitarity, or integrability (the library proves the outer inequality of Eq. (2.8) for general `F`, while the compared declaration states it explicitly only for the `p`-wave Robin family). Several of the other nine library statements take steps of this paper's own proof (such as interior passivity, threshold limits, contractive Riccati ODE assumptions, and summability bounds) as well as additional boundary continuity as explicit hypotheses rather than proving them from the underlying PDE/ODE setup; those nine statements remain proved and audited in the library and are not compared in `RegistryChallenge.lean`. The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs, the checker results, and what is not formalized.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.

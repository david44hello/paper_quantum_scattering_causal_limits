# Causality and Passivity Enforce Universal Rate Limits on Thermal 3D Quantum Scattering and Chemical Reactions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/LJDRH.SRNSF  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25680199  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25639507

## Abstract

For an arbitrary three-dimensional quantum scatterer or reactive collision complex, partial-wave unitarity caps each angular-momentum channel individually, yet summing over all partial waves diverges because arbitrarily narrow shape or Feshbach resonances can occur at arbitrarily high angular momentum. Here we establish material- and potential-independent universal upper bounds on energy-averaged and thermally averaged elastic, inelastic, and reactive three-dimensional quantum scattering rates from causality and passivity alone, valid for arbitrary non-spherical, coupled-channel, and many-body short-range interactions with any number of bound states, and asymptotically sharp at both low and high temperatures. Inverting the sum of the interior and exterior Dirichlet-to-Neumann maps into an operator-valued Herglotz-Nevanlinna function for finite-range scatterers of radius R, and constructing a shifted Cayley-Schur Carathéodory function for attractive power-law tails −C_s/r^s (s > 2), yields sharp nonlinear partial-wave causal sum rules whose concave water-filling duals converge super-exponentially across all ℓ ≥ 0. For finite-range scatterers, the thermal reaction ceiling interpolates with prefactor unity from s-wave unitarity (T → 0) to the classical black-sphere rate π R² ⟨v⟩_T (T → ∞), while the total cross-section ceiling approaches the sharp limit 4π R²; for p-wave collisions (ℓ = 1), causality enforces the finite, temperature-independent ceiling lim_{T→0⁺} sup K_{p-wave}(T) = 24 π^{3/2} (3/(2e))^{3/2} ħ R / μ ≈ 54.781 ħ R / μ (109.562 ħ R / μ for identical fermions), approached to ratio 1.000 by a T-dependent family of Wigner-limit resonances. For van der Waals (−C₆/r⁶) and ion-neutral Langevin (−C₄/r⁴) tails in the Weyl limit-circle regime (R₀ → 0⁺, taken before T → ∞), we obtain parameter-free ceilings depending solely on (C_s, μ, T) across all short-range loss parameters 0 ≤ y ≤ 1 and arbitrary Feshbach resonances, generalizing the Idziaszek-Julienne universal rate, yielding the unimprovable van der Waals p-wave ceiling 63.671 ħ R_vdW / μ (127.342 ħ R_vdW / μ for identical fermions), and recovering classical Gorin-Langevin capture at high temperature. An operator-Löwner inequality extends the inelastic ceilings (and, for finite-range scatterers, the total and elastic ceilings) with zero constant loss to orientation-averaged rates of arbitrary non-spherical complexes, while proving a strictly larger coherent Cauchy-Schwarz ceiling for fixed-direction beams saturated monochromatically by parity-breaking quantum Huygens super-absorbers. Direct physical syntheses saturate 100% of the scatterer-specific monochromatic Huygens bound and 86–93% of the asymptotic T → 0⁺ p-wave ceilings at τ = 10⁻⁶–10⁻⁵ with zero violations across 2,500 randomized passive systems and 10,000 algebraic checks; across 17 published experimental benchmarks spanning fifteen decades in energy, all 6 three-dimensional leading-tail "limit" measurements on ultracold KRb, NaRb, RbCs, and NaK lie cleanly inside the universal envelopes (0.46–42.2%), while among 11 illustrative "scale" benchmarks spanning 1D-lattice resonant NaLi + NaLi and Na + NaLi, ion-neutral collisions, and neutron capture, 9 lie cleanly inside and two — the derived 4.2 μK 1D-lattice NaLi + NaLi peak (98 ± 29%) and ¹⁷⁴Yb⁺(²D_{3/2}) + ⁸⁷Rb (100 ± 20%) — are consistent with saturation of the 3D free-space envelopes within experimental uncertainty.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_quantum_scattering_causal_limits/tree/main/lean (checked with `lake comparator` and `nanoda 0.4.32`). This is a partial Lean formalization: 1 compared statement (`QuantumScattering.thm_3_1_power_law` in `lean/RegistryChallenge.lean`) covers Theorem 3.1(1)–(4) of v2 in the weak energy-space model, proved given explicit typed inputs passed as theorem inputs (`HalfLineJost` and `UpperFatou`) that are not formalized in Lean, with physical boundary limits almost everywhere (spatial Sobolev realization, literal pointwise limits at every individual positive energy, and the off-diagonal Theorem 4.1 extension remain outside the Lean comparison). Ten additional rows in `lean/CLAIM_MAP.tsv` across Theorems 2.1, 2.2, 3.2, and 4.1 are partial library results, some assuming steps of the paper. No declared axioms beyond Lean's standard foundations are used. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope, hypotheses, and reproduction instructions.

## Contents

- `paper/quantum_scattering_causal_limits_v2.pdf`: the paper (v2, 34 pages).
- `paper/quantum_scattering_causal_limits_v2.tex`: its LaTeX source.
- `paper/figures/fig1_finite_range_universal.pdf, paper/figures/fig2_vdw_ultracold_chemistry.pdf, paper/figures/fig3_langevin_and_convergence.pdf, paper/figures/fig4_huygens_superabsorber.pdf`: the figures.
- `lean/`: the Lean 4 formalization (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `LICENSE-APACHE`, `NOTICE`, `third_party/`: licensing terms and notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License
- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files (`lean/`, prior to `v2`): Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0 (preserved; see `LICENSE-APACHE`).
- New or modified files from `v2` on (`lean/AUDIT.md`, `lean/CLAIM_MAP.tsv`, `lean/FROZEN_STATEMENTS_SHA256SUMS`, `lean/PrintAxioms.lean`, and 49 other files added or updated in `lean/` in `v2`) and revised repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quantum_scattering_causal_limits/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_quantum_scattering_causal_limits/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 20:10:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981597** (`2026-12-25 20:43:43 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quantum_scattering_causal_limits/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_quantum_scattering_causal_limits/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (114 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 20:28:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981890** (`2026-12-27 21:45:01 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quantum_scattering_causal_limits/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_quantum_scattering_causal_limits/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:10:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

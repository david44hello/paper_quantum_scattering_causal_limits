<!-- LIVE-LINKS-START -->
**Checked by Lean 4, nanoda and Comparator.**

**Theorem 3.1 is the comparison target.** The statement uses the weak form with a coupling defined on a dense core, a strict relative kinetic bound on the sum of the absolute real parts of the interaction diagonals even with an inner wall, and two explicit background results. The comparison covers all four parts of 3.1 in this model, with physical boundary limits almost everywhere. A literal assertion at every individual positive energy and a construction of the spatial realization are outside it. Theorems 2.1, 2.2, 3.2 and 4.1 remain partial. Some of the ten uncompared statements assume steps of the paper's own proof. Physical examples, numerical experiments and appendices are outside the comparison.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The eleven mapped library statements pass the kernel and axiom audit | Passed |
| nanoda | The independent checker accepts the selected proof export | Passed |
| Comparator | The proof of `QuantumScattering.thm_3_1_power_law` matches its stated Lean declaration in `RegistryChallenge.lean` | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_quantum_scattering_causal_limits/
<!-- LIVE-LINKS-END -->

# Causality and Passivity Enforce Universal Rate Limits on Thermal 3D Quantum Scattering and Chemical Reactions

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_quantum_scattering_causal_limits).

Theorem numbers as in version 2 of the paper.

## Coverage and assumptions

The comparison assumes both background results below. It applies for s > 2, positive strength and radius, and every natural angular index. All Poisson estimates allow any real center and require positive width.

The **operator conclusion** allows arbitrary mixing of channels inside the core. The proof constructs the shifted reflection on a complex Hilbert space and bounds its norm by one in the open upper half-plane. The **scalar conclusions** apply to each invariant unit mode with a trace lift. For a unit boundary mode with a trace lift, an orthogonal projection reducing the forms and acting on traces as orthogonal projection onto the line of that mode gives invariance and the stronger integral below. The proof gives the holomorphic positive-real response, zero linear growth, absolute continuity of its representing measure on the positive axis, the exact Fabry–Pérot identity, the sharp absorption inequality with its equality criterion (zero interior reflection is one equality case) and the nonlinear Poisson bound. For a reducing mode the same representative also bounds the integral that retains the squared distance to the complete-absorption amplitude.

For this attractive inverse-power tail, the same outgoing solution gives the phase-adjusted holomorphic limit, strict contraction, the coefficient expansion, and a modulus error bounded by a constant times x^min(s−2, s/2+1), where x is the radius divided by the power-law length. The bound with exponent s−2 holds for positive real energies and in the upper half-plane when s ≤ 6. For s > 6 the proof gives the signed drift. At each positive energy, the complete-absorption scattering coefficient converges as the radius tends to zero to the unique coefficient for which the wave has no outgoing short-range component.

Two outside results are assumed explicitly in the compared theorem.

1. `HalfLineJost` supplies an outgoing solution and its derivative for a continuous real potential integrable on each positive tail, with decay, real-energy radiation normalization, holomorphy and positive-axis continuity. The proof derives the leading limit of L(R,iγ)/(R√γ) at high energy.
2. `UpperFatou` gives vertical limits at almost every positive energy for functions holomorphic and bounded by one in the upper half-plane.

The kinetic, mass and dissipative forms are bounded on the energy space. The nonnegative kinetic and mass forms together bound its squared norm. The other inputs are a maximal dissipative closed-channel graph, a linear coupling on a dense subspace, its Schur form extended by continuity, the relative estimate below, and a bounded complex-linear trace from the form space. The weak Green pairing is related to the radial normalization explicitly. The concrete spatial Sobolev realization, trace and angular decomposition are taken as model data. The application selects a mode with the angular index used in the exterior equation. An inner Dirichlet wall restricts the form domain. At each upper-half-plane energy the sum of the absolute real parts of the perturbation and Schur diagonal forms must still have relative kinetic bound below one, allowing a mass term. The extension to off-diagonal scattering amplitudes in Theorem 4.1 is outside this result.

### Real energies and other conventions

At each positive energy, matching works for **any supplied contractive reflection**. For an invariant unit boundary mode with a trace lift, its interior reflection has a vertical limit at **almost every positive energy**. No boundary limit of the full operator is claimed. The boundary formula agrees with every existing limit. Choosing a value on an exceptional null set leaves both integrals unchanged. No limit at every individual energy is claimed.

The closed channel has a dissipative graph with the range condition for maximal dissipativity. We take surjectivity of the shifted graph, used in the paper's Theorem 2.1 Step 1 inverse argument, as part of this hypothesis. At zero amplitude the equality condition uses the real product criterion in (3.4), which never divides by an amplitude. The drift for s > 6 is a scaled difference limit. Its coefficient can be zero. The rates concern the modulus at fixed energy and angular momentum.

The ten other rows in [the claim map](CLAIM_MAP.tsv) are library results. Several take steps of the paper's own proofs as hypotheses, including the earlier scalar low-temperature comparison. The [reading guide](WHAT_TO_READ.md) identifies the dependencies and the remaining work.

## How to verify

Install [elan](https://github.com/leanprover/elan). The toolchain file pins Lean 4.37.1. From this folder run

```bash
./scripts/check.sh
```

The successful run ends with

```text
Audited 11 distinct declarations across 11 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

For the separate comparison of Theorem 3.1 run

```bash
lake comparator --config=comparator.json
```

The success message is `Your solution is okay!` The single open proof in the challenge is the specification. The solution imports the proof from the library.

## Credits

Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean work and documentation. [NOTICE](../NOTICE) identifies earlier Apache-2.0 material, including the adapted `CauchyMoments` sources. See [LICENSE](../LICENSE).

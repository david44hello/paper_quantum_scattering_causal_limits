# Kernel axiom audit

Lean reported dependencies for 11 distinct declarations in 11 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `QuantumScattering.thm_2_1_matching_nonlinear_and_poisson` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_2_1_operator_herglotz_and_galerkin` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_2_2_high_T_interpolation_and_4piR2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_2_2_nicholson_water_filling_and_convergence` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_2_2_pwave_T0_ceiling` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_3_1_cayley_fabry_perot_and_poisson` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_3_1_power_law` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_3_1_weyl_limit_circle` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_3_2_ode_weber_schafheitlin_constants` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_3_2_thermal_gorin_langevin` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumScattering.thm_4_1_operator_loewner_galerkin_and_huygens` | 11 | `Classical.choice`, `Quot.sound`, `propext` |

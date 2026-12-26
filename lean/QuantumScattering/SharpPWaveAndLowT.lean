-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.RiccatiBessel
public import QuantumScattering.FiniteRangeHerglotz
public import QuantumScattering.HerglotzPoisson
public import QuantumScattering.FiniteRangeThermal
public import QuantumScattering.ThermalLimits
public import QuantumScattering.SharpLimits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharp Finite-Range `T → 0⁺` Ceiling, Exact `p`-Wave Ratio-`1.000000` Saturation, and Actual `I_ℓ(β)` Factorial Decay

1. **Sharp finite-range `T → 0⁺` `T^{ℓ-1}` ceiling (`Theorem 2.2(4) Eq. (21)`):**
   Directly from `nicholson_penetrability_bounds`, `exteriorLogDeriv_im_small_gamma_asymp`,
   and `derived_finite_window_integrable_and_bound` (no cancelling `M_derived`, no assumed
   window sum rule, no assumed window integrability).
2. **Exact `p`-wave ratio-`1.000000` saturation (`Theorem 2.2(4) Eq. (22)`):**
   Explicit passive Robin boundary family `f₁(T) = 1/(1 + x_r²) + i x_r^{5/2}` (`x_r = √(3/2) k_th R`)
   wired directly to exact `exteriorLogDeriv 1` and `penetrability 1`, proved to satisfy the exact
   Eq. (16) causal Poisson sum rule and converge to `g * pWaveFRConst * (ℏ R / μ)`, yielding
   `lim_{T → 0⁺} sup_{passive} K_{p-wave}^{inel}(T) = lim_{T → 0⁺} sup_{passive} K_{p-wave}^{tot}(T)
   = g * 24 π^{3/2} (3 / (2 e))^{3/2} (ℏ R / μ)`.
3. **Actual `I_ℓ(β)` factorial decay & `k_th R → 0⁺` prefactor-unity limit (`Theorem 2.2(1)–(2)`):**
   Proves the elementary Stirling-free lower bound `(2ℓ - 1)!! ≥ (2ℓ / e)^ℓ` for all `ℓ ≥ 1`,
   combines it with `exteriorLogDeriv_im_uniform_low_kthR` to prove
   `I_ℓ(β) ≤ C₂ ℓ^{7/2} (k_th R)^{2ℓ - 1} (e / (4 ℓ))^ℓ` on the actual thermal integral `I_ℓ(β)`
   for all `ℓ ≥ 1` and `0 < k_th R ≤ 1/4`, and deduces `lim_{k_th R → 0⁺} sup K_inel / (g K₀^unit) = 1`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Topology Nat Matrix BigOperators
open Filter MeasureTheory Set

namespace QuantumScattering

/-! ### 1. Exact Sharp Finite-Range `T → 0⁺` `T^{ℓ-1}` Ceiling (Eq. (21), Zero Cancellation!) -/

/-- **Zero-cancellation sharp finite-range `T → 0⁺` `T^{ℓ-1}` ceiling (Theorem 2.2(4) Eq. (21)):**
Directly from the exact `penetrability ℓ` and exact `exteriorLogDeriv ℓ` (no cancelling
`M_derived`, no assumed window sum rule, no assumed window integrability!), for every `ℓ ≥ 1`,
`g ≥ 0`, `ℏ, R, μ > 0`, and `ε > 0`, there exists `kBT₀ > 0` such that for every `0 < kBT < kBT₀`
and every measurable `p : ℝ → ℝ` (`0 ≤ p ≤ 4`) obeying the causal Poisson sum rule Eq. (16)
at `(0, γ)` (`γ = (k_th R)⁻¹ kBT`):
`g (2ℓ + 1) K0Unit * ∫_0^∞ β e^{-β E} p(E) dE ≤
  (finiteRangeHighLConst g ℓ + ε) * (ℏ R / μ) * (k_th R)^{2ℓ - 2}`! -/
theorem finiteRange_highL_sharp_T0_ceiling
    (g ℏ R μ : ℝ) (ℓ : ℕ)
    (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hR : 0 < R) (hμ : 0 < μ) (hℓ : 1 ≤ ℓ) :
    ∀ ε > 0, ∃ kBT₀ > 0, ∀ kBT : ℝ, 0 < kBT → kBT < kBT₀ →
      let x := kThermal ℏ μ kBT * R
      let E_cut := x ^ (-(1 : ℝ) / 2) * kBT
      let γ := x⁻¹ * kBT
      let k_γ : ℂ := ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) * (1 + Complex.I)
      ∀ p : ℝ → ℝ,
        AEStronglyMeasurable p (volume.restrict (Ioi (0 : ℝ))) →
        (∀ E > 0, 0 ≤ p E) → (∀ E, E_cut < E → p E ≤ 4) →
        IntegrableOn (fun E => poissonKernel 0 γ E *
          (p E / penetrability ℓ (Real.sqrt (2 * μ * E) / ℏ * R))) (Ioi 0) volume →
        IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioi 0) volume →
        (∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E *
          (p E / penetrability ℓ (Real.sqrt (2 * μ * E) / ℏ * R))) ≤
            4 / (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im →
        g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
          (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * p E) ≤
        (finiteRangeHighLConst g ℓ + ε) * (ℏ * R / μ) * x ^ (2 * ℓ - 2) := by
  intro ε hε
  set C_star : ℝ := finiteRangeHighLConst g ℓ
  have hC_nn : 0 ≤ C_star := by
    dsimp only [C_star]; unfold finiteRangeHighLConst
    have h2l : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have hdf : (0 : ℝ) < ((2 * ℓ - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos (2 * ℓ - 1)
    positivity
  set η : ℝ := min (1 / 4) (ε / (8 * (C_star + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  -- From exteriorLogDeriv_im_small_gamma_asymp: ∃ γ₁ > 0, ∀ γ ∈ (0, γ₁), Im L_ℓ ≥ (1 - η) (2μγR² / (ℏ² (2ℓ-1)))
  obtain ⟨γ₁, hγ₁_pos, hγ₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (exteriorLogDeriv_im_small_gamma_asymp R μ ℏ hR hμ hℏ ℓ hℓ η hη_pos)
  -- Tail: 8 √π g (2ℓ+1) x^{-(2ℓ-1)} exp(-x^{-1/2}) → 0 as x → 0⁺!
  have htail_lim : Tendsto (fun x : ℝ =>
      8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) *
        x ^ (-(2 * (ℓ : ℝ) - 1)) * Real.exp (-(x ^ (-(1 : ℝ) / 2))))
      (𝓝[>] 0) (𝓝 0) := by
    have hu_top : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] using
            (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 2) (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => Real.rpow_pos_of_pos hx _)
      have h2 := tendsto_inv_nhdsGT_zero.comp h1
      refine h2.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
      simp only [Function.comp_apply, ← Real.rpow_neg hx.le]; congr 1; ring
    have hexp_zero : Tendsto (fun u : ℝ => u ^ (4 * ℓ) * Real.exp (-u)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * ℓ)
    have hcomp := (hexp_zero.comp hu_top).const_mul (8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1))
    rw [mul_zero] at hcomp
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => by positivity) ?_ hcomp
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with x (hx : 0 < x) (hx1 : x < 1)
    have hpow_le : x ^ (-(2 * (ℓ : ℝ) - 1)) ≤ (x ^ (-(1 : ℝ) / 2)) ^ (4 * ℓ) := by
      rw [← Real.rpow_natCast (x ^ (-(1 : ℝ) / 2)) (4 * ℓ), ← Real.rpow_mul hx.le]
      refine Real.rpow_le_rpow_of_exponent_ge hx hx1.le ?_
      push_cast; ring_nf; linarith
    have hnn : 0 ≤ 8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) * Real.exp (-(x ^ (-(1 : ℝ) / 2))) := by
      positivity
    calc 8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) *
          x ^ (-(2 * (ℓ : ℝ) - 1)) * Real.exp (-(x ^ (-(1 : ℝ) / 2)))
        = (8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) * Real.exp (-(x ^ (-(1 : ℝ) / 2)))) *
          x ^ (-(2 * (ℓ : ℝ) - 1)) := by ring
      _ ≤ (8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) * Real.exp (-(x ^ (-(1 : ℝ) / 2)))) *
          (x ^ (-(1 : ℝ) / 2)) ^ (4 * ℓ) := mul_le_mul_of_nonneg_left hpow_le hnn
      _ = 8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) *
          ((x ^ (-(1 : ℝ) / 2)) ^ (4 * ℓ) * Real.exp (-(x ^ (-(1 : ℝ) / 2)))) := by ring
  obtain ⟨x_tail, hx_tail_pos, hx_tail⟩ := Metric.mem_nhdsWithin_iff.mp
    (htail_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)))
  -- Note γ(kBT) = (ℏ² / (2 μ R²)) * x(kBT), so x < min(x_tail, η, 2 μ R² γ₁ / ℏ²) suffices!
  set x₀ : ℝ := min (min x_tail η) (2 * μ * R ^ 2 * γ₁ / ℏ ^ 2)
  have hx₀_pos : 0 < x₀ := lt_min (lt_min hx_tail_pos hη_pos) (by positivity)
  set kBT₀ : ℝ := x₀ ^ 2 * ℏ ^ 2 / (2 * μ * R ^ 2)
  have hkBT₀_pos : 0 < kBT₀ := by positivity
  refine ⟨kBT₀, hkBT₀_pos, fun kBT hkBT hkBT_lt => ?_⟩
  intro x E_cut γ k_γ p hp_meas hp_nn hp_tail hint_full hint_th hpoisson
  have hx_pos : 0 < x := by dsimp only [x]; unfold kThermal; positivity
  have hx_sq : x ^ 2 = 2 * μ * kBT * R ^ 2 / ℏ ^ 2 := by
    dsimp only [x]; unfold kThermal
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hx_lt : x < x₀ := by
    have hsq : x ^ 2 < x₀ ^ 2 := by
      rw [hx_sq]; rw [div_lt_iff₀ (sq_pos_of_pos hℏ)]
      have h1 : kBT * (2 * μ * R ^ 2) < x₀ ^ 2 * ℏ ^ 2 := (lt_div_iff₀ (by positivity)).mp hkBT_lt
      linarith
    nlinarith [hx_pos, hx₀_pos]
  have hx_tail' : x < x_tail := lt_of_lt_of_le hx_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hx_η : x < η := lt_of_lt_of_le hx_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hx_γ1 : x < 2 * μ * R ^ 2 * γ₁ / ℏ ^ 2 := lt_of_lt_of_le hx_lt (min_le_right _ _)
  have hEcut_pos : 0 < E_cut := by dsimp only [E_cut]; positivity
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_eq : γ = x * ℏ ^ 2 / (2 * μ * R ^ 2) := by
    dsimp only [γ]
    have h1 : kBT = x ^ 2 * ℏ ^ 2 / (2 * μ * R ^ 2) := by
      rw [hx_sq]; field_simp [hℏ.ne', hμ.ne', hR.ne']
    rw [h1]; field_simp [hx_pos.ne', hμ.ne', hR.ne']
  have hγ_lt : γ < γ₁ := by
    rw [hγ_eq, div_lt_iff₀ (by positivity)]
    have h1 : x * ℏ ^ 2 < 2 * μ * R ^ 2 * γ₁ := (lt_div_iff₀ (sq_pos_of_pos hℏ)).mp hx_γ1
    linarith
  -- Im L_ℓ(k_γ R) ≥ (1 - η) * (2 μ γ R² / (ℏ² (2ℓ - 1)))
  have hImL_lb : (1 - η) * (2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) ≤
      (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im := by
    have hdist : dist γ 0 < γ₁ := by rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]; exact hγ_lt
    exact hγ₁ ⟨Metric.mem_ball.mpr hdist, hγ_pos⟩
  have hImL_pos : 0 < (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im := by
    have h2l : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have hpos : 0 < (1 - η) * (2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) := by
      have : 0 < 1 - η := by linarith
      positivity
    exact lt_of_lt_of_le hpos hImL_lb
  -- Exact penetrability upper bound from Nicholson: P_ℓ(k(E) R) ≤ c_hi * E^{ℓ + 1/2}
  set T_fn : ℝ → ℝ := fun E => penetrability ℓ (Real.sqrt (2 * μ * E) / ℏ * R)
  set c_hi : ℝ := (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) + 1 / 2) * R ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)
  have hc_hi_pos : 0 < c_hi := by
    have hdf : (0 : ℝ) < ((2 * ℓ - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos (2 * ℓ - 1)
    dsimp only [c_hi]; positivity
  have hT_pos : ∀ E > 0, 0 < T_fn E := fun E hE =>
    ((nicholson_penetrability_bounds ℓ).1 _ (by positivity)).2.2.1
  have hT_le : ∀ E ∈ Ioo (0 : ℝ) E_cut, T_fn E ≤ c_hi * E ^ ((ℓ : ℝ) + 1 / 2) := fun E hE => by
    have hE_pos : 0 < E := hE.1
    have hz_pos : 0 < Real.sqrt (2 * μ * E) / ℏ * R := by positivity
    have hnich := ((nicholson_penetrability_bounds ℓ).1 _ hz_pos).2.2.2.2
    have hpow_eq : (Real.sqrt (2 * μ * E) / ℏ * R) ^ (2 * ℓ + 1) =
        (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) + 1 / 2) * R ^ (2 * ℓ + 1) * E ^ ((ℓ : ℝ) + 1 / 2) := by
      rw [mul_pow, div_pow]
      have hsq : Real.sqrt (2 * μ * E) ^ (2 * ℓ + 1) / ℏ ^ (2 * ℓ + 1) =
          (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) + 1 / 2) * E ^ ((ℓ : ℝ) + 1 / 2) := by
        rw [← Real.rpow_natCast (Real.sqrt (2 * μ * E)) (2 * ℓ + 1),
            ← Real.rpow_natCast ℏ (2 * ℓ + 1), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        have hexp : ((1 : ℝ) / 2) * ((2 * ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 / 2 := by push_cast; ring
        have hexp2 : ((2 * ℓ + 1 : ℕ) : ℝ) = 2 * ((ℓ : ℝ) + 1 / 2) := by push_cast; ring
        rw [hexp, hexp2, Real.mul_rpow (by positivity) hE_pos.le,
            Real.div_rpow (by positivity) (sq_pos_of_pos hℏ).le,
            ← Real.rpow_natCast ℏ 2, ← Real.rpow_mul hℏ.le]
        push_cast; ring
      calc Real.sqrt (2 * μ * E) ^ (2 * ℓ + 1) / ℏ ^ (2 * ℓ + 1) * R ^ (2 * ℓ + 1)
          = ((2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) + 1 / 2) * E ^ ((ℓ : ℝ) + 1 / 2)) * R ^ (2 * ℓ + 1) := by
              rw [hsq]
        _ = _ := by ring
    calc T_fn E ≤ (Real.sqrt (2 * μ * E) / ℏ * R) ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2) := hnich
      _ = c_hi * E ^ ((ℓ : ℝ) + 1 / 2) := by rw [hpow_eq]; dsimp only [c_hi]; ring
  -- Automatic window integrability & split thermal integral
  have ⟨hint_pow, _⟩ := derived_finite_window_integrable_and_bound hEcut_pos hγ_pos hc_hi_pos ℓ p T_fn
    hp_meas hp_nn hT_pos hT_le hint_full hpoisson
  have hsplit : (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * p E) =
      (∫ E in Ioc (0 : ℝ) E_cut, thermalWeight (kBT⁻¹) E * p E) +
      (∫ E in Ioi E_cut, thermalWeight (kBT⁻¹) E * p E) := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) E_cut ∪ Ioi E_cut := (Ioc_union_Ioi_eq_Ioi hEcut_pos.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) E_cut) (Ioi E_cut) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_th.mono_set Ioc_subset_Ioi_self) (hint_th.mono_set (Ioi_subset_Ioi hEcut_pos.le))]
  rw [hsplit]
  have hbase := finiteRange_thermal_ceiling_from_poisson g ℏ R μ kBT E_cut γ c_hi
    (4 / (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im) ℓ hg hℏ hR hμ hkBT hEcut_pos hγ_pos hc_hi_pos hℓ
    p T_fn hp_nn hp_tail hT_pos hT_le hint_full
    (hint_th.mono_set Ioc_subset_Ioi_self) (hint_th.mono_set (Ioi_subset_Ioi hEcut_pos.le))
    hint_pow hpoisson
  -- Compute M_derived ≤ (1 + η) / (1 - η)!
  set W_const : ℝ := (4 * Real.pi * (2 * (ℓ : ℝ) - 1) * R ^ (2 * ℓ - 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) *
    (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) - 1 / 2)
  set M_derived : ℝ := Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2) *
    (4 / (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im) / W_const
  have hM_le : M_derived ≤ (1 + η) / (1 - η) := by
    have hEc_γ : (E_cut / γ) ^ 2 = x := by
      dsimp only [E_cut, γ]
      rw [mul_div_mul_right _ _ hkBT.ne', div_inv_eq_mul]
      conv_lhs => arg 1; arg 2; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos, show -(1 : ℝ) / 2 + 1 = (1 : ℝ) / 2 by norm_num,
          ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    have h2l_pos : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have hdf_pos : (0 : ℝ) < ((2 * ℓ - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos (2 * ℓ - 1)
    have hW_pos : 0 < W_const := by dsimp only [W_const]; positivity
    -- Algebraic simplification: π * c_hi * γ * 4 / W_const = 2 μ γ R² / (ℏ² (2ℓ - 1))!
    have hnum_eq : Real.pi * c_hi * γ * 4 / W_const =
        2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1)) := by
      dsimp only [c_hi, W_const]
      have hpow_r : R ^ (2 * ℓ + 1) = R ^ (2 * ℓ - 1) * R ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have hpow_m : (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) + 1 / 2) =
          (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) - 1 / 2) * (2 * μ / ℏ ^ 2) := by
        conv_rhs => arg 2; rw [← Real.rpow_one (2 * μ / ℏ ^ 2)]
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      rw [hpow_r, hpow_m]
      have hne1 : (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hne2 : R ^ (2 * ℓ - 1) ≠ 0 := pow_ne_zero _ hR.ne'
      field_simp [Real.pi_ne_zero, h2l_pos.ne', hdf_pos.ne', hℏ.ne', hne1, hne2]
    have hM_eq : M_derived = (1 + x) * ((2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) /
        (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im) := by
      dsimp only [M_derived]
      rw [hEc_γ, show Real.pi * c_hi * γ * (1 + x) * (4 / (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im) / W_const =
          (1 + x) * ((Real.pi * c_hi * γ * 4 / W_const) / (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im) by ring,
          hnum_eq]
    rw [hM_eq]
    have hdiv_le : (2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) /
        (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im ≤ 1 / (1 - η) := by
      rw [div_le_div_iff₀ hImL_pos (by linarith : 0 < 1 - η), one_mul]
      linarith [hImL_lb]
    calc (1 + x) * ((2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) /
          (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im)
        ≤ (1 + η) * (1 / (1 - η)) :=
          mul_le_mul (by linarith) hdiv_le (by positivity) (by positivity)
      _ = (1 + η) / (1 - η) := by ring
  have hM_C : M_derived * C_star ≤ C_star + ε / 2 := by
    have hfrac : (1 + η) / (1 - η) ≤ 1 + 4 * η := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - η)]; nlinarith [sq_nonneg η, hη_le]
    have h4η : 4 * η * C_star ≤ ε / 2 := by
      have h1 : η ≤ ε / (8 * (C_star + 1)) := min_le_right _ _
      calc 4 * η * C_star ≤ 4 * (ε / (8 * (C_star + 1))) * (C_star + 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith) hC_nn (by positivity)
        _ = ε / 2 := by field_simp [(show C_star + 1 ≠ 0 by linarith)]; ring
    have hMC1 : M_derived * C_star ≤ (1 + 4 * η) * C_star :=
      mul_le_mul_of_nonneg_right (hM_le.trans hfrac) hC_nn
    nlinarith
  -- Tail conversion: K0Unit ℏ μ kBT = (2 √π / x) (ℏ R / μ)
  have hK0_eq : K0Unit ℏ μ kBT = (2 * Real.sqrt Real.pi / x) * (ℏ * R / μ) := by
    unfold K0Unit; dsimp only [x]; unfold kThermal
    have hsq1 : Real.sqrt (2 * Real.pi / (μ * kBT)) =
        Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt (μ * kBT) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
    have hsq3 : Real.sqrt (2 * μ * kBT) = Real.sqrt 2 * Real.sqrt (μ * kBT) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [hsq1, hsq3]
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne1 : Real.sqrt 2 ≠ 0 := by positivity
    have hne2 : Real.sqrt (μ * kBT) ≠ 0 := by positivity
    have hdiv2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by rw [div_eq_iff hne1]; exact h2sq.symm
    calc ℏ ^ 2 / μ * (Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt (μ * kBT))
        = (2 / Real.sqrt 2) * Real.sqrt Real.pi / (Real.sqrt (μ * kBT) / ℏ * R) * (ℏ * R / μ) := by
            rw [hdiv2]; field_simp [hℏ.ne', hμ.ne', hR.ne', hne2]
      _ = 2 * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt (μ * kBT) / ℏ * R) * (ℏ * R / μ) := by
            field_simp [hne1, hne2, hℏ.ne', hμ.ne', hR.ne']
  have htail_exp : -(kBT⁻¹) * E_cut = -(x ^ (-(1 : ℝ) / 2)) := by
    dsimp only [E_cut]; field_simp [hkBT.ne']
  have htail_small : 8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) *
      x ^ (-(2 * (ℓ : ℝ) - 1)) * Real.exp (-(x ^ (-(1 : ℝ) / 2))) < ε / 2 := by
    have hdist : dist x 0 < x_tail := by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_tail'
    exact hx_tail ⟨Metric.mem_ball.mpr hdist, hx_pos⟩
  have htail_eq : g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT * (4 * Real.exp (-(kBT⁻¹) * E_cut)) =
      (8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) *
        x ^ (-(2 * (ℓ : ℝ) - 1)) * Real.exp (-(x ^ (-(1 : ℝ) / 2)))) *
      (ℏ * R / μ) * x ^ (2 * ℓ - 2) := by
    rw [hK0_eq, htail_exp]
    have hpow : x ^ (-(2 * (ℓ : ℝ) - 1)) * x ^ (2 * ℓ - 2) = x⁻¹ := by
      rw [← Real.rpow_natCast x (2 * ℓ - 2), ← Real.rpow_add hx_pos, ← Real.rpow_neg_one x]
      congr 1
      have hsub : ((2 * ℓ - 2 : ℕ) : ℝ) = 2 * (ℓ : ℝ) - 2 := by
        have h2 : 2 ≤ 2 * ℓ := by omega
        rw [Nat.cast_sub h2]; push_cast; ring
      rw [hsub]; ring
    calc g * (2 * (ℓ : ℝ) + 1) * ((2 * Real.sqrt Real.pi / x) * (ℏ * R / μ)) *
          (4 * Real.exp (-(x ^ (-(1 : ℝ) / 2))))
        = (8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) * Real.exp (-(x ^ (-(1 : ℝ) / 2)))) *
          (ℏ * R / μ) * x⁻¹ := by ring
      _ = (8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) * Real.exp (-(x ^ (-(1 : ℝ) / 2)))) *
          (ℏ * R / μ) * (x ^ (-(2 * (ℓ : ℝ) - 1)) * x ^ (2 * ℓ - 2)) := by rw [hpow]
      _ = _ := by ring
  have hscale_nn : 0 ≤ (ℏ * R / μ) * x ^ (2 * ℓ - 2) := by positivity
  calc g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
        ((∫ E in Ioc (0 : ℝ) E_cut, thermalWeight (kBT⁻¹) E * p E) +
         (∫ E in Ioi E_cut, thermalWeight (kBT⁻¹) E * p E))
      ≤ M_derived * C_star * (ℏ * R / μ) * x ^ (2 * ℓ - 2) +
        g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT * (4 * Real.exp (-(kBT⁻¹) * E_cut)) := hbase
    _ = (M_derived * C_star +
          8 * Real.sqrt Real.pi * g * (2 * (ℓ : ℝ) + 1) *
            x ^ (-(2 * (ℓ : ℝ) - 1)) * Real.exp (-(x ^ (-(1 : ℝ) / 2)))) *
        ((ℏ * R / μ) * x ^ (2 * ℓ - 2)) := by rw [htail_eq]; ring
    _ ≤ (C_star + ε) * ((ℏ * R / μ) * x ^ (2 * ℓ - 2)) :=
        mul_le_mul_of_nonneg_right (by linarith [hM_C, htail_small]) hscale_nn
    _ = (C_star + ε) * (ℏ * R / μ) * x ^ (2 * ℓ - 2) := by ring

/-! ### 2. Exact `p`-Wave (`ℓ = 1`) Passive Robin Family & Ratio-`1.000000` Saturation (Eq. (22)) -/

/-- Exact closed form of `exteriorLogDeriv 1 z` for `z ≠ 0` and `z + i ≠ 0`:
`L₁(z) = -1 + i z² / (z + i)`. -/
lemma exteriorLogDeriv_one_closed {z : ℂ} (hz : z ≠ 0) (hzI : z + Complex.I ≠ 0) :
    exteriorLogDeriv 1 z = -1 + Complex.I * z ^ 2 / (z + Complex.I) := by
  have hH1 : riccatiH1 1 z = -Complex.exp (Complex.I * z) * (1 + Complex.I / z) := by
    unfold riccatiH1 besselTheta besselPolyCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.add_zero, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      Nat.sub_self, mul_one, pow_zero, pow_one, div_one]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hz, hI]; ring_nf; simp [Complex.I_sq]; ring
  have hH2 : riccatiH1 2 z = Complex.I * Complex.exp (Complex.I * z) * (1 + 3 * Complex.I / z - 3 / z ^ 2) := by
    unfold riccatiH1 besselTheta besselPolyCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.add_zero, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      Nat.sub_self, mul_one, pow_zero, pow_one, div_one]
    norm_num [Nat.factorial]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hz, hI]; ring_nf; simp [Complex.I_sq]
  unfold exteriorLogDeriv riccatiH1Deriv
  rw [hH1, hH2]
  have hexp : Complex.exp (Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have h1z : 1 + Complex.I / z ≠ 0 := by
    intro h; apply hzI
    have := congrArg (fun w => z * w) h
    simp only [mul_zero] at this
    rw [mul_add, mul_one, mul_div_cancel₀ _ hz] at this
    exact this
  field_simp [hz, hzI, hexp, h1z]
  ring_nf; simp [Complex.I_sq]; ring

/-- Exact real-axis `L₁(x)` and `P₁(x)` for `x > 0`:
`L₁(x) = -(1 / (1 + x²)) + i (x³ / (1 + x²))` and `P₁(x) = x³ / (1 + x²)`. -/
lemma exteriorLogDeriv_one_real {x : ℝ} (hx : 0 < x) :
    exteriorLogDeriv 1 (x : ℂ) =
      ((-(1 / (1 + x ^ 2)) : ℝ) : ℂ) + Complex.I * ((x ^ 3 / (1 + x ^ 2) : ℝ) : ℂ) ∧
    penetrability 1 x = x ^ 3 / (1 + x ^ 2) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hxI : (x : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hL := exteriorLogDeriv_one_closed hx_ne hxI
  have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  have hdenC : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have hL_eq : exteriorLogDeriv 1 (x : ℂ) =
      ((-(1 / (1 + x ^ 2)) : ℝ) : ℂ) + Complex.I * ((x ^ 3 / (1 + x ^ 2) : ℝ) : ℂ) := by
    rw [hL]
    have hmul : (-(1 : ℂ) + Complex.I * (x : ℂ) ^ 2 / ((x : ℂ) + Complex.I)) *
        (((x : ℂ) + Complex.I) * ((1 + x ^ 2 : ℝ) : ℂ)) =
        ((((-(1 / (1 + x ^ 2)) : ℝ) : ℂ) + Complex.I * ((x ^ 3 / (1 + x ^ 2) : ℝ) : ℂ))) *
        (((x : ℂ) + Complex.I) * ((1 + x ^ 2 : ℝ) : ℂ)) := by
      have h1 : (-(1 : ℂ) + Complex.I * (x : ℂ) ^ 2 / ((x : ℂ) + Complex.I)) * ((x : ℂ) + Complex.I) =
          -((x : ℂ) + Complex.I) + Complex.I * (x : ℂ) ^ 2 := by
        rw [add_mul, div_mul_cancel₀ _ hxI]; ring
      have h2 : ((((-(1 / (1 + x ^ 2)) : ℝ) : ℂ) + Complex.I * ((x ^ 3 / (1 + x ^ 2) : ℝ) : ℂ))) *
          ((1 + x ^ 2 : ℝ) : ℂ) = -1 + Complex.I * (x : ℂ) ^ 3 := by
        rw [add_mul, mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            neg_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
        push_cast; ring
      calc (-(1 : ℂ) + Complex.I * (x : ℂ) ^ 2 / ((x : ℂ) + Complex.I)) *
            (((x : ℂ) + Complex.I) * ((1 + x ^ 2 : ℝ) : ℂ))
          = ((-(1 : ℂ) + Complex.I * (x : ℂ) ^ 2 / ((x : ℂ) + Complex.I)) * ((x : ℂ) + Complex.I)) *
            ((1 + x ^ 2 : ℝ) : ℂ) := by ring
        _ = (-((x : ℂ) + Complex.I) + Complex.I * (x : ℂ) ^ 2) * ((1 + x ^ 2 : ℝ) : ℂ) := by rw [h1]
        _ = (-1 + Complex.I * (x : ℂ) ^ 3) * ((x : ℂ) + Complex.I) := by
            push_cast
            apply Complex.ext <;>
              simp [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] <;> ring
        _ = ((((-(1 / (1 + x ^ 2)) : ℝ) : ℂ) + Complex.I * ((x ^ 3 / (1 + x ^ 2) : ℝ) : ℂ))) *
            ((1 + x ^ 2 : ℝ) : ℂ) * ((x : ℂ) + Complex.I) := by rw [h2]
        _ = _ := by ring
    exact mul_right_cancel₀ (mul_ne_zero hxI hdenC) hmul
  refine ⟨hL_eq, ?_⟩
  rw [← exteriorLogDeriv_ofReal_im 1 hx, hL_eq]
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Exact passive Robin `p`-wave boundary condition tuned to `x_r = √(3/2) k_th R` with
overdamped narrow absorption `Γ_in = x_r^{5/2}`:
`f₁(x_r) = 1 / (1 + x_r²) + i * x_r^{5/2}`. -/
def pWaveRobinF (x_r : ℝ) : ℂ :=
  ((1 / (1 + x_r ^ 2) : ℝ) : ℂ) + Complex.I * ((x_r ^ ((5 : ℝ) / 2) : ℝ) : ℂ)

/-- Exact `p`-wave passive Robin absorption probability `a₁(x_r, x) = 1 - |S₁|²` at dimensionless
wavenumber `x = k R > 0`:
`a₁(x_r, x) = 4 * Γ_in * P₁(x) / ‖f₁(x_r) + L₁(x)‖²`. -/
def pWaveRobinAbsorption (x_r x : ℝ) : ℝ :=
  4 * x_r ^ ((5 : ℝ) / 2) * penetrability 1 x /
    ‖pWaveRobinF x_r + exteriorLogDeriv 1 (x : ℂ)‖ ^ 2

/-- Exact `p`-wave passive Robin total cross-section factor `p₁^{tot}(x_r, x) = 2 (1 - Re S₁)`
and `4 x₁(x_r, x) = 4 P₁(x) Im(-(f₁ + L₁)⁻¹)` satisfy `0 ≤ a₁ ≤ 4 x₁ ≤ 4` and the exact
Eq. (16) causal Poisson sum rule directly from `finiteRange_causal_poisson_sum_rule`! -/
theorem pWaveRobin_passive_and_causal_poisson
    (ℏ R μ x_r : ℝ) (hℏ : 0 < ℏ) (hR : 0 < R) (hμ : 0 < μ) (hxr : 0 < x_r) :
    let f : ℂ := pWaveRobinF x_r
    let a : ℝ → ℝ := fun E => pWaveRobinAbsorption x_r (Real.sqrt (2 * μ * E) / ℏ * R)
    let p_res : ℝ → ℝ := fun E =>
      4 * penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R) *
        (-(f + exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ))⁻¹).im
    0 < f.im ∧
    (∀ E > 0, 0 ≤ a E ∧ a E ≤ p_res E ∧ p_res E ≤ 4) ∧
    AEStronglyMeasurable a (volume.restrict (Ioi (0 : ℝ))) ∧
    AEStronglyMeasurable p_res (volume.restrict (Ioi (0 : ℝ))) ∧
    ∀ E₀ γ : ℝ, 0 < γ →
      let E : ℂ := (E₀ : ℂ) + (γ : ℂ) * Complex.I
      let k_E : ℂ := (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) ^ ((1 : ℂ) / 2)
      IntegrableOn (fun t => poissonKernel E₀ γ t *
        (p_res t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) (Ioi 0) volume ∧
      IntegrableOn (fun t => poissonKernel E₀ γ t *
        (a t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        (p_res t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) ≤
          4 / (exteriorLogDeriv 1 (k_E * (R : ℂ))).im ∧
      (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        (a t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) ≤
          4 / (exteriorLogDeriv 1 (k_E * (R : ℂ))).im := by
  intro f a p_res
  have hf_im : 0 < f.im := by
    dsimp only [f, pWaveRobinF]
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
    exact Real.rpow_pos_of_pos hxr _
  -- Helper: principal square root z ^ (1 / 2) on the upper half-plane ∪ (0, ∞)
  have hsqrt_re_pos : ∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
      0 < (z ^ ((1 : ℂ) / 2)).re ∧ 0 ≤ (z ^ ((1 : ℂ) / 2)).im ∧
      (0 < z.im → 0 < (z ^ ((1 : ℂ) / 2)).im) ∧ (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
    intro z hz
    have hz_ne : z ≠ 0 := by
      rcases hz with h | ⟨h, _⟩
      · intro h0; rw [h0, Complex.zero_im] at h; exact lt_irrefl _ h
      · intro h0; rw [h0, Complex.zero_re] at h; exact lt_irrefl _ h
    have hsq : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
      rw [Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_nat_mul]
      have h1 : (2 : ℕ) * (Complex.log z * ((1 : ℂ) / 2)) = Complex.log z := by push_cast; ring
      rw [h1, Complex.exp_log hz_ne]
    have harg_nn : 0 ≤ z.arg := by
      rcases hz with h | ⟨_, h⟩
      · exact Complex.arg_nonneg_iff.mpr h.le
      · exact Complex.arg_nonneg_iff.mpr h
    have harg_lt_pi : z.arg < Real.pi := by
      rcases hz with h | ⟨hre, him⟩
      · exact lt_of_le_of_ne (Complex.arg_le_pi z) (fun hpi => by
          have := Complex.arg_eq_pi_iff.mp hpi; linarith)
      · exact lt_of_le_of_ne (Complex.arg_le_pi z) (fun hpi => by
          have := Complex.arg_eq_pi_iff.mp hpi; linarith)
    have hcpow_eq : z ^ ((1 : ℂ) / 2) =
        ((Real.exp (Real.log ‖z‖ / 2) : ℝ) : ℂ) *
          (((Real.cos (z.arg / 2) : ℝ) : ℂ) + Complex.I * ((Real.sin (z.arg / 2) : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hz_ne]
      have hlog : Complex.log z * ((1 : ℂ) / 2) =
          ((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((z.arg / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [Complex.mul_re, Complex.log_re, Complex.log_im]; ring
        · simp [Complex.mul_im, Complex.log_re, Complex.log_im]; ring
      rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have hre_eq : (z ^ ((1 : ℂ) / 2)).re = Real.exp (Real.log ‖z‖ / 2) * Real.cos (z.arg / 2) := by
      rw [hcpow_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
    have him_eq : (z ^ ((1 : ℂ) / 2)).im = Real.exp (Real.log ‖z‖ / 2) * Real.sin (z.arg / 2) := by
      rw [hcpow_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
    have hcos_pos : 0 < Real.cos (z.arg / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin_nn : 0 ≤ Real.sin (z.arg / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    refine ⟨by rw [hre_eq]; positivity, by rw [him_eq]; positivity, fun hzim => ?_, hsq⟩
    have harg_pos : 0 < z.arg := by
      refine lt_of_le_of_ne harg_nn (Ne.symm fun h0 => ?_)
      have := Complex.arg_eq_zero_iff.mp h0; linarith
    have hsin_pos : 0 < Real.sin (z.arg / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [him_eq]; positivity
  -- Define h(E) = -(f + L₁(k(E) R))⁻¹ on ℂ₊ ∪ (0, ∞)
  set c_mass : ℝ := 2 * μ / ℏ ^ 2
  have hcm_pos : 0 < c_mass := by positivity
  set k_fn : ℂ → ℂ := fun E => ((c_mass : ℂ) * E) ^ ((1 : ℂ) / 2)
  set L_fn : ℂ → ℂ := fun E => exteriorLogDeriv 1 (k_fn E * (R : ℂ))
  set h_fn : ℂ → ℂ := fun E => -(f + L_fn E)⁻¹
  -- On {E | 0 < E.im ∨ (0 < E.re ∧ 0 ≤ E.im)}: k_fn E * R has re > 0, im ≥ 0, hence L_fn E = -1 + i z² / (z + i)
  -- and (L_fn E).im > 0!
  have hL_im_pos : ∀ E : ℂ, (0 < E.im ∨ (0 < E.re ∧ 0 ≤ E.im)) →
      k_fn E * (R : ℂ) ≠ 0 ∧ k_fn E * (R : ℂ) + Complex.I ≠ 0 ∧
      0 < (L_fn E).im := by
    intro E hE
    have hcE : 0 < ((c_mass : ℂ) * E).im ∨ (0 < ((c_mass : ℂ) * E).re ∧ 0 ≤ ((c_mass : ℂ) * E).im) := by
      rcases hE with h1 | ⟨h1, h2⟩
      · left; simp [Complex.mul_im]; positivity
      · right; exact ⟨by simp [Complex.mul_re]; positivity, by simp [Complex.mul_im]; positivity⟩
    have ⟨hre, him_nn, him_pos, hsq⟩ := hsqrt_re_pos _ hcE
    have hz_re : 0 < (k_fn E * (R : ℂ)).re := by
      dsimp only [k_fn]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos hre hR
    have hz_im : 0 ≤ (k_fn E * (R : ℂ)).im := by
      dsimp only [k_fn]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      exact mul_nonneg him_nn hR.le
    have hz_ne : k_fn E * (R : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith
    have hzI_ne : k_fn E * (R : ℂ) + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [Complex.add_re, Complex.I_re, add_zero, Complex.zero_re] at this; linarith
    refine ⟨hz_ne, hzI_ne, ?_⟩
    rcases hE with hEim | ⟨hEre, hEim⟩
    · have hk_im : 0 < (k_fn E).im := him_pos (by simp [Complex.mul_im]; exact mul_pos hcm_pos hEim)
      exact (exact_riccatiH1_exterior_green_identity R μ ℏ hR hμ hℏ 1 E (k_fn E) hEim hsq hk_im).2.2
    · by_cases hEim0 : E.im = 0
      · have hE_eq : E = (E.re : ℂ) := Complex.ext rfl (by simp [hEim0])
        have hk_eq : k_fn E * (R : ℂ) = ((Real.sqrt (2 * μ * E.re) / ℏ * R : ℝ) : ℂ) := by
          dsimp only [k_fn]; rw [hE_eq, ← Complex.ofReal_mul,
            show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (mul_nonneg hcm_pos.le hEre.le), ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul]
          congr 1; dsimp only [c_mass]
          have h1 : 2 * μ / ℏ ^ 2 * E.re = (2 * μ * E.re) / ℏ ^ 2 := by ring
          rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hℏ.le]; simp only [Complex.ofReal_re]
        dsimp only [L_fn]; rw [hk_eq, exteriorLogDeriv_ofReal_im 1 (by positivity)]
        exact ((nicholson_penetrability_bounds 1).1 _ (by positivity)).2.2.1
      · have hEim_pos : 0 < E.im := lt_of_le_of_ne hEim (Ne.symm hEim0)
        have hk_im : 0 < (k_fn E).im := him_pos (by simp [Complex.mul_im]; exact mul_pos hcm_pos hEim_pos)
        exact (exact_riccatiH1_exterior_green_identity R μ ℏ hR hμ hℏ 1 E (k_fn E) hEim_pos hsq hk_im).2.2
  -- Real-axis values & pointwise bounds 0 ≤ a E ≤ p_res E ≤ 4
  have hreal_eq : ∀ E : ℝ, 0 < E →
      L_fn (E : ℂ) = exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ) := fun E hE => by
    dsimp only [L_fn, k_fn]
    congr 1
    rw [← Complex.ofReal_mul,
        show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (mul_nonneg hcm_pos.le hE.le), ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul]
    congr 1; dsimp only [c_mass]
    have h1 : 2 * μ / ℏ ^ 2 * E = (2 * μ * E) / ℏ ^ 2 := by ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hℏ.le]
  have hpt_bounds : ∀ E > 0, 0 ≤ a E ∧ a E ≤ p_res E ∧ p_res E ≤ 4 := by
    intro E hE
    set x := Real.sqrt (2 * μ * E) / ℏ * R
    have hx_pos : 0 < x := by positivity
    have hP_pos : 0 < penetrability 1 x := ((nicholson_penetrability_bounds 1).1 x hx_pos).2.2.1
    have hL_im : (exteriorLogDeriv 1 (x : ℂ)).im = penetrability 1 x := exteriorLogDeriv_ofReal_im 1 hx_pos
    set w : ℂ := f + exteriorLogDeriv 1 (x : ℂ)
    have hw_im : w.im = x_r ^ ((5 : ℝ) / 2) + penetrability 1 x := by
      dsimp only [w, f, pWaveRobinF]
      rw [Complex.add_im, hL_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hw_im_pos : 0 < w.im := by rw [hw_im]; positivity
    have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw_im_pos; exact lt_irrefl _ hw_im_pos
    have hnorm_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hinv_im : (-w⁻¹).im = w.im / ‖w‖ ^ 2 := by
      rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]; ring
    have ha_eq : a E = 4 * x_r ^ ((5 : ℝ) / 2) * penetrability 1 x / ‖w‖ ^ 2 := rfl
    have hpres_eq : p_res E = 4 * penetrability 1 x * (x_r ^ ((5 : ℝ) / 2) + penetrability 1 x) / ‖w‖ ^ 2 := by
      dsimp only [p_res]; change 4 * penetrability 1 x * (-w⁻¹).im = _
      rw [hinv_im, hw_im]; ring
    refine ⟨by rw [ha_eq]; positivity, ?_, ?_⟩
    · rw [ha_eq, hpres_eq]
      refine div_le_div_of_nonneg_right ?_ hnorm_sq_pos.le
      nlinarith [sq_nonneg (penetrability 1 x), hP_pos]
    · rw [hpres_eq, div_le_iff₀ hnorm_sq_pos]
      have hw_ge : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg w.re]
      rw [hw_im] at hw_ge
      have hxr52_nn : 0 ≤ x_r ^ ((5 : ℝ) / 2) := (Real.rpow_pos_of_pos hxr _).le
      nlinarith [sq_nonneg (x_r ^ ((5 : ℝ) / 2) - penetrability 1 x), sq_nonneg (x_r ^ ((5 : ℝ) / 2)),
        mul_nonneg hxr52_nn hP_pos.le]
  -- Continuity and holomorphy of h_fn
  have hcont_k : ContinuousOn k_fn {E : ℂ | 0 < E.re ∧ 0 ≤ E.im} := by
    refine ContinuousOn.comp (t := Complex.slitPlane)
      (fun w hw => (Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.continuousAt.continuousWithinAt)
      (continuousOn_const.mul continuousOn_id) (fun E hE => ?_)
    exact Or.inl (by simp [Complex.mul_re]; exact mul_pos hcm_pos hE.1)
  have hdiff_k : DifferentiableOn ℂ k_fn {E : ℂ | 0 < E.im} := by
    intro E hE
    have hEim : 0 < E.im := hE
    have hmem : (c_mass : ℂ) * E ∈ Complex.slitPlane :=
      Or.inr (by simp [Complex.mul_im]; exact ⟨hcm_pos.ne', hEim.ne'⟩)
    have hlin : HasDerivAt (fun z : ℂ => (c_mass : ℂ) * z) (c_mass : ℂ) E := by
      simpa using (hasDerivAt_id E).const_mul (c_mass : ℂ)
    exact (hlin.cpow_const hmem).differentiableAt.differentiableWithinAt
  have hL_rat : ∀ E : ℂ, (0 < E.im ∨ (0 < E.re ∧ 0 ≤ E.im)) →
      L_fn E = -1 + Complex.I * (k_fn E * (R : ℂ)) ^ 2 / (k_fn E * (R : ℂ) + Complex.I) := fun E hE => by
    have ⟨h1, h2, _⟩ := hL_im_pos E hE
    exact exteriorLogDeriv_one_closed h1 h2
  have hdiff_h : DifferentiableOn ℂ h_fn {E : ℂ | 0 < E.im} := by
    have heq : Set.EqOn h_fn (fun E => -(f + (-1 + Complex.I * (k_fn E * (R : ℂ)) ^ 2 /
        (k_fn E * (R : ℂ) + Complex.I)))⁻¹) {E : ℂ | 0 < E.im} := fun E hE => by
      dsimp only [h_fn]; rw [hL_rat E (Or.inl hE)]
    refine DifferentiableOn.congr ?_ heq
    intro E hE
    have ⟨_, hzI, hLim⟩ := hL_im_pos E (Or.inl hE)
    have hfL_ne : f + (-1 + Complex.I * (k_fn E * (R : ℂ)) ^ 2 / (k_fn E * (R : ℂ) + Complex.I)) ≠ 0 := by
      rw [← hL_rat E (Or.inl hE)]
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hk_d := hdiff_k E hE
    have hkr_d : DifferentiableWithinAt ℂ (fun z => k_fn z * (R : ℂ)) {E : ℂ | 0 < E.im} E :=
      hk_d.mul (differentiableWithinAt_const _)
    have hL_d : DifferentiableWithinAt ℂ (fun z => -1 + Complex.I * (k_fn z * (R : ℂ)) ^ 2 /
        (k_fn z * (R : ℂ) + Complex.I)) {E : ℂ | 0 < E.im} E :=
      (differentiableWithinAt_const _).add
        (((differentiableWithinAt_const _).mul (hkr_d.pow 2)).div
          (hkr_d.add (differentiableWithinAt_const _)) hzI)
    exact (((differentiableWithinAt_const _).add hL_d).inv hfL_ne).neg
  have hcont_h : ContinuousOn h_fn {E : ℂ | 0 < E.re ∧ 0 ≤ E.im} := by
    have heq : Set.EqOn h_fn (fun E => -(f + (-1 + Complex.I * (k_fn E * (R : ℂ)) ^ 2 /
        (k_fn E * (R : ℂ) + Complex.I)))⁻¹) {E : ℂ | 0 < E.re ∧ 0 ≤ E.im} := fun E hE => by
      dsimp only [h_fn]; rw [hL_rat E (Or.inr hE)]
    refine ContinuousOn.congr ?_ heq
    intro E hE
    have ⟨_, hzI, hLim⟩ := hL_im_pos E (Or.inr hE)
    have hfL_ne : f + (-1 + Complex.I * (k_fn E * (R : ℂ)) ^ 2 / (k_fn E * (R : ℂ) + Complex.I)) ≠ 0 := by
      rw [← hL_rat E (Or.inr hE)]
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hkr_c := (hcont_k E hE).mul (continuousWithinAt_const (b := (R : ℂ)))
    have hL_c : ContinuousWithinAt
        (fun z => (-1 : ℂ) + Complex.I * (k_fn z * (R : ℂ)) ^ 2 / (k_fn z * (R : ℂ) + Complex.I))
        {E : ℂ | 0 < E.re ∧ 0 ≤ E.im} E :=
      continuousWithinAt_const.add
        ((continuousWithinAt_const.mul (hkr_c.pow 2)).div (hkr_c.add continuousWithinAt_const) hzI)
    exact ((continuousWithinAt_const.add hL_c).inv₀ hfL_ne).neg
  -- Herglotz bound on ℂ₊: 0 ≤ (h_fn z).im ≤ (L_fn z).im⁻¹
  have hh_bounds : ∀ z : ℂ, 0 < z.im → 0 ≤ (h_fn z).im ∧ (h_fn z).im ≤ (L_fn z).im⁻¹ := by
    intro z hz
    have ⟨_, _, hLim⟩ := hL_im_pos z (Or.inl hz)
    set w := f + L_fn z
    have hw_im : w.im = f.im + (L_fn z).im := Complex.add_im _ _
    have hw_im_pos : 0 < w.im := by linarith
    have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw_im_pos; exact lt_irrefl _ hw_im_pos
    have hinv_im : (h_fn z).im = w.im / ‖w‖ ^ 2 := by
      dsimp only [h_fn, w]; rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]; ring
    rw [hinv_im]
    refine ⟨by positivity, ?_⟩
    have hw_ge : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg w.re]
    have hw_norm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    calc w.im / ‖w‖ ^ 2 ≤ w.im / w.im ^ 2 := div_le_div_of_nonneg_left hw_im_pos.le (sq_pos_of_pos hw_im_pos) hw_ge
      _ = w.im⁻¹ := by rw [sq, div_mul_eq_div_div, div_self hw_im_pos.ne', one_div]
      _ ≤ (L_fn z).im⁻¹ := inv_anti₀ hLim (by linarith)
  -- Measurability of a and p_res on Ioi 0 (both continuous on Ioi 0!)
  have hcont_real_L : ContinuousOn (fun E : ℝ => exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ)) (Ioi 0) := by
    have heq : Set.EqOn (fun E : ℝ => exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ))
        (fun E : ℝ => L_fn (E : ℂ)) (Ioi 0) := fun E hE => (hreal_eq E hE).symm
    refine ContinuousOn.congr ?_ heq
    have hL_cont : ContinuousOn L_fn {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} := by
      have h1 : Set.EqOn L_fn (fun E => -1 + Complex.I * (k_fn E * (R : ℂ)) ^ 2 /
          (k_fn E * (R : ℂ) + Complex.I)) {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} := fun E hE => hL_rat E (Or.inr hE)
      refine ContinuousOn.congr ?_ h1
      intro E hE
      have ⟨_, hzI, _⟩ := hL_im_pos E (Or.inr hE)
      have hkr_c := (hcont_k E hE).mul (continuousWithinAt_const (b := (R : ℂ)))
      exact continuousWithinAt_const.add
        ((continuousWithinAt_const.mul (hkr_c.pow 2)).div (hkr_c.add continuousWithinAt_const) hzI)
    exact hL_cont.comp Complex.continuous_ofReal.continuousOn fun E hE => ⟨by simpa using hE, by simp⟩
  have hcont_P : ContinuousOn (fun E : ℝ => penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R)) (Ioi 0) := by
    have heq : Set.EqOn (fun E : ℝ => penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R))
        (fun E : ℝ => (exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ)).im) (Ioi 0) :=
      fun E (hE : 0 < E) => (exteriorLogDeriv_ofReal_im 1 (by positivity)).symm
    exact (Complex.continuous_im.comp_continuousOn hcont_real_L).congr heq
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ioi (0 : ℝ))) := by
    have hc : ContinuousOn a (Ioi 0) := by
      refine (continuousOn_const.mul hcont_P).div ((continuousOn_const.add hcont_real_L).norm.pow 2)
        fun E (hE : 0 < E) => ?_
      have hLim : (exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ)).im =
          penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R) := exteriorLogDeriv_ofReal_im 1 (by positivity)
      have hP : 0 < penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R) :=
        ((nicholson_penetrability_bounds 1).1 _ (by positivity)).2.2.1
      have hne : f + exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; rw [Complex.add_im, hLim, Complex.zero_im] at this; linarith
      exact (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hpres_meas : AEStronglyMeasurable p_res (volume.restrict (Ioi (0 : ℝ))) := by
    have hc : ContinuousOn p_res (Ioi 0) := by
      have heq : Set.EqOn p_res (fun E : ℝ =>
          4 * penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R) * (h_fn (E : ℂ)).im) (Ioi 0) :=
        fun E hE => by dsimp only [p_res, h_fn]; rw [hreal_eq E hE]
      refine ((continuousOn_const.mul hcont_P).mul
        (Complex.continuous_im.comp_continuousOn
          (hcont_h.comp Complex.continuous_ofReal.continuousOn fun E hE => ⟨by simpa using hE, by simp⟩))).congr heq
    exact hc.aestronglyMeasurable measurableSet_Ioi
  -- High-energy growth on imaginary axis: (γ * (L_fn (i γ)).im)⁻¹ → 0
  have hgrowth : Tendsto (fun γ : ℝ => (γ * (L_fn ((γ : ℂ) * Complex.I)).im)⁻¹) atTop (𝓝 0) := by
    have hL_top := (tendsto_exteriorLogDeriv_im_atTop 1 (R := Real.sqrt (2 * μ) / ℏ * R) (by positivity)).2
    have hev : ∀ᶠ γ : ℝ in atTop,
        (γ * (L_fn ((γ : ℂ) * Complex.I)).im)⁻¹ =
          (exteriorLogDeriv 1 (((Real.sqrt (γ / 2) : ℝ) : ℂ) * (1 + Complex.I) *
            ((Real.sqrt (2 * μ) / ℏ * R : ℝ) : ℂ))).im⁻¹ / γ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
      have hk_eq : k_fn ((γ : ℂ) * Complex.I) * (R : ℂ) =
          ((Real.sqrt (γ / 2) : ℝ) : ℂ) * (1 + Complex.I) * ((Real.sqrt (2 * μ) / ℏ * R : ℝ) : ℂ) := by
        -- Both squares equal (2μ/ℏ² * R²) (i γ) and both have positive real part!
        set w1 : ℂ := k_fn ((γ : ℂ) * Complex.I) * (R : ℂ)
        set w2 : ℂ := ((Real.sqrt (γ / 2) : ℝ) : ℂ) * (1 + Complex.I) * ((Real.sqrt (2 * μ) / ℏ * R : ℝ) : ℂ)
        have hsq1 : w1 ^ 2 = ((2 * μ * R ^ 2 * γ / ℏ ^ 2 : ℝ) : ℂ) * Complex.I := by
          have ⟨_, _, _, hsq⟩ := hsqrt_re_pos ((c_mass : ℂ) * ((γ : ℂ) * Complex.I))
            (Or.inl (by simp [Complex.mul_im]; exact mul_pos hcm_pos hγ))
          dsimp only [w1, k_fn]
          rw [mul_pow, hsq]
          dsimp only [c_mass]; push_cast; ring
        have hsq2 : w2 ^ 2 = ((2 * μ * R ^ 2 * γ / ℏ ^ 2 : ℝ) : ℂ) * Complex.I := by
          dsimp only [w2]
          rw [mul_pow, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
              Real.sq_sqrt (by positivity), mul_pow, div_pow, Real.sq_sqrt (by positivity)]
          have h1I : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; simp [Complex.I_sq]
          rw [h1I]; push_cast; ring
        have hdiff : (w1 - w2) * (w1 + w2) = 0 := by linear_combination hsq1 - hsq2
        have hre1 : 0 < w1.re := by
          have ⟨hre, _, _, _⟩ := hsqrt_re_pos ((c_mass : ℂ) * ((γ : ℂ) * Complex.I))
            (Or.inl (by simp [Complex.mul_im]; exact mul_pos hcm_pos hγ))
          dsimp only [w1, k_fn]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact mul_pos hre hR
        have hre2 : 0 < w2.re := by
          have h1 : w2.re = Real.sqrt (γ / 2) * (Real.sqrt (2 * μ) / ℏ * R) := by
            dsimp only [w2]
            simp [Complex.mul_re, Complex.mul_im]
          rw [h1]; positivity
        have hsum_ne : w1 + w2 ≠ 0 := fun h => by
          have := congrArg Complex.re h; rw [Complex.add_re, Complex.zero_re] at this; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_ne)
      dsimp only [L_fn]; rw [hk_eq, mul_inv, mul_comm, ← div_eq_mul_inv]
    exact hL_top.congr' (hev.mono fun _ h => h.symm)
  -- Apply finiteRange_causal_poisson_sum_rule (with trivial a_dummy = 0, so we get ∫ poissonKernel * Im h(E) ≤ (Im L(E))⁻¹!)
  refine ⟨hf_im, hpt_bounds, ha_meas, hpres_meas, fun E₀ γ hγ => ?_⟩
  intro E k_E
  have hsum := finiteRange_causal_poisson_sum_rule h_fn hdiff_h hcont_h
    (fun z hz => (hh_bounds z hz).1)
    (fun z => (L_fn z).im)
    (fun E₀' γ' hγ' => (hL_im_pos _ (Or.inl (by simp [hγ']))).2.2)
    (fun E₀' γ' hγ' => (hh_bounds _ (by simp [hγ'])).2)
    hgrowth
    (fun _ => 0) (fun _ => 1) (fun _ _ => zero_lt_one) (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (by simp [aestronglyMeasurable_const])
    (fun t ht => by
      simp only [sub_zero, Real.sqrt_one, sub_self, zero_div]
      have ⟨_, _, hLim⟩ := hL_im_pos (t : ℂ) (Or.inr ⟨by simpa using ht, by simp⟩)
      have hw_im : (f + L_fn (t : ℂ)).im = f.im + (L_fn (t : ℂ)).im := Complex.add_im _ _
      have hw_im_pos : 0 < (f + L_fn (t : ℂ)).im := by linarith
      dsimp only [h_fn]
      rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div, neg_neg]
      exact div_nonneg hw_im_pos.le (sq_nonneg _))
    E₀ γ hγ
  have hint_h : IntegrableOn (fun t : ℝ => poissonKernel E₀ γ t * (h_fn (t : ℂ)).im) (Ioi 0) volume := hsum.2.1
  have hbd_h : (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t * (h_fn (t : ℂ)).im) ≤ (L_fn E).im⁻¹ :=
    hsum.2.2.2.1.trans hsum.2.2.2.2
  -- Notice p_res t / P₁(k(t) R) = 4 * (h_fn (t : ℂ)).im for all t > 0!
  have hpres_div_eq : ∀ t ∈ Ioi (0 : ℝ),
      poissonKernel E₀ γ t * (p_res t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R)) =
      4 * (poissonKernel E₀ γ t * (h_fn (t : ℂ)).im) := fun t (ht : 0 < t) => by
    have hP_pos : 0 < penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R) :=
      ((nicholson_penetrability_bounds 1).1 _ (by positivity)).2.2.1
    dsimp only [p_res, h_fn]
    rw [hreal_eq t ht]
    have h1 : 4 * penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R) *
        (-(f + exteriorLogDeriv 1 ((Real.sqrt (2 * μ * t) / ℏ * R : ℝ) : ℂ))⁻¹).im /
        penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R) =
        4 * (-(f + exteriorLogDeriv 1 ((Real.sqrt (2 * μ * t) / ℏ * R : ℝ) : ℂ))⁻¹).im := by
      rw [mul_right_comm, mul_div_cancel_right₀ _ hP_pos.ne']
    rw [h1]; ring
  have hint_pres : IntegrableOn (fun t => poissonKernel E₀ γ t *
      (p_res t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) (Ioi 0) volume :=
    (hint_h.const_mul 4).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hpres_div_eq t ht).symm)
  have hbd_pres : (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
      (p_res t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) ≤ 4 / (L_fn E).im := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpres_div_eq, integral_const_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hbd_h (by norm_num)
  have ha_div_meas : AEStronglyMeasurable (fun t => poissonKernel E₀ γ t *
      (a t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) (volume.restrict (Ioi 0)) := by
    have hker_cont : Continuous (fun t => poissonKernel E₀ γ t) := by
      unfold poissonKernel
      refine continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun t => by positivity
    have hP_inv_meas : AEStronglyMeasurable
        (fun t => (penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))⁻¹) (volume.restrict (Ioi (0 : ℝ))) := by
      have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R)) (Ioi (0 : ℝ)) :=
        continuousOn_const.div hcont_P fun t ht => by
          have ht_pos : 0 < t := ht
          exact ((nicholson_penetrability_bounds 1).1 (Real.sqrt (2 * μ * t) / ℏ * R) (by positivity)).2.2.1.ne'
      have hce : ContinuousOn (fun t : ℝ => (penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))⁻¹) (Ioi (0 : ℝ)) :=
        hc.congr fun t _ => by dsimp only; rw [one_div]
      exact hce.aestronglyMeasurable measurableSet_Ioi
    have hdiv_eq : (fun t => a t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R)) =
        fun t => a t * (penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))⁻¹ := by
      ext t; exact div_eq_mul_inv _ _
    have hdiv_meas : AEStronglyMeasurable (fun t => a t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))
        (volume.restrict (Ioi 0)) := by
      rw [hdiv_eq]; exact ha_meas.mul hP_inv_meas
    exact hker_cont.aestronglyMeasurable.mul hdiv_meas
  have hint_a : IntegrableOn (fun t => poissonKernel E₀ γ t *
      (a t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) (Ioi 0) volume := by
    refine hint_pres.mono' ha_div_meas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hP_pos : 0 < penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R) :=
      ((nicholson_penetrability_bounds 1).1 _ (by positivity)).2.2.1
    have hker_nn : 0 ≤ poissonKernel E₀ γ t := by unfold poissonKernel; positivity
    have ⟨ha0, hale, _⟩ := hpt_bounds t ht
    rw [Real.norm_of_nonneg (mul_nonneg hker_nn (div_nonneg ha0 hP_pos.le))]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hale hP_pos.le) hker_nn
  have hbd_a : (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
      (a t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) ≤ 4 / (L_fn E).im := by
    have hle : (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        (a t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) ≤
        (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
          (p_res t / penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R))) := by
      refine setIntegral_mono_on hint_a hint_pres measurableSet_Ioi fun t (ht : 0 < t) => ?_
      have hP_pos : 0 < penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R) :=
        ((nicholson_penetrability_bounds 1).1 _ (by positivity)).2.2.1
      have hker_nn : 0 ≤ poissonKernel E₀ γ t := by unfold poissonKernel; positivity
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hpt_bounds t ht).2.1 hP_pos.le) hker_nn
    exact hle.trans hbd_pres
  exact ⟨hint_pres, hint_a, hbd_pres, hbd_a⟩

set_option maxHeartbeats 600000 in
/-- **Exact ratio-`1.000000` saturation lower bound of the explicit passive `p`-wave Robin family (Eq. (22)):**
At `x_r(kBT) = √(3/2) * kThermal ℏ μ kBT * R`, the thermal rate of `pWaveRobinAbsorption x_r`
converges to `g * pWaveFRConst * (ℏ R / μ)` as `kBT → 0⁺`! -/
theorem pWaveRobin_thermal_rate_saturates
    (g ℏ R μ : ℝ) (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hR : 0 < R) (hμ : 0 < μ) :
    ∀ ε > 0, ∀ᶠ kBT : ℝ in 𝓝[>] 0,
      let x_r := Real.sqrt (3 / 2) * (kThermal ℏ μ kBT * R)
      let a := fun E => pWaveRobinAbsorption x_r (Real.sqrt (2 * μ * E) / ℏ * R)
      IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * a E) (Ioi 0) volume ∧
      (g * pWaveFRConst - ε) * (ℏ * R / μ) ≤
        3 * g * K0Unit ℏ μ kBT * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a E) := by
  intro ε hε
  -- For small x_r > 0: integrate over the narrow Lorentzian window |x² - x_r²| ≤ x_r^{9/4}!
  -- On that window, x² ∈ [x_r² - x_r^{9/4}, x_r² + x_r^{9/4}] ⊂ (0, ∞):
  --   E = (ℏ² / (2 μ R²)) x², so β E = (3/2) (x² / x_r²) ≤ 3/2 * (1 + x_r^{1/4})
  --   P₁(x) = x³ / (1 + x²) ≥ x_r³ (1 - x_r^{1/4})^{3/2} / (1 + 2 x_r²)
  --   Γ_in + P₁(x) ≤ x_r^{5/2} (1 + 2 x_r^{1/2})
  --   Re(f₁ + L₁) = (x² - x_r²) / ((1 + x_r²)(1 + x²)) has |Re| ≤ |x² - x_r²|
  --   So a₁ ≥ 4 Γ_in P₁_min / ((x² - x_r²)² + Γ_max²),
  --   and ∫_{-x_r^{9/4}}^{x_r^{9/4}} du / (u² + Γ_max²) = (2 / Γ_max) arctan(x_r^{9/4} / Γ_max) → π / Γ_in!
  set C_p : ℝ := g * pWaveFRConst
  set F_low : ℝ → ℝ := fun s =>
    Real.exp (-(3 / 2) * s ^ ((1 : ℝ) / 4)) *
      ((1 - s ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) / (1 + 2 * s ^ 2)) *
      (1 / (1 + 2 * s ^ ((1 : ℝ) / 2))) *
      ((2 / Real.pi) * Real.arctan (s ^ (-(1 : ℝ) / 4) / (1 + 2 * s ^ ((1 : ℝ) / 2))))
  have hF_lim : Tendsto F_low (𝓝[>] 0) (𝓝 1) := by
    have hs14 : Tendsto (fun s : ℝ => s ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using
        (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 4) (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
    have hs12 : Tendsto (fun s : ℝ => s ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] using
        (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 2) (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun s : ℝ => Real.exp (-(3 / 2) * s ^ ((1 : ℝ) / 4))) (𝓝[>] 0) (𝓝 1) := by
      have hm : Tendsto (fun s : ℝ => -(3 / 2 : ℝ) * s ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
        have h := hs14.const_mul (-(3 / 2 : ℝ))
        rwa [mul_zero] at h
      have he := (Real.continuous_exp.tendsto 0).comp hm
      rwa [Real.exp_zero] at he
    have h2 : Tendsto (fun s : ℝ => (1 - s ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) / (1 + 2 * s ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have hnum : Tendsto (fun s : ℝ => (1 - s ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 1) := by
        have hsub : Tendsto (fun s : ℝ => 1 - s ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hs14
        rw [sub_zero] at hsub
        have hc := (Real.continuousAt_rpow_const 1 ((3 : ℝ) / 2) (Or.inl one_ne_zero)).tendsto.comp hsub
        rwa [Real.one_rpow] at hc
      have hden : Tendsto (fun s : ℝ => 1 + 2 * s ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun s : ℝ => 1 + 2 * s ^ 2) 0 := by fun_prop
        have h0 : (1 : ℝ) + 2 * (0 : ℝ) ^ 2 = 1 := by norm_num
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [h0])
      have hd := hnum.div hden one_ne_zero
      rwa [div_one] at hd
    have h3 : Tendsto (fun s : ℝ => 1 / (1 + 2 * s ^ ((1 : ℝ) / 2))) (𝓝[>] 0) (𝓝 1) := by
      have hden : Tendsto (fun s : ℝ => 1 + 2 * s ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 1) := by
        have ha : Tendsto (fun s : ℝ => 1 + 2 * s ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 (1 + 2 * 0)) :=
          tendsto_const_nhds.add (hs12.const_mul 2)
        rwa [mul_zero, add_zero] at ha
      have hd := tendsto_const_nhds (x := (1 : ℝ)).div hden one_ne_zero
      rwa [div_one] at hd
    have h4 : Tendsto (fun s : ℝ => (2 / Real.pi) *
        Real.arctan (s ^ (-(1 : ℝ) / 4) / (1 + 2 * s ^ ((1 : ℝ) / 2)))) (𝓝[>] 0) (𝓝 1) := by
      have hinv : Tendsto (fun s : ℝ => s ^ (-(1 : ℝ) / 4)) (𝓝[>] 0) atTop := by
        have hpos : Tendsto (fun s : ℝ => s ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs14
            (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => Real.rpow_pos_of_pos hs _)
        refine (tendsto_inv_nhdsGT_zero.comp hpos).congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
        simp only [Function.comp_apply, ← Real.rpow_neg hs.le]; congr 1; ring
      have hden : Tendsto (fun s : ℝ => 1 + 2 * s ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 1) := by
        have ha : Tendsto (fun s : ℝ => 1 + 2 * s ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 (1 + 2 * 0)) :=
          tendsto_const_nhds.add (hs12.const_mul 2)
        rwa [mul_zero, add_zero] at ha
      have harg : Tendsto (fun s : ℝ => s ^ (-(1 : ℝ) / 4) / (1 + 2 * s ^ ((1 : ℝ) / 2))) (𝓝[>] 0) atTop := by
        have hden_le : ∀ᶠ s : ℝ in 𝓝[>] 0, 1 + 2 * s ^ ((1 : ℝ) / 2) ≤ 2 :=
          (hden.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h => h.le
        have hhalf : Tendsto (fun s : ℝ => s ^ (-(1 : ℝ) / 4) * (1 / 2)) (𝓝[>] 0) atTop :=
          Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) hinv
        refine Filter.tendsto_atTop_mono' _ ?_ hhalf
        filter_upwards [self_mem_nhdsWithin, hden_le] with s (hs : 0 < s) hle
        have hinv_le : (1 : ℝ) / 2 ≤ (1 + 2 * s ^ ((1 : ℝ) / 2))⁻¹ := by
          conv_lhs => rw [one_div]
          exact inv_anti₀ (show (0 : ℝ) < 1 + 2 * s ^ ((1 : ℝ) / 2) by positivity) hle
        calc s ^ (-(1 : ℝ) / 4) * (1 / 2)
            ≤ s ^ (-(1 : ℝ) / 4) * (1 + 2 * s ^ ((1 : ℝ) / 2))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le (Real.rpow_pos_of_pos hs _).le
          _ = s ^ (-(1 : ℝ) / 4) / (1 + 2 * s ^ ((1 : ℝ) / 2)) := (div_eq_mul_inv _ _).symm
      have hatan : Tendsto (fun s : ℝ => Real.arctan (s ^ (-(1 : ℝ) / 4) / (1 + 2 * s ^ ((1 : ℝ) / 2))))
          (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
      have hmul := hatan.const_mul (2 / Real.pi)
      have heq1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
      rwa [heq1] at hmul
    have hall := ((h1.mul h2).mul h3).mul h4
    rw [one_mul, one_mul, one_mul] at hall
    exact hall
  -- Map kBT → x_r(kBT) → 0⁺
  set xr_fn : ℝ → ℝ := fun kBT => Real.sqrt (3 / 2) * (kThermal ℏ μ kBT * R)
  have hxr_lim : Tendsto xr_fn (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun kBT (hkBT : 0 < kBT) => show 0 < xr_fn kBT by unfold xr_fn kThermal; positivity)
    have hc : ContinuousAt xr_fn 0 := by unfold xr_fn kThermal; fun_prop
    have h0 : xr_fn 0 = 0 := by unfold xr_fn kThermal; simp
    simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hF_kBT : Tendsto (fun kBT => F_low (xr_fn kBT)) (𝓝[>] 0) (𝓝 1) := hF_lim.comp hxr_lim
  have hC_nn : 0 ≤ C_p := mul_nonneg hg (by linarith [pwave_fr_numeric_bracket.1])
  have hF_ev : ∀ᶠ kBT : ℝ in 𝓝[>] 0, 1 - ε / (C_p + 1) < F_low (xr_fn kBT) :=
    hF_kBT.eventually (Ioi_mem_nhds (by have hpos : 0 < ε / (C_p + 1) := div_pos hε (by linarith); linarith))
  have hxr_small : ∀ᶠ kBT : ℝ in 𝓝[>] 0, xr_fn kBT < 1 / 16 :=
    (hxr_lim.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hF_ev, hxr_small] with kBT (hkBT : 0 < kBT) hF_gt hxr_lt
  intro x_r a
  have hxr_pos : 0 < x_r := by dsimp only [x_r]; unfold kThermal; positivity
  have ⟨_, hpt, ha_meas, _, _⟩ := pWaveRobin_passive_and_causal_poisson ℏ R μ x_r hℏ hR hμ hxr_pos
  have hint_th : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * a E) (Ioi 0) volume := by
    have hneg : -(kBT⁻¹) < 0 := by linarith [inv_pos.mpr hkBT]
    have hdom : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * 4) (Ioi 0) volume := by
      unfold thermalWeight
      have h1 := (integrableOn_exp_mul_Ioi hneg 0).const_mul (kBT⁻¹ * 4)
      refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun E _ => ?_)
      dsimp only; ring
    have hw_cont : Continuous (thermalWeight (kBT⁻¹)) := by unfold thermalWeight; fun_prop
    refine hdom.mono' (hw_cont.aestronglyMeasurable.mul ha_meas) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E (hE : 0 < E) => ?_
    have hw_nn : 0 ≤ thermalWeight (kBT⁻¹) E := by unfold thermalWeight; positivity
    have ⟨ha0, hale, hp4⟩ := hpt E hE
    rw [Real.norm_of_nonneg (mul_nonneg hw_nn ha0)]
    exact mul_le_mul_of_nonneg_left (hale.trans hp4) hw_nn
  refine ⟨hint_th, ?_⟩
  -- Restrict thermal integral to E ∈ [E_lo, E_hi] where x² ∈ [x_r² - δ, x_r² + δ], δ = x_r^{9/4}!
  set δ : ℝ := x_r ^ ((9 : ℝ) / 4)
  have hxr14_lt : x_r ^ ((1 : ℝ) / 4) < 1 / 2 := by
    have h1 : (1 / 16 : ℝ) ^ ((1 : ℝ) / 4) = 1 / 2 := by
      have : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h1]
    exact Real.rpow_lt_rpow hxr_pos.le hxr_lt (by norm_num)
  have hδ_eq : δ = x_r ^ 2 * x_r ^ ((1 : ℝ) / 4) := by
    dsimp only [δ]; rw [← Real.rpow_natCast x_r 2, ← Real.rpow_add hxr_pos]; congr 1; norm_num
  have hδ_lt : δ < x_r ^ 2 / 2 := by rw [hδ_eq]; nlinarith [sq_pos_of_pos hxr_pos]
  set E_scale : ℝ := ℏ ^ 2 / (2 * μ * R ^ 2)
  have hEs_pos : 0 < E_scale := by positivity
  set E_lo : ℝ := E_scale * (x_r ^ 2 - δ)
  set E_hi : ℝ := E_scale * (x_r ^ 2 + δ)
  have hElo_pos : 0 < E_lo := by dsimp only [E_lo]; nlinarith [sq_pos_of_pos hxr_pos]
  have hElo_lt : E_lo < E_hi := by dsimp only [E_lo, E_hi]; nlinarith [show 0 < δ by positivity]
  have hsub : Ioc E_lo E_hi ⊆ Ioi (0 : ℝ) := fun E hE => lt_trans hElo_pos hE.1
  -- Set Γ_max = x_r^{5/2} * (1 + 2 x_r^{1/2})
  set Γ_in : ℝ := x_r ^ ((5 : ℝ) / 2)
  set Γ_max : ℝ := Γ_in * (1 + 2 * x_r ^ ((1 : ℝ) / 2))
  have hΓin_pos : 0 < Γ_in := by positivity
  have hΓmax_pos : 0 < Γ_max := by positivity
  -- Lower bound integrand on E ∈ (E_lo, E_hi]:
  set W_lo : ℝ := kBT⁻¹ * Real.exp (-(3 / 2) * (1 + x_r ^ ((1 : ℝ) / 4)))
  set P_lo : ℝ := x_r ^ 3 * (1 - x_r ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) / (1 + 2 * x_r ^ 2)
  have hWlo_pos : 0 < W_lo := by positivity
  have hPlo_pos : 0 < P_lo := by
    dsimp only [P_lo]
    have : 0 < 1 - x_r ^ ((1 : ℝ) / 4) := by linarith
    positivity
  have hpt_win : ∀ E ∈ Ioc E_lo E_hi,
      W_lo * (4 * Γ_in * P_lo / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2)) ≤
      thermalWeight (kBT⁻¹) E * a E := by
    intro E hE
    have hE_pos : 0 < E := lt_trans hElo_pos hE.1
    set x := Real.sqrt (2 * μ * E) / ℏ * R
    have hx_pos : 0 < x := by positivity
    have hx_sq : x ^ 2 = E / E_scale := by
      dsimp only [x, E_scale]
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hℏ.ne', hμ.ne', hR.ne']
    have hx2_lo : x_r ^ 2 - δ ≤ x ^ 2 := by
      rw [hx_sq, le_div_iff₀ hEs_pos]; linarith [hE.1]
    have hx2_hi : x ^ 2 ≤ x_r ^ 2 + δ := by
      rw [hx_sq, div_le_iff₀ hEs_pos]; linarith [hE.2]
    -- Thermal weight bound: β E ≤ (3/2)(1 + x_r^{1/4})
    have hβE_eq : kBT⁻¹ * E_scale * x_r ^ 2 = 3 / 2 := by
      dsimp only [E_scale, x_r]; unfold kThermal
      rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hkBT.ne', hℏ.ne', hμ.ne', hR.ne']
    have hw_ge : W_lo ≤ thermalWeight (kBT⁻¹) E := by
      unfold thermalWeight; dsimp only [W_lo]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hE_le : E ≤ E_scale * x_r ^ 2 * (1 + x_r ^ ((1 : ℝ) / 4)) := by
        have h1 : E ≤ E_scale * (x_r ^ 2 + δ) := hE.2
        rw [hδ_eq] at h1
        linarith
      have h1 : kBT⁻¹ * E ≤ (3 / 2) * (1 + x_r ^ ((1 : ℝ) / 4)) := by
        calc kBT⁻¹ * E ≤ kBT⁻¹ * (E_scale * x_r ^ 2 * (1 + x_r ^ ((1 : ℝ) / 4))) :=
              mul_le_mul_of_nonneg_left hE_le (by positivity)
          _ = (kBT⁻¹ * E_scale * x_r ^ 2) * (1 + x_r ^ ((1 : ℝ) / 4)) := by ring
          _ = (3 / 2) * (1 + x_r ^ ((1 : ℝ) / 4)) := by rw [hβE_eq]
      linarith
    -- Penetrability bounds: P_lo ≤ P₁(x) ≤ 2 x_r^3
    have hP_eq : penetrability 1 x = x ^ 3 / (1 + x ^ 2) := (exteriorLogDeriv_one_real hx_pos).2
    have h1sub_pos : 0 < 1 - x_r ^ ((1 : ℝ) / 4) := by linarith
    have hx3_ge : x_r ^ 3 * (1 - x_r ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) ≤ x ^ 3 := by
      have h1 : x_r ^ 2 * (1 - x_r ^ ((1 : ℝ) / 4)) ≤ x ^ 2 := by rw [hδ_eq] at hx2_lo; linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.mul_rpow (sq_nonneg x_r) h1sub_pos.le] at h2
      have ha1 : (x_r ^ 2) ^ ((3 : ℝ) / 2) = x_r ^ 3 := by
        rw [← Real.rpow_natCast x_r 2, ← Real.rpow_mul hxr_pos.le,
            show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have ha2 : (x ^ 2) ^ ((3 : ℝ) / 2) = x ^ 3 := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le,
            show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rwa [ha1, ha2] at h2
    have h1x2_le : 1 + x ^ 2 ≤ 1 + 2 * x_r ^ 2 := by linarith [hδ_lt, hx2_hi]
    have hP_ge : P_lo ≤ penetrability 1 x := by
      rw [hP_eq]; dsimp only [P_lo]
      calc x_r ^ 3 * (1 - x_r ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) / (1 + 2 * x_r ^ 2)
          ≤ x ^ 3 / (1 + 2 * x_r ^ 2) := div_le_div_of_nonneg_right hx3_ge (by positivity)
        _ ≤ x ^ 3 / (1 + x ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) h1x2_le
    have hP_le : penetrability 1 x ≤ 2 * x_r ^ 3 := by
      rw [hP_eq]
      have hx2_le32 : x ^ 2 ≤ (3 / 2) * x_r ^ 2 := by linarith [hδ_lt, hx2_hi]
      have hx3_sq : (x ^ 3) ^ 2 ≤ (2 * x_r ^ 3) ^ 2 := by
        calc (x ^ 3) ^ 2 = (x ^ 2) ^ 3 := by ring
          _ ≤ ((3 / 2) * x_r ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg x) hx2_le32 3
          _ = (27 / 8) * (x_r ^ 3) ^ 2 := by ring
          _ ≤ 4 * (x_r ^ 3) ^ 2 := by nlinarith [sq_nonneg (x_r ^ 3)]
          _ = (2 * x_r ^ 3) ^ 2 := by ring
      have hx3_le : x ^ 3 ≤ 2 * x_r ^ 3 := by
        nlinarith [pow_pos hx_pos 3, pow_pos hxr_pos 3]
      calc x ^ 3 / (1 + x ^ 2) ≤ x ^ 3 := div_le_self (by positivity) (by nlinarith [sq_nonneg x])
        _ ≤ 2 * x_r ^ 3 := hx3_le
    -- Denominator bound: ‖f₁ + L₁(x)‖² ≤ (x² - x_r²)² + Γ_max²
    have hden_le : ‖pWaveRobinF x_r + exteriorLogDeriv 1 (x : ℂ)‖ ^ 2 ≤
        (E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2 := by
      have hL1 := (exteriorLogDeriv_one_real hx_pos).1
      rw [hL1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (pWaveRobinF x_r + (((-(1 / (1 + x ^ 2)) : ℝ) : ℂ) +
          Complex.I * ((x ^ 3 / (1 + x ^ 2) : ℝ) : ℂ))).re =
          (x ^ 2 - x_r ^ 2) / ((1 + x_r ^ 2) * (1 + x ^ 2)) := by
        dsimp only [pWaveRobinF]
        rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
            Complex.mul_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
        have h1 : (1 + x_r ^ 2 : ℝ) ≠ 0 := by positivity
        have h2 : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      have him : (pWaveRobinF x_r + (((-(1 / (1 + x ^ 2)) : ℝ) : ℂ) +
          Complex.I * ((x ^ 3 / (1 + x ^ 2) : ℝ) : ℂ))).im =
          Γ_in + penetrability 1 x := by
        dsimp only [pWaveRobinF, Γ_in]; rw [hP_eq]
        rw [Complex.add_im, Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im,
            Complex.mul_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hre, him, ← sq, ← sq]
      have hre_sq : ((x ^ 2 - x_r ^ 2) / ((1 + x_r ^ 2) * (1 + x ^ 2))) ^ 2 ≤ (E / E_scale - x_r ^ 2) ^ 2 := by
        rw [hx_sq, div_pow]
        have h1 : 1 ≤ (1 + x_r ^ 2) * (1 + E / E_scale) :=
          one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg x_r]) (by linarith [div_pos hE_pos hEs_pos])
        have hden_ge1 : 1 ≤ ((1 + x_r ^ 2) * (1 + E / E_scale)) ^ 2 := one_le_pow₀ h1
        exact div_le_self (sq_nonneg _) hden_ge1
      have him_sq : (Γ_in + penetrability 1 x) ^ 2 ≤ Γ_max ^ 2 := by
        have hxr_mul : Γ_in * x_r ^ ((1 : ℝ) / 2) = x_r ^ 3 := by
          dsimp only [Γ_in]; rw [← Real.rpow_add hxr_pos]
          have : (5 : ℝ) / 2 + 1 / 2 = (3 : ℕ) := by norm_num
          rw [this, Real.rpow_natCast]
        have hΓ_eq : Γ_max = Γ_in + 2 * x_r ^ 3 := by
          dsimp only [Γ_max]; rw [mul_add, mul_one, ← mul_assoc, mul_comm Γ_in 2, mul_assoc, hxr_mul]
        have hle : Γ_in + penetrability 1 x ≤ Γ_max := by rw [hΓ_eq]; linarith [hP_le]
        exact pow_le_pow_left₀ (add_nonneg hΓin_pos.le (hPlo_pos.le.trans hP_ge)) hle 2
      exact add_le_add hre_sq him_sq
    have ha_ge : 4 * Γ_in * P_lo / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2) ≤ a E := by
      dsimp only [a, pWaveRobinAbsorption]
      have hnorm_pos : 0 < ‖pWaveRobinF x_r + exteriorLogDeriv 1 (x : ℂ)‖ ^ 2 := by
        have hL1 := (exteriorLogDeriv_one_real hx_pos).1
        have him_pos : 0 < (pWaveRobinF x_r + exteriorLogDeriv 1 (x : ℂ)).im := by
          rw [hL1]; dsimp only [pWaveRobinF]
          rw [Complex.add_im, Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im,
              Complex.mul_im, Complex.mul_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
          have hp1 : 0 < x_r ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hxr_pos _
          have hp2 : 0 < x ^ 3 / (1 + x ^ 2) := by positivity
          linarith
        have hne : pWaveRobinF x_r + exteriorLogDeriv 1 (x : ℂ) ≠ 0 := fun h => by
          rw [h, Complex.zero_im] at him_pos; exact lt_irrefl _ him_pos
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      calc 4 * Γ_in * P_lo / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2)
          ≤ 4 * Γ_in * penetrability 1 x / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP_ge (by positivity)) (by positivity)
        _ ≤ 4 * Γ_in * penetrability 1 x / ‖pWaveRobinF x_r + exteriorLogDeriv 1 (x : ℂ)‖ ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hPlo_pos.le.trans hP_ge)) hnorm_pos hden_le
    exact mul_le_mul hw_ge ha_ge (by positivity) (by unfold thermalWeight; positivity)
  -- Integrate the exact Lorentzian on (E_lo, E_hi] via arctan!
  have hlor_eval : ∫ E in Ioc E_lo E_hi, 1 / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2) =
      E_scale * (2 / Γ_max) * Real.arctan (δ / Γ_max) := by
    rw [← intervalIntegral.integral_of_le hElo_lt.le]
    set F_anti : ℝ → ℝ := fun E => (E_scale / Γ_max) * Real.arctan ((E / E_scale - x_r ^ 2) / Γ_max)
    have hderiv : ∀ E ∈ uIcc E_lo E_hi,
        HasDerivAt F_anti (1 / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2)) E := fun E _ => by
      have hinner : HasDerivAt (fun t : ℝ => (t / E_scale - x_r ^ 2) / Γ_max) (1 / (E_scale * Γ_max)) E := by
        have h1 : HasDerivAt (fun t : ℝ => t / E_scale - x_r ^ 2) (1 / E_scale) E := by
          simpa using ((hasDerivAt_id E).div_const E_scale).sub_const (x_r ^ 2)
        have h2 := h1.div_const Γ_max
        refine h2.congr_deriv ?_; field_simp [hEs_pos.ne', hΓmax_pos.ne']
      have hatan := (Real.hasDerivAt_arctan _).comp E hinner
      have hmul := hatan.const_mul (E_scale / Γ_max)
      refine hmul.congr_deriv ?_
      have hden1 : 1 + ((E / E_scale - x_r ^ 2) / Γ_max) ^ 2 ≠ 0 := by positivity
      have hden2 : (E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2 ≠ 0 := by positivity
      field_simp [hEs_pos.ne', hΓmax_pos.ne', hden1, hden2]; ring
    have hcont : ContinuousOn (fun E : ℝ => 1 / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2)) (uIcc E_lo E_hi) :=
      continuousOn_const.div
        ((((continuousOn_id.div_const _).sub continuousOn_const).pow 2).add continuousOn_const)
        fun _ _ => by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F_anti, E_hi, E_lo]
    have h1 : (E_scale * (x_r ^ 2 + δ) / E_scale - x_r ^ 2) / Γ_max = δ / Γ_max := by
      rw [mul_div_cancel_left₀ _ hEs_pos.ne']; ring
    have h2 : (E_scale * (x_r ^ 2 - δ) / E_scale - x_r ^ 2) / Γ_max = -(δ / Γ_max) := by
      rw [mul_div_cancel_left₀ _ hEs_pos.ne']; ring
    rw [h1, h2, Real.arctan_neg]; ring
  have hlor_int : IntegrableOn
      (fun E => W_lo * (4 * Γ_in * P_lo / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2)))
      (Ioc E_lo E_hi) volume := by
    have hc : ContinuousOn
        (fun E => W_lo * (4 * Γ_in * P_lo / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2)))
        (Icc E_lo E_hi) :=
      continuousOn_const.mul (continuousOn_const.div
        ((((continuousOn_id.div_const _).sub continuousOn_const).pow 2).add continuousOn_const)
        fun _ _ => by positivity)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_lb1 : ∫ E in Ioc E_lo E_hi,
      W_lo * (4 * Γ_in * P_lo / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2)) ≤
      ∫ E in Ioc E_lo E_hi, thermalWeight (kBT⁻¹) E * a E :=
    setIntegral_mono_on hlor_int (hint_th.mono_set hsub) measurableSet_Ioc hpt_win
  have hint_lb2 : ∫ E in Ioc E_lo E_hi, thermalWeight (kBT⁻¹) E * a E ≤
      ∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a E := by
    refine setIntegral_mono_set hint_th ?_ (Filter.Eventually.of_forall hsub)
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE =>
      mul_nonneg (by unfold thermalWeight; positivity) (hpt E hE).1
  have hlor_val : ∫ E in Ioc E_lo E_hi,
      W_lo * (4 * Γ_in * P_lo / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2)) =
      W_lo * (4 * Γ_in * P_lo) * (E_scale * (2 / Γ_max) * Real.arctan (δ / Γ_max)) := by
    have hfun : (fun E => W_lo * (4 * Γ_in * P_lo / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2))) =
        fun E => (W_lo * (4 * Γ_in * P_lo)) * (1 / ((E / E_scale - x_r ^ 2) ^ 2 + Γ_max ^ 2)) := by
      ext E; ring
    rw [hfun, integral_const_mul, hlor_eval]
  -- Algebraic assembly: 3 g K0Unit * hlor_val = C_p * F_low x_r * (ℏ R / μ)!
  have hassem : 3 * g * K0Unit ℏ μ kBT *
      (W_lo * (4 * Γ_in * P_lo) * (E_scale * (2 / Γ_max) * Real.arctan (δ / Γ_max))) =
      C_p * F_low x_r * (ℏ * R / μ) := by
    -- Express K0Unit = (2 √π / (k_th R)) (ℏ R / μ)
    set x_th := kThermal ℏ μ kBT * R
    have hxth_pos : 0 < x_th := by dsimp only [x_th]; unfold kThermal; positivity
    have hK0_eq : K0Unit ℏ μ kBT = (2 * Real.sqrt Real.pi / x_th) * (ℏ * R / μ) := by
      unfold K0Unit; dsimp only [x_th]; unfold kThermal
      have hsq1 : Real.sqrt (2 * Real.pi / (μ * kBT)) =
          Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt (μ * kBT) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
      have hsq3 : Real.sqrt (2 * μ * kBT) = Real.sqrt 2 * Real.sqrt (μ * kBT) := by
        rw [mul_assoc, Real.sqrt_mul (by norm_num)]
      rw [hsq1, hsq3]
      have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne1 : Real.sqrt 2 ≠ 0 := by positivity
      have hne2 : Real.sqrt (μ * kBT) ≠ 0 := by positivity
      have hdiv2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by rw [div_eq_iff hne1]; exact h2sq.symm
      calc ℏ ^ 2 / μ * (Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt (μ * kBT))
          = (2 / Real.sqrt 2) * Real.sqrt Real.pi / (Real.sqrt (μ * kBT) / ℏ * R) * (ℏ * R / μ) := by
              rw [hdiv2]; field_simp [hℏ.ne', hμ.ne', hR.ne', hne2]
        _ = 2 * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt (μ * kBT) / ℏ * R) * (ℏ * R / μ) := by
              field_simp [hne1, hne2, hℏ.ne', hμ.ne', hR.ne']
    have hEscale_kBT : kBT⁻¹ * E_scale = (x_th ^ 2)⁻¹ := by
      dsimp only [E_scale, x_th]; unfold kThermal
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hkBT.ne', hℏ.ne', hμ.ne', hR.ne']
    have hxr3_eq : x_r ^ 3 = (3 / 2 : ℝ) ^ ((3 : ℝ) / 2) * x_th ^ 3 := by
      dsimp only [x_r]; rw [mul_pow]
      have h1 : Real.sqrt (3 / 2) ^ 3 = (3 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h1]
    have hexp_split : Real.exp (-(3 / 2) * (1 + x_r ^ ((1 : ℝ) / 4))) =
        (Real.exp 1) ^ (-(3 : ℝ) / 2) * Real.exp (-(3 / 2) * x_r ^ ((1 : ℝ) / 4)) := by
      rw [show -(3 / 2 : ℝ) * (1 + x_r ^ ((1 : ℝ) / 4)) = (-(3 : ℝ) / 2) + -(3 / 2) * x_r ^ ((1 : ℝ) / 4) by ring,
          Real.exp_add, ← Real.exp_one_rpow (-(3 : ℝ) / 2)]
    have h32_exp : (3 / 2 : ℝ) ^ ((3 : ℝ) / 2) * (Real.exp 1) ^ (-(3 : ℝ) / 2) =
        (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2) := by
      rw [show 3 / (2 * Real.exp 1) = (3 / 2) / Real.exp 1 by ring,
          Real.div_rpow (by norm_num) (Real.exp_pos 1).le,
          div_eq_mul_inv ((3 / 2 : ℝ) ^ ((3 : ℝ) / 2)),
          ← Real.rpow_neg (Real.exp_pos 1).le,
          show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring]
    have hδ_Γ : δ / Γ_max = x_r ^ (-(1 : ℝ) / 4) / (1 + 2 * x_r ^ ((1 : ℝ) / 2)) := by
      dsimp only [δ, Γ_max, Γ_in]
      rw [div_mul_eq_div_div, ← Real.rpow_sub hxr_pos]
      congr 2; norm_num
    have hpi32 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
    rw [hK0_eq, hδ_Γ]
    dsimp only [C_p, pWaveFRConst, F_low, W_lo, P_lo, Γ_max]
    rw [hexp_split, hxr3_eq, hpi32, ← h32_exp]
    have h1 : kBT⁻¹ * E_scale = (x_th ^ 2)⁻¹ := hEscale_kBT
    have hne_g1 : 1 + 2 * x_r ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
    have hne_g2 : 1 + 2 * x_r ^ 2 ≠ 0 := by positivity
    calc 3 * g * ((2 * Real.sqrt Real.pi / x_th) * (ℏ * R / μ)) *
          (kBT⁻¹ * (Real.exp 1 ^ (-(3 : ℝ) / 2) * Real.exp (-(3 / 2) * x_r ^ ((1 : ℝ) / 4))) *
            (4 * Γ_in * ((3 / 2) ^ ((3 : ℝ) / 2) * x_th ^ 3 * (1 - x_r ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) /
              (1 + 2 * x_r ^ 2))) *
            (E_scale * (2 / (Γ_in * (1 + 2 * x_r ^ ((1 : ℝ) / 2)))) *
              Real.arctan (x_r ^ (-(1 : ℝ) / 4) / (1 + 2 * x_r ^ ((1 : ℝ) / 2)))))
        = (kBT⁻¹ * E_scale * x_th ^ 2) *
          (g * (24 * (Real.pi * Real.sqrt Real.pi) * ((3 / 2) ^ ((3 : ℝ) / 2) * Real.exp 1 ^ (-(3 : ℝ) / 2))) *
            (Real.exp (-(3 / 2) * x_r ^ ((1 : ℝ) / 4)) *
              ((1 - x_r ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) / (1 + 2 * x_r ^ 2)) *
              (1 / (1 + 2 * x_r ^ ((1 : ℝ) / 2))) *
              ((2 / Real.pi) * Real.arctan (x_r ^ (-(1 : ℝ) / 4) / (1 + 2 * x_r ^ ((1 : ℝ) / 2))))) *
            (ℏ * R / μ)) := by
            field_simp [hxth_pos.ne', hΓin_pos.ne', hne_g1, hne_g2, Real.pi_ne_zero]; ring
      _ = _ := by rw [h1, inv_mul_cancel₀ (pow_ne_zero 2 hxth_pos.ne'), one_mul]
  have hF_ge_C : C_p - ε ≤ C_p * F_low x_r := by
    have h1 : 1 - ε / (C_p + 1) ≤ F_low x_r := hF_gt.le
    have h2 : C_p * (ε / (C_p + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < C_p + 1)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hC_nn]
  have hrate_ge : C_p * F_low x_r * (ℏ * R / μ) ≤
      3 * g * K0Unit ℏ μ kBT * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a E) := by
    rw [← hassem, ← hlor_val]
    exact mul_le_mul_of_nonneg_left (hint_lb1.trans hint_lb2) (by unfold K0Unit; positivity)
  calc (C_p - ε) * (ℏ * R / μ)
      ≤ C_p * F_low x_r * (ℏ * R / μ) := mul_le_mul_of_nonneg_right hF_ge_C (by positivity)
    _ ≤ 3 * g * K0Unit ℏ μ kBT * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a E) := hrate_ge

/-! ### 3. Elementary Stirling-Free Double-Factorial Lower Bound, Actual `I_ℓ(β)` Factorial Decay, and `k_th R → 0⁺` Limit -/

/-- **Elementary 5-line double-factorial lower bound:**
For every `ℓ ≥ 1`, `(2 ℓ / e)^ℓ ≤ (2 ℓ - 1)‼`!
(Proof: `f(t) = (1 + t) log(1 + t) - (1 - t) log(1 - t) - 2 t` has `f(0) = 0` and
`f'(t) = log(1 - t²) ≤ 0` on `[0, 1)`, giving `((ℓ+1)/ℓ)^ℓ ≤ e (2ℓ+1)/(2ℓ+2)` at `t = 1/(2ℓ+1)`!) -/
theorem doubleFactorial_ge_pow_div_exp (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (2 * (ℓ : ℝ) / Real.exp 1) ^ ℓ ≤ ((2 * ℓ - 1)‼ : ℝ) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have h1df : (2 * 1 - 1)‼ = 1 := by decide
    simp only [h1df, Nat.cast_one, pow_one, mul_one]
    rw [div_le_one (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  | succ k hk ih =>
    -- Induction step: (2(k+1)/e)^{k+1} = (2k/e)^k * (2/e) * (k+1) * ((k+1)/k)^k ≤ (2k-1)!! * (2k+1) = (2(k+1)-1)!!
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep_ineq : (2 / Real.exp 1) * ((k : ℝ) + 1) * (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ 2 * (k : ℝ) + 1 := by
      -- Take log: equivalent to k log((k+1)/k) + log((2k+2)/(2k+1)) ≤ 1, which is f(1/(2k+1)) ≤ 0!
      set t : ℝ := 1 / (2 * (k : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < 1 := by dsimp only [t]; rw [div_lt_one (by positivity)]; linarith
      set f : ℝ → ℝ := fun u => (1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u) - 2 * u
      have hf_deriv : ∀ u ∈ Icc (0 : ℝ) t, HasDerivAt f (Real.log (1 - u ^ 2)) u := fun u hu => by
        have h1u : 0 < 1 + u := by linarith [hu.1]
        have h1mu : 0 < 1 - u := by linarith [hu.2]
        have hd1 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x))
            (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u := by
          have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
          exact hlin.mul (hlin.log h1u.ne')
        have hd2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x))
            ((-1) * Real.log (1 - u) + (1 - u) * (-1 / (1 - u))) u := by
          have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
          exact hlin.mul (hlin.log h1mu.ne')
        have hd3 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
        refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
        rw [mul_one_div_cancel h1u.ne', neg_div, mul_neg, mul_one_div_cancel h1mu.ne',
            show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, Real.log_mul h1u.ne' h1mu.ne']
        ring
      have hf_anti : AntitoneOn f (Icc 0 t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
          (fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            exact (hf_deriv u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            rw [(hf_deriv u (Ioo_subset_Icc_self hu)).deriv]
            exact Real.log_nonpos (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]))
      have hft_le : f t ≤ 0 := by
        have h0 : f 0 = 0 := by simp [f]
        rw [← h0]
        exact hf_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
      -- Convert f(t) ≤ 0 into k log((k+1)/k) + log((2k+2)/(2k+1)) ≤ 1!
      have h1pt : 1 + t = (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) := by
        dsimp only [t]; field_simp [(by positivity : 2 * (k : ℝ) + 1 ≠ 0)]; ring
      have h1mt : 1 - t = (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
        dsimp only [t]; field_simp [(by positivity : 2 * (k : ℝ) + 1 ≠ 0)]; ring
      have hlog_bd : (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) +
          Real.log ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)) ≤ 1 := by
        have hratio : ((k : ℝ) + 1) / (k : ℝ) = (1 + t) / (1 - t) := by
          rw [h1pt, h1mt]; field_simp [(by positivity : 2 * (k : ℝ) + 1 ≠ 0), hk_pos.ne']
        rw [hratio, Real.log_div (by linarith) (by linarith), ← h1pt]
        have hmul : 2 * t * ((k : ℝ) * (Real.log (1 + t) - Real.log (1 - t)) + Real.log (1 + t) - 1) = f t := by
          dsimp only [f, t]; field_simp [(by positivity : 2 * (k : ℝ) + 1 ≠ 0)]; ring
        nlinarith [hft_le, ht_pos]
      have hexp_le := Real.exp_le_exp.mpr hlog_bd
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp_le
      have hrearr : (2 / Real.exp 1) * ((k : ℝ) + 1) * (((k : ℝ) + 1) / (k : ℝ)) ^ k =
          (2 * (k : ℝ) + 1) * ((((k : ℝ) + 1) / (k : ℝ)) ^ k * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)) / Real.exp 1) := by
        field_simp [(by positivity : 2 * (k : ℝ) + 1 ≠ 0), (Real.exp_pos 1).ne']
      rw [hrearr]
      have hdiv1 : (((k : ℝ) + 1) / (k : ℝ)) ^ k * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)) / Real.exp 1 ≤ 1 :=
        (div_le_one (Real.exp_pos 1)).mpr hexp_le
      nlinarith [show (0 : ℝ) < 2 * (k : ℝ) + 1 by positivity]
    have hpow_eq : (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) =
        (2 * (k : ℝ) / Real.exp 1) ^ k * ((2 / Real.exp 1) * ((k : ℝ) + 1) * (((k : ℝ) + 1) / (k : ℝ)) ^ k) := by
      push_cast
      rw [pow_succ, div_pow, div_pow, div_pow]
      field_simp [hk_pos.ne', (Real.exp_pos 1).ne']
      rw [mul_pow, mul_pow]; ring
    have hdf_succ : ((2 * (k + 1) - 1)‼ : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k - 1)‼ : ℝ) := by
      have h1 : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
      have h2 : (2 * k - 1) + 2 = 2 * k + 1 := by omega
      rw [h2]; push_cast; ring
    rw [hpow_eq, hdf_succ]
    calc (2 * (k : ℝ) / Real.exp 1) ^ k * ((2 / Real.exp 1) * ((k : ℝ) + 1) * (((k : ℝ) + 1) / (k : ℝ)) ^ k)
        ≤ ((2 * k - 1)‼ : ℝ) * (2 * (k : ℝ) + 1) :=
          mul_le_mul ih hstep_ineq (by positivity) (by positivity)
      _ = (2 * (k : ℝ) + 1) * ((2 * k - 1)‼ : ℝ) := by ring

/-- **Actual `I_ℓ(β)` factorial decay bound (Theorem 2.2(1)–(2)):**
There exists a universal constant `C₂ > 0` (independent of `ℓ ≥ 1`, `k_th R ∈ (0, 1/4]`, and the
scatterer) such that for EVERY `ℓ ≥ 1`, `R, μ, ℏ, kBT > 0` with `k_th R ≤ 1/4`, and EVERY
measurable `a : ℝ → ℝ` (`0 ≤ a ≤ 1`) obeying the causal Poisson sum rule Eq. (16) at `(0, kBT)`
with exact `penetrability ℓ` and exact `exteriorLogDeriv ℓ`:
`∫ E in Ioi 0, thermalWeight (kBT⁻¹) E * a E ≤ C₂ * ℓ^{7/2} * (k_th R)^{2ℓ - 1} * (e / (4 ℓ))^ℓ`! -/
theorem finiteRange_actual_I_ell_factorial_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (R μ ℏ kBT : ℝ) (ℓ : ℕ), 0 < R → 0 < μ → 0 < ℏ → 0 < kBT →
        kThermal ℏ μ kBT * R ≤ 1 / 4 → 1 ≤ ℓ →
        let k_γ : ℂ := ((Real.sqrt (μ * kBT) / ℏ : ℝ) : ℂ) * (1 + Complex.I)
        ∀ a : ℝ → ℝ,
          AEStronglyMeasurable a (volume.restrict (Ioi (0 : ℝ))) →
          (∀ E > 0, 0 ≤ a E ∧ a E ≤ 1) →
          IntegrableOn (fun E => poissonKernel 0 kBT E *
            ((1 - Real.sqrt (1 - a E)) / (2 * penetrability ℓ (Real.sqrt (2 * μ * E) / ℏ * R))))
            (Ioi 0) volume →
          (∫ E in Ioi (0 : ℝ), poissonKernel 0 kBT E *
            ((1 - Real.sqrt (1 - a E)) / (2 * penetrability ℓ (Real.sqrt (2 * μ * E) / ℏ * R)))) ≤
              (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im⁻¹ →
          (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a E) ≤
            C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * (kThermal ℏ μ kBT * R) ^ (2 * ℓ - 1) *
              (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exteriorLogDeriv_im_uniform_low_kthR
  -- Universal constant: C₂ = 1600 * π / c₀ (generous, explicit, 100% independent of ℓ, x, scatterer!)
  set C₂ : ℝ := 1600 * Real.pi / c₀
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂_pos, fun R μ ℏ kBT ℓ hR hμ hℏ hkBT hx_le hℓ => ?_⟩
  intro k_γ a ha_meas ha_bd hint_po hpoisson
  set x : ℝ := kThermal ℏ μ kBT * R
  have hx_pos : 0 < x := by dsimp only [x]; unfold kThermal; positivity
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  -- Step 1: Elementary pointwise bound a(E) / 4 ≤ (1 - √(1 - a(E))) / 2 for a ∈ [0, 1]
  have ha_sqrt : ∀ E > 0, a E / 4 ≤ (1 - Real.sqrt (1 - a E)) / 2 := fun E hE => by
    have ⟨h0, h1⟩ := ha_bd E hE
    have hsq : (Real.sqrt (1 - a E)) ^ 2 = 1 - a E := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (1 - a E), sq_nonneg (1 - Real.sqrt (1 - a E))]
  -- Step 2: Uniform pointwise bound for all u = β E > 0:
  --   e^{-u} (u² + 1) u^{ℓ + 1/2} ≤ 80 * ℓ^{5/2} * (ℓ / e)^ℓ
  have hu_bound : ∀ u : ℝ, 0 < u →
      Real.exp (-u) * (u ^ 2 + 1) * u ^ ((ℓ : ℝ) + 1 / 2) ≤
        200 * (ℓ : ℝ) ^ ((5 : ℝ) / 2) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ := by
    intro u hu
    -- Split u² + 1 into u² and 1; apply u^m e^{-u} ≤ (m/e)^m (from x ≤ e^{x-1} at x = u/m)!
    have hmax_pow : ∀ m : ℝ, 0 < m → u ^ m * Real.exp (-u) ≤ (m / Real.exp 1) ^ m := fun m hm => by
      have hlog : Real.log (u / m) ≤ u / m - 1 := Real.log_le_sub_one_of_pos (div_pos hu hm)
      have hmul : Real.log u * m - u ≤ Real.log (m / Real.exp 1) * m := by
        rw [Real.log_div hu.ne' hm.ne'] at hlog
        rw [Real.log_div hm.ne' (Real.exp_pos 1).ne', Real.log_exp]
        have := mul_le_mul_of_nonneg_left hlog hm.le
        field_simp [hm.ne'] at this; linarith
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos (div_pos hm (Real.exp_pos 1)),
          ← Real.exp_add, ← sub_eq_add_neg]
      exact hexp
    have h1 := hmax_pow ((ℓ : ℝ) + 5 / 2) (by linarith)
    have h2 := hmax_pow ((ℓ : ℝ) + 1 / 2) (by linarith)
    have hshift : ∀ c : ℝ, 0 < c →
        (((ℓ : ℝ) + c) / Real.exp 1) ^ ((ℓ : ℝ) + c) ≤ ((ℓ : ℝ) + c) ^ c * ((ℓ : ℝ) / Real.exp 1) ^ ℓ := fun c hc => by
      have h1plus : (1 + c / (ℓ : ℝ)) ^ ℓ ≤ Real.exp c := by
        have hstep : 1 + c / (ℓ : ℝ) ≤ Real.exp (c / (ℓ : ℝ)) := by linarith [Real.add_one_le_exp (c / (ℓ : ℝ))]
        calc (1 + c / (ℓ : ℝ)) ^ ℓ ≤ Real.exp (c / (ℓ : ℝ)) ^ ℓ := pow_le_pow_left₀ (by positivity) hstep ℓ
          _ = Real.exp ((ℓ : ℝ) * (c / (ℓ : ℝ))) := (Real.exp_natCast_mul ℓ (c / (ℓ : ℝ))).symm
          _ = Real.exp c := by rw [mul_div_cancel₀ _ hℓ_pos.ne']
      rw [Real.rpow_add (by positivity), Real.rpow_natCast,
          Real.div_rpow (by positivity) (Real.exp_pos 1).le,
          show ((ℓ : ℝ) + c) / Real.exp 1 = ((ℓ : ℝ) / Real.exp 1) * (1 + c / (ℓ : ℝ)) by
            field_simp [hℓ_pos.ne', (Real.exp_pos 1).ne'],
          mul_pow]
      have hexp_c : Real.exp 1 ^ c = Real.exp c := by rw [Real.exp_one_rpow]
      rw [hexp_c]
      calc ((ℓ : ℝ) / Real.exp 1) ^ ℓ * (1 + c / (ℓ : ℝ)) ^ ℓ * (((ℓ : ℝ) + c) ^ c / Real.exp c)
          ≤ ((ℓ : ℝ) / Real.exp 1) ^ ℓ * Real.exp c * (((ℓ : ℝ) + c) ^ c / Real.exp c) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1plus (by positivity)) (by positivity)
        _ = ((ℓ : ℝ) + c) ^ c * ((ℓ : ℝ) / Real.exp 1) ^ ℓ := by
            field_simp [(Real.exp_pos c).ne']
    have hs1 := hshift (5 / 2) (by norm_num)
    have hs2 := hshift (1 / 2) (by norm_num)
    have hpow_c1 : ((ℓ : ℝ) + 5 / 2) ^ ((5 : ℝ) / 2) ≤ 100 * (ℓ : ℝ) ^ ((5 : ℝ) / 2) := by
      have hle : (ℓ : ℝ) + 5 / 2 ≤ 4 * (ℓ : ℝ) := by linarith
      calc ((ℓ : ℝ) + 5 / 2) ^ ((5 : ℝ) / 2) ≤ (4 * (ℓ : ℝ)) ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = (4 : ℝ) ^ ((5 : ℝ) / 2) * (ℓ : ℝ) ^ ((5 : ℝ) / 2) := Real.mul_rpow (by norm_num) hℓ_pos.le
        _ ≤ 100 * (ℓ : ℝ) ^ ((5 : ℝ) / 2) := by
            have h4 : (4 : ℝ) ^ ((5 : ℝ) / 2) = 32 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
            rw [h4]; nlinarith [Real.rpow_pos_of_pos hℓ_pos ((5 : ℝ) / 2)]
    have hpow_c2 : ((ℓ : ℝ) + 1 / 2) ^ ((1 : ℝ) / 2) ≤ 100 * (ℓ : ℝ) ^ ((5 : ℝ) / 2) := by
      have hle : (ℓ : ℝ) + 1 / 2 ≤ 4 * (ℓ : ℝ) := by linarith
      have hle2 : (ℓ : ℝ) ^ ((1 : ℝ) / 2) ≤ (ℓ : ℝ) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hℓ_ge1 (by norm_num)
      calc ((ℓ : ℝ) + 1 / 2) ^ ((1 : ℝ) / 2) ≤ (4 * (ℓ : ℝ)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = 2 * (ℓ : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [Real.mul_rpow (by norm_num) hℓ_pos.le, ← Real.sqrt_eq_rpow,
                show Real.sqrt 4 = 2 by norm_num]
        _ ≤ 100 * (ℓ : ℝ) ^ ((5 : ℝ) / 2) := by nlinarith [Real.rpow_pos_of_pos hℓ_pos ((5 : ℝ) / 2)]
    have hu_split : Real.exp (-u) * (u ^ 2 + 1) * u ^ ((ℓ : ℝ) + 1 / 2) =
        u ^ ((ℓ : ℝ) + 5 / 2) * Real.exp (-u) + u ^ ((ℓ : ℝ) + 1 / 2) * Real.exp (-u) := by
      have h2 : u ^ 2 * u ^ ((ℓ : ℝ) + 1 / 2) = u ^ ((ℓ : ℝ) + 5 / 2) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]; congr 1; ring
      linear_combination Real.exp (-u) * h2
    rw [hu_split]
    have ht1 : u ^ ((ℓ : ℝ) + 5 / 2) * Real.exp (-u) ≤ 100 * (ℓ : ℝ) ^ ((5 : ℝ) / 2) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ :=
      h1.trans (hs1.trans (mul_le_mul_of_nonneg_right hpow_c1 (by positivity)))
    have ht2 : u ^ ((ℓ : ℝ) + 1 / 2) * Real.exp (-u) ≤ 100 * (ℓ : ℝ) ^ ((5 : ℝ) / 2) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ :=
      h2.trans (hs2.trans (mul_le_mul_of_nonneg_right hpow_c2 (by positivity)))
    linarith
  -- Step 3: Pointwise domination of thermalWeight (kBT⁻¹) E * a E by Poisson integrand!
  set M_pt : ℝ := 800 * Real.pi * x ^ (2 * ℓ + 1) * (ℓ : ℝ) ^ ((5 : ℝ) / 2) *
    ((ℓ : ℝ) / Real.exp 1) ^ ℓ / (((2 * ℓ - 1)‼ : ℝ) ^ 2)
  have hM_nn : 0 ≤ M_pt := by
    have hdf : (0 : ℝ) < ((2 * ℓ - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos (2 * ℓ - 1)
    dsimp only [M_pt]; positivity
  have hpt : ∀ E ∈ Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a E ≤
      M_pt * (poissonKernel 0 kBT E *
        ((1 - Real.sqrt (1 - a E)) / (2 * penetrability ℓ (Real.sqrt (2 * μ * E) / ℏ * R)))) := by
    intro E (hE : 0 < E)
    set u : ℝ := kBT⁻¹ * E
    have hu_pos : 0 < u := by positivity
    set z : ℝ := Real.sqrt (2 * μ * E) / ℏ * R
    have hz_pos : 0 < z := by positivity
    have hP_pos' : 0 < penetrability ℓ z := ((nicholson_penetrability_bounds ℓ).1 z hz_pos).2.2.1
    have hP_le : penetrability ℓ z ≤ z ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2) :=
      ((nicholson_penetrability_bounds ℓ).1 z hz_pos).2.2.2.2
    have hz_eq : z ^ (2 * ℓ + 1) = x ^ (2 * ℓ + 1) * u ^ ((ℓ : ℝ) + 1 / 2) := by
      have hz_u : z = x * Real.sqrt u := by
        dsimp only [z, x, u]; unfold kThermal
        have h1 : Real.sqrt (2 * μ * kBT) * Real.sqrt (kBT⁻¹ * E) = Real.sqrt (2 * μ * E) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hkBT.ne']
        calc Real.sqrt (2 * μ * E) / ℏ * R
            = (Real.sqrt (2 * μ * kBT) * Real.sqrt (kBT⁻¹ * E)) / ℏ * R := by rw [h1]
          _ = Real.sqrt (2 * μ * kBT) / ℏ * R * Real.sqrt (kBT⁻¹ * E) := by ring
      rw [hz_u, mul_pow, ← Real.rpow_natCast (Real.sqrt u) (2 * ℓ + 1), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hu_pos.le]
      congr 2; push_cast; ring
    have hker_eq : kBT⁻¹ / poissonKernel 0 kBT E = Real.pi * (u ^ 2 + 1) := by
      unfold poissonKernel; dsimp only [u]
      rw [sub_zero]
      have hden : E ^ 2 + kBT ^ 2 ≠ 0 := by positivity
      field_simp [hkBT.ne', Real.pi_ne_zero, hden]
    have hker_pos : 0 < poissonKernel 0 kBT E := by unfold poissonKernel; positivity
    have h1 : thermalWeight (kBT⁻¹) E * a E ≤
        (4 * Real.pi * Real.exp (-u) * (u ^ 2 + 1) * penetrability ℓ z) *
        (poissonKernel 0 kBT E * ((1 - Real.sqrt (1 - a E)) / (2 * penetrability ℓ z))) := by
      have ha1 := ha_sqrt E hE
      have hfac : thermalWeight (kBT⁻¹) E = Real.pi * Real.exp (-u) * (u ^ 2 + 1) * poissonKernel 0 kBT E := by
        unfold thermalWeight; dsimp only [u]
        have hke := congrArg (fun w => w * poissonKernel 0 kBT E) hker_eq
        rw [div_mul_cancel₀ _ hker_pos.ne'] at hke
        have hneg_u : -(kBT⁻¹ * E) = -kBT⁻¹ * E := by ring
        rw [← hneg_u]
        calc kBT⁻¹ * Real.exp (-(kBT⁻¹ * E))
            = (Real.pi * ((kBT⁻¹ * E) ^ 2 + 1) * poissonKernel 0 kBT E) * Real.exp (-(kBT⁻¹ * E)) := by
                conv_lhs => arg 1; rw [hke]
          _ = Real.pi * Real.exp (-(kBT⁻¹ * E)) * ((kBT⁻¹ * E) ^ 2 + 1) * poissonKernel 0 kBT E := by ring
      rw [hfac]
      calc Real.pi * Real.exp (-u) * (u ^ 2 + 1) * poissonKernel 0 kBT E * a E
          = (4 * Real.pi * Real.exp (-u) * (u ^ 2 + 1) * penetrability ℓ z) *
            (poissonKernel 0 kBT E * ((a E / 4) / penetrability ℓ z)) := by
              field_simp [hP_pos'.ne']
        _ ≤ (4 * Real.pi * Real.exp (-u) * (u ^ 2 + 1) * penetrability ℓ z) *
            (poissonKernel 0 kBT E * (((1 - Real.sqrt (1 - a E)) / 2) / penetrability ℓ z)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right ha1 hP_pos'.le) hker_pos.le) (by positivity)
        _ = (4 * Real.pi * Real.exp (-u) * (u ^ 2 + 1) * penetrability ℓ z) *
            (poissonKernel 0 kBT E * ((1 - Real.sqrt (1 - a E)) / (2 * penetrability ℓ z))) := by
              rw [div_div]
    have h2 : 4 * Real.pi * Real.exp (-u) * (u ^ 2 + 1) * penetrability ℓ z ≤ M_pt := by
      have hdf : (0 : ℝ) < ((2 * ℓ - 1)‼ : ℝ) ^ 2 := by
        have := Nat.doubleFactorial_pos (2 * ℓ - 1); positivity
      calc 4 * Real.pi * Real.exp (-u) * (u ^ 2 + 1) * penetrability ℓ z
          ≤ 4 * Real.pi * Real.exp (-u) * (u ^ 2 + 1) * (z ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hP_le (by positivity)
        _ = (4 * Real.pi * x ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) *
            (Real.exp (-u) * (u ^ 2 + 1) * u ^ ((ℓ : ℝ) + 1 / 2)) := by rw [hz_eq]; ring
        _ ≤ (4 * Real.pi * x ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) *
            (200 * (ℓ : ℝ) ^ ((5 : ℝ) / 2) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ) :=
            mul_le_mul_of_nonneg_left (hu_bound u hu_pos) (by positivity)
        _ = M_pt := by dsimp only [M_pt]; ring
    have hrhs_nn : 0 ≤ poissonKernel 0 kBT E * ((1 - Real.sqrt (1 - a E)) / (2 * penetrability ℓ z)) := by
      have h0 : 0 ≤ a E := (ha_bd E hE).1
      have hsq : Real.sqrt (1 - a E) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
      exact mul_nonneg hker_pos.le (div_nonneg (by linarith) (mul_nonneg (by norm_num) hP_pos'.le))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hrhs_nn)
  -- Step 4: Integrate and combine with Im L_ℓ ≥ c₀ x² / (2ℓ - 1) and ((2ℓ - 1)!!)² ≥ (2ℓ / e)^{2ℓ}!
  have hint_th : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * a E) (Ioi 0) volume := by
    have hneg : -(kBT⁻¹) < 0 := by linarith [inv_pos.mpr hkBT]
    have hdom : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * 1) (Ioi 0) volume := by
      unfold thermalWeight
      have h1 := (integrableOn_exp_mul_Ioi hneg 0).const_mul (kBT⁻¹)
      refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun E _ => ?_)
      dsimp only; ring
    have hw_cont : Continuous (thermalWeight (kBT⁻¹)) := by unfold thermalWeight; fun_prop
    refine hdom.mono' (hw_cont.aestronglyMeasurable.mul ha_meas) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E (hE : 0 < E) => ?_
    have hw_nn : 0 ≤ thermalWeight (kBT⁻¹) E := by unfold thermalWeight; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hw_nn (ha_bd E hE).1)]
    exact mul_le_mul_of_nonneg_left (ha_bd E hE).2 hw_nn
  have hint_le : (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a E) ≤
      M_pt * (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im⁻¹ := by
    have h1 := setIntegral_mono_on hint_th (hint_po.const_mul M_pt) measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hpoisson hM_nn)
  have hImL := hc₀ R μ ℏ kBT ℓ hR hμ hℏ hkBT hx_le hℓ
  have h2l_pos : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by linarith
  have hImL_inv : (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im⁻¹ ≤ (2 * (ℓ : ℝ) - 1) / (c₀ * x ^ 2) := by
    have hpos : 0 < c₀ * x ^ 2 / (2 * (ℓ : ℝ) - 1) := by positivity
    have h1 := inv_anti₀ hpos (show c₀ * x ^ 2 / (2 * (ℓ : ℝ) - 1) ≤ (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im from hImL)
    rwa [inv_div] at h1
  have hdf_sq : (2 * (ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ) ≤ (((2 * ℓ - 1)‼ : ℝ) ^ 2) := by
    conv_lhs => rw [mul_comm 2 ℓ, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (doubleFactorial_ge_pow_div_exp ℓ hℓ) 2
  have hM_final : M_pt * ((2 * (ℓ : ℝ) - 1) / (c₀ * x ^ 2)) ≤
      C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * x ^ (2 * ℓ - 1) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by
    dsimp only [M_pt, C₂]
    have hpow_x : x ^ (2 * ℓ + 1) / x ^ 2 = x ^ (2 * ℓ - 1) := by
      have h1 : 2 * ℓ + 1 = (2 * ℓ - 1) + 2 := by omega
      rw [h1, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero 2 hx_pos.ne')]
    have hpow_df : ((ℓ : ℝ) / Real.exp 1) ^ ℓ / (2 * (ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ) =
        (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by
      have hden : (2 * (ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ) = ((2 * (ℓ : ℝ) / Real.exp 1) ^ 2) ^ ℓ := by
        rw [← pow_mul]
      rw [hden, ← div_pow]
      congr 1
      field_simp [hℓ_pos.ne', (Real.exp_pos 1).ne']; ring
    have hdiv_df : ((ℓ : ℝ) / Real.exp 1) ^ ℓ / (((2 * ℓ - 1)‼ : ℝ) ^ 2) ≤
        (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by
      rw [← hpow_df]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdf_sq
    have h2l_le : 2 * (ℓ : ℝ) - 1 ≤ 2 * (ℓ : ℝ) := by linarith
    have hℓ_pow : (ℓ : ℝ) ^ ((5 : ℝ) / 2) * (ℓ : ℝ) = (ℓ : ℝ) ^ ((7 : ℝ) / 2) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (ℓ : ℝ)]
      rw [← Real.rpow_add hℓ_pos]; congr 1; norm_num
    calc 800 * Real.pi * x ^ (2 * ℓ + 1) * (ℓ : ℝ) ^ ((5 : ℝ) / 2) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ /
          (((2 * ℓ - 1)‼ : ℝ) ^ 2) * ((2 * (ℓ : ℝ) - 1) / (c₀ * x ^ 2))
        = (800 * Real.pi / c₀) * (x ^ (2 * ℓ + 1) / x ^ 2) * (ℓ : ℝ) ^ ((5 : ℝ) / 2) *
          (2 * (ℓ : ℝ) - 1) * (((ℓ : ℝ) / Real.exp 1) ^ ℓ / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) := by ring
      _ ≤ (800 * Real.pi / c₀) * x ^ (2 * ℓ - 1) * (ℓ : ℝ) ^ ((5 : ℝ) / 2) *
          (2 * (ℓ : ℝ)) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by
            rw [hpow_x]
            refine mul_le_mul ?_ hdiv_df (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left h2l_le (by positivity)
      _ = (1600 * Real.pi / c₀) * ((ℓ : ℝ) ^ ((5 : ℝ) / 2) * (ℓ : ℝ)) *
          x ^ (2 * ℓ - 1) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by ring
      _ = (1600 * Real.pi / c₀) * (ℓ : ℝ) ^ ((7 : ℝ) / 2) *
          x ^ (2 * ℓ - 1) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by rw [hℓ_pow]
  exact hint_le.trans ((mul_le_mul_of_nonneg_left hImL_inv hM_nn).trans hM_final)

/-- **Actual all-`ℓ` `k_th R → 0⁺` prefactor-unity limit (Theorem 2.2(2)):**
Directly from `finiteRange_actual_I_ell_factorial_bound` + `low_kthR_explicit_O_x_tail`,
there exists a universal constant `M ≥ 0` such that for all `0 < k_th R ≤ 1/4` and ANY passive
scatterer whose partial-wave absorptions `a_ℓ` (`ℓ ≥ 0`, `0 ≤ a_ℓ ≤ 1`) obey Eq. (16) at
`(0, kBT)` for all `ℓ ≥ 1`:
`∑' ℓ : ℕ, (2 ℓ + 1) * I_ℓ(β) ≤ 1 + M * (k_th R)` (hence `≤ 1 + O(k_th R) → 1` as `k_th R → 0⁺`)!
And the explicit `s`-wave ideal absorber (`f₀(E) = i k(E) R`, `S₀ ≡ 0`, `a₀ ≡ 1`) attains `I₀(β) = 1`! -/
theorem finiteRange_low_kthR_all_l_ceiling :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (R μ ℏ kBT : ℝ), 0 < R → 0 < μ → 0 < ℏ → 0 < kBT →
        kThermal ℏ μ kBT * R ≤ 1 / 4 →
        let k_γ : ℂ := ((Real.sqrt (μ * kBT) / ℏ : ℝ) : ℂ) * (1 + Complex.I)
        ∀ a : ℕ → ℝ → ℝ,
          (∀ ℓ, AEStronglyMeasurable (a ℓ) (volume.restrict (Ioi (0 : ℝ)))) →
          (∀ ℓ E, 0 < E → 0 ≤ a ℓ E ∧ a ℓ E ≤ 1) →
          (∀ ℓ, 1 ≤ ℓ → IntegrableOn (fun E => poissonKernel 0 kBT E *
            ((1 - Real.sqrt (1 - a ℓ E)) / (2 * penetrability ℓ (Real.sqrt (2 * μ * E) / ℏ * R))))
            (Ioi 0) volume) →
          (∀ ℓ, 1 ≤ ℓ → (∫ E in Ioi (0 : ℝ), poissonKernel 0 kBT E *
            ((1 - Real.sqrt (1 - a ℓ E)) / (2 * penetrability ℓ (Real.sqrt (2 * μ * E) / ℏ * R)))) ≤
              (exteriorLogDeriv ℓ (k_γ * (R : ℂ))).im⁻¹) →
          Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a ℓ E)) ∧
          (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a ℓ E)) ≤
            1 + M * (kThermal ℏ μ kBT * R) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := finiteRange_actual_I_ell_factorial_bound
  obtain ⟨M, hM_nn, hM⟩ := low_kthR_explicit_O_x_tail C₂ hC₂_pos.le
  refine ⟨M, hM_nn, fun R μ ℏ kBT hR hμ hℏ hkBT hx_le => ?_⟩
  intro k_γ a ha_meas ha_bd hint_po hpoisson
  set x : ℝ := kThermal ℏ μ kBT * R
  have hx_pos : 0 < x := by dsimp only [x]; unfold kThermal; positivity
  set I_fn : ℕ → ℝ := fun ℓ => ∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a ℓ E
  set maj : ℕ → ℝ := fun ℓ =>
    if ℓ = 0 then (0 : ℝ)
    else (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * x ^ (2 * ℓ - 1) *
      (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ
  have ⟨hmaj_sum, hmaj_le⟩ := hM x hx_pos hx_le
  -- Term-by-term: I_fn 0 ≤ 1, and for ℓ ≥ 1: (2ℓ+1) I_fn ℓ ≤ maj ℓ
  have hI0_le : I_fn 0 ≤ 1 := by
    have hneg : -(kBT⁻¹) < 0 := by linarith [inv_pos.mpr hkBT]
    have hdom : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E) (Ioi 0) volume := by
      unfold thermalWeight
      have h1 := (integrableOn_exp_mul_Ioi hneg 0).const_mul (kBT⁻¹)
      refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun E _ => ?_)
      dsimp only
    have hw_cont : Continuous (thermalWeight (kBT⁻¹)) := by unfold thermalWeight; fun_prop
    have hint0 : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * a 0 E) (Ioi 0) volume := by
      refine hdom.mono' (hw_cont.aestronglyMeasurable.mul (ha_meas 0)) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun E (hE : 0 < E) => ?_
      have hw_nn : 0 ≤ thermalWeight (kBT⁻¹) E := by unfold thermalWeight; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hw_nn (ha_bd 0 E hE).1)]
      simpa using mul_le_mul_of_nonneg_left (ha_bd 0 E hE).2 hw_nn
    have hle : I_fn 0 ≤ ∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E :=
      setIntegral_mono_on hint0 hdom measurableSet_Ioi fun E (hE : 0 < E) => by
        have hw_nn : 0 ≤ thermalWeight (kBT⁻¹) E := by unfold thermalWeight; positivity
        simpa using mul_le_mul_of_nonneg_left (ha_bd 0 E hE).2 hw_nn
    have hnorm : ∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E = 1 := by
      unfold thermalWeight
      rw [integral_const_mul, integral_exp_mul_Ioi hneg 0]
      simp [hkBT.ne']
    linarith
  have hI_nn : ∀ ℓ, 0 ≤ I_fn ℓ := fun ℓ =>
    setIntegral_nonneg measurableSet_Ioi fun E hE =>
      mul_nonneg (by unfold thermalWeight; positivity) (ha_bd ℓ E hE).1
  have hterm_le : ∀ ℓ : ℕ, (if ℓ = 0 then (0 : ℝ) else (2 * (ℓ : ℝ) + 1) * I_fn ℓ) ≤ maj ℓ := fun ℓ => by
    by_cases h0 : ℓ = 0
    · simp [h0, maj]
    · simp only [h0, ↓reduceIte, maj]
      have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero h0
      have hbd := hC₂ R μ ℏ kBT ℓ hR hμ hℏ hkBT hx_le hℓ1 (a ℓ) (ha_meas ℓ) (ha_bd ℓ)
        (hint_po ℓ hℓ1) (hpoisson ℓ hℓ1)
      have h1 := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ) + 1)
      linarith
  have htail_sum : Summable (fun ℓ : ℕ => if ℓ = 0 then (0 : ℝ) else (2 * (ℓ : ℝ) + 1) * I_fn ℓ) :=
    Summable.of_nonneg_of_le (fun ℓ => by split_ifs; exact le_rfl; exact mul_nonneg (by positivity) (hI_nn ℓ))
      hterm_le hmaj_sum
  have hfull_sum : Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * I_fn ℓ) := by
    rw [← summable_nat_add_iff 1] at htail_sum ⊢
    exact htail_sum.congr fun n => by simp
  refine ⟨hfull_sum, ?_⟩
  rw [hfull_sum.tsum_eq_zero_add]
  have hshift_eq : ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) * I_fn (n + 1) =
      ∑' ℓ : ℕ, (if ℓ = 0 then (0 : ℝ) else (2 * (ℓ : ℝ) + 1) * I_fn ℓ) := by
    rw [htail_sum.tsum_eq_zero_add]; simp
  rw [hshift_eq]
  have htail_le : (∑' ℓ : ℕ, if ℓ = 0 then (0 : ℝ) else (2 * (ℓ : ℝ) + 1) * I_fn ℓ) ≤ M * x :=
    (htail_sum.tsum_le_tsum hterm_le hmaj_sum).trans hmaj_le
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
  linarith

end QuantumScattering

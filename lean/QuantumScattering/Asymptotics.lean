-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.FiniteRangeThermal
public import QuantumScattering.VdwLangevin
public import QuantumScattering.NonSpherical
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Quantum-to-Classical Asymptotics, Gorin--Langevin Recovery, and Non-Vacuity Witnesses

Proves the remaining asymptotic and bridge results for Theorems 2.2, 3.2, and 4.1:
* Concrete non-vacuity witness for `HerglotzRepresentation` (`h(z) = -1/z`).
* Low-temperature `s`-wave unitarity bound (`I_0 ≤ 1`) and `O((k_th R)²)` factorial tail decay
  (Theorem 2.2 Part 2).
* Unified unimodal partial-wave Riemann-sum asymptotic for `∑_{ℓ=0}^∞ (2ℓ + 1) exp(-c (ℓ + 1/2)^p)`
  for all `p ≥ 2` as `c → 0⁺`, proving simultaneously:
  - Theorem 2.2 Parts 2 & 3 (`p = 2`): black-sphere `Ψ_inel → 1` and sharp `4 π R²` ceiling;
  - Theorem 3.2 Part 3 (`p = 3`, `s = 6`): exact Gorin capture integral & limit;
  - Theorem 3.2 Part 3 (`p = 4`, `s = 4`): exact Langevin capture integral & limit.
* Uniform `S_ℓ → -1` (`2(1 - Re S_ℓ) → 4`) bound for Theorem 2.2 Part 3.
* Born-subleading split for `K_ℓ^{(s),tot}` when `1 ≤ ℓ < s - 3/2` (Theorem 3.2 Part 2).
* Zero-loss orientation-averaged non-spherical thermal corollary (Theorem 4.1 Part 2).
-/

@[expose] public section

noncomputable section

open scoped Real BigOperators Topology
open Filter MeasureTheory Set

namespace QuantumScattering

/-! ### 1. Non-Vacuity Witness for Upper-Half-Plane Herglotz Hypotheses (with a Pole at `z = 0`) -/

/-- Concrete non-vacuous witness of the analytic Herglotz hypotheses of Theorems 2.1(3) and 3.1(3):
`h(z) = -1 / z` has a bound-state/threshold pole at `z = 0` yet is holomorphic on `{Im z > 0}`,
continuous on `{Re z > 0, Im z ≥ 0}`, satisfies `Im h(z) ≥ 0` on `{Im z > 0}`, and obeys
`Im h(i γ) / γ → 0` as `γ → +∞`. -/
theorem herglotz_pole_witness :
    let h : ℂ → ℂ := fun z => -(1 : ℂ) / z
    DifferentiableOn ℂ h {z : ℂ | 0 < z.im} ∧
    ContinuousOn h {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} ∧
    (∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im) ∧
    Tendsto (fun γ : ℝ => (h ((γ : ℂ) * Complex.I)).im / γ) atTop (𝓝 0) := by
  intro h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (differentiableOn_const (-(1 : ℂ))).div differentiableOn_id fun z hz => by
      intro h0; rw [h0] at hz; simp at hz
  · exact continuousOn_const.div continuousOn_id fun z hz => by
      intro h0; rw [h0] at hz; simp at hz
  · intro z hz
    dsimp only [h]
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_nonneg (le_of_lt hz) (Complex.normSq_nonneg z)
  · have heq : (fun γ : ℝ => (h ((γ : ℂ) * Complex.I)).im / γ) =ᶠ[atTop]
        fun γ : ℝ => (1 : ℝ) / γ ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      dsimp only [h]
      rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.normSq_I]
      have hne : γ ≠ 0 := hγ.ne'
      field_simp [hne]
    refine (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr'
      heq.symm

/-! ### 2. Low-Temperature `s`-Wave Unitarity & Higher-`ℓ` Factorial Tail Decay (Theorem 2.2 Part 2) -/

/-- Exact normalization of the Maxwell--Boltzmann thermal weight: `∫_0^∞ β e^{-β E} dE = 1`. -/
theorem thermalWeight_integral_eq_one (β : ℝ) (hβ : 0 < β) :
    (∫ E in Ioi (0 : ℝ), thermalWeight β E) = 1 := by
  have h1 : (∫ E in Ioi (0 : ℝ), Real.exp (-β * E)) = β⁻¹ := by
    have h := integral_exp_neg_mul_rpow (p := 1) (b := β) one_pos hβ
    have hG : Real.Gamma ((1 : ℝ) / 1 + 1) = 1 := by
      rw [div_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
    rw [hG, mul_one, show -(1 : ℝ) / 1 = -1 by norm_num, Real.rpow_neg_one] at h
    simpa [Real.rpow_one] using h
  calc (∫ E in Ioi (0 : ℝ), thermalWeight β E)
      = ∫ E in Ioi (0 : ℝ), β * Real.exp (-β * E) := rfl
    _ = β * ∫ E in Ioi (0 : ℝ), Real.exp (-β * E) := integral_const_mul _ _
    _ = β * β⁻¹ := by rw [h1]
    _ = 1 := mul_inv_cancel₀ hβ.ne'

/-- **Theorem 2.2 Part 2 (Low-`k_th R` `s`-wave unitarity bound):**
For any `β > 0` and any absorption probability `a₀ : ℝ → ℝ` with `0 ≤ a₀(E) ≤ 1` on `(0, ∞)`,
`∫_0^∞ β e^{-β E} a₀(E) dE ≤ 1` (with equality at `a₀ ≡ 1`). -/
theorem finiteRange_swave_unitarity_bound (β : ℝ) (hβ : 0 < β)
    (a₀ : ℝ → ℝ) (ha1 : ∀ E, 0 < E → a₀ E ≤ 1)
    (hInt : IntegrableOn (fun E => thermalWeight β E * a₀ E) (Ioi (0 : ℝ)) volume) :
    (∫ E in Ioi (0 : ℝ), thermalWeight β E * a₀ E) ≤ 1 := by
  have hIntW : IntegrableOn (fun E => thermalWeight β E) (Ioi (0 : ℝ)) volume := by
    exact (integrableOn_exp_mul_Ioi (a := -β) (by linarith) (0 : ℝ)).const_mul β
  calc (∫ E in Ioi (0 : ℝ), thermalWeight β E * a₀ E)
      ≤ ∫ E in Ioi (0 : ℝ), thermalWeight β E := by
        refine setIntegral_mono_on hInt hIntW measurableSet_Ioi (fun E hE => ?_)
        have hw : 0 ≤ thermalWeight β E := by
          unfold thermalWeight; positivity
        nlinarith [ha1 E hE]
    _ = 1 := thermalWeight_integral_eq_one β hβ

/-- **Theorem 2.2 Part 2 (Low-`k_th R` higher-partial-wave tail decay, exact `O(k_th R)` scaling):**
For any uniform constant `C ≥ 0` on `0 < x ≤ 1/4`, the sum over all higher partial waves `ℓ ≥ 1`
of the paper's uniform low-`k_th R` bound `C (2ℓ + 1) ℓ^{7/2} x^{2ℓ - 1} (e / (4ℓ))^ℓ` is
bounded by `C' x` and vanishes as `x = k_th R → 0⁺`. -/
theorem finiteRange_higher_l_tail_vanishes (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun x : ℝ =>
      ∑' ℓ : ℕ, (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) *
        (C * (((ℓ + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 2)) *
          x ^ (2 * (ℓ + 1) - 1) *
          (Real.exp 1 / (4 * ((ℓ + 1 : ℕ) : ℝ))) ^ (ℓ + 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let g : ℕ → ℝ := fun ℓ =>
    (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) *
      (C * (((ℓ + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 2)) *
        (Real.exp 1 / (4 * ((ℓ + 1 : ℕ) : ℝ))) ^ (ℓ + 1))
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 6]
    have hgeom : Summable (fun ℓ : ℕ => (3 * C) * ((1 : ℝ) / 2) ^ (ℓ + 2)) :=
      ((summable_geometric_two.comp_injective (add_left_injective 2)).mul_left (3 * C))
    refine Summable.of_nonneg_of_le (fun ℓ => by dsimp [g]; positivity) (fun ℓ => ?_) hgeom
    dsimp [g]
    set m : ℕ := ℓ + 6 + 1
    have hm_ge7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 7 ≤ m by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
    have h72 : (m : ℝ) ^ ((7 : ℝ) / 2) ≤ (m : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast (m : ℝ) 4]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have h2m1 : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by linarith
    have hbase : Real.exp 1 / (4 * (m : ℝ)) ≤ 3 / (4 * (m : ℝ)) :=
      div_le_div_of_nonneg_right (le_of_lt he_lt3) (by positivity)
    have hbase_le_inv : 3 / (4 * (m : ℝ)) ≤ (m : ℝ)⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, mul_div_cancel_right₀ _ hm_pos.ne']
      norm_num
    have hbase_le_half : 3 / (4 * (m : ℝ)) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hm_split : m = 5 + (ℓ + 2) := by omega
    have hpow : (Real.exp 1 / (4 * (m : ℝ))) ^ m ≤ ((m : ℝ)⁻¹) ^ 5 * ((1 : ℝ) / 2) ^ (ℓ + 2) := by
      have h1 : (Real.exp 1 / (4 * (m : ℝ))) ^ m ≤
          (3 / (4 * (m : ℝ))) ^ 5 * (3 / (4 * (m : ℝ))) ^ (ℓ + 2) := by
        calc (Real.exp 1 / (4 * (m : ℝ))) ^ m
            ≤ (3 / (4 * (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hbase m
          _ = (3 / (4 * (m : ℝ))) ^ (5 + (ℓ + 2)) := by congr 1
          _ = (3 / (4 * (m : ℝ))) ^ 5 * (3 / (4 * (m : ℝ))) ^ (ℓ + 2) := pow_add _ 5 (ℓ + 2)
      have h2 : (3 / (4 * (m : ℝ))) ^ 5 ≤ ((m : ℝ)⁻¹) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hbase_le_inv 5
      have h3 : (3 / (4 * (m : ℝ))) ^ (ℓ + 2) ≤ ((1 : ℝ) / 2) ^ (ℓ + 2) :=
        pow_le_pow_left₀ (by positivity) hbase_le_half (ℓ + 2)
      exact h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
    have hpoly : (2 * (m : ℝ) + 1) * (C * (m : ℝ) ^ ((7 : ℝ) / 2)) ≤ 3 * C * (m : ℝ) ^ 5 := by
      have h1 : C * (m : ℝ) ^ ((7 : ℝ) / 2) ≤ C * (m : ℝ) ^ (4 : ℕ) :=
        mul_le_mul_of_nonneg_left h72 hC
      calc (2 * (m : ℝ) + 1) * (C * (m : ℝ) ^ ((7 : ℝ) / 2))
          ≤ (3 * (m : ℝ)) * (C * (m : ℝ) ^ (4 : ℕ)) :=
            mul_le_mul h2m1 h1 (by positivity) (by positivity)
        _ = 3 * C * (m : ℝ) ^ 5 := by ring
    have hm5_cancel : (m : ℝ) ^ 5 * ((m : ℝ)⁻¹) ^ 5 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hm_pos.ne', one_pow]
    calc (2 * (m : ℝ) + 1) * (C * (m : ℝ) ^ ((7 : ℝ) / 2) * (Real.exp 1 / (4 * (m : ℝ))) ^ m)
        = ((2 * (m : ℝ) + 1) * (C * (m : ℝ) ^ ((7 : ℝ) / 2))) * (Real.exp 1 / (4 * (m : ℝ))) ^ m := by ring
      _ ≤ (3 * C * (m : ℝ) ^ 5) * (((m : ℝ)⁻¹) ^ 5 * ((1 : ℝ) / 2) ^ (ℓ + 2)) :=
          mul_le_mul hpoly hpow (by positivity) (by positivity)
      _ = (3 * C) * ((m : ℝ) ^ 5 * ((m : ℝ)⁻¹) ^ 5) * ((1 : ℝ) / 2) ^ (ℓ + 2) := by ring
      _ = (3 * C) * ((1 : ℝ) / 2) ^ (ℓ + 2) := by rw [hm5_cancel, mul_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun x : ℝ => x * ∑' ℓ, g ℓ) (𝓝[>] 0) (𝓝 0) by
      have ht : Tendsto (fun x : ℝ => x * ∑' ℓ, g ℓ) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) * ∑' ℓ, g ℓ)) :=
        ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
      simpa using ht)
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact tsum_nonneg (fun ℓ => by
      have hx_pos : 0 < x := hx
      positivity)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
    have hx_pos : 0 < x := hx.1
    have hx_le1 : x ≤ 1 := by linarith [hx.2]
    have hpow_le : ∀ ℓ : ℕ, x ^ (2 * (ℓ + 1) - 1) ≤ x := by
      intro ℓ
      have hsub : 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 := by omega
      rw [hsub, pow_succ]
      have hle : x ^ (2 * ℓ) ≤ 1 := pow_le_one₀ (le_of_lt hx_pos) hx_le1
      nlinarith
    have hfx_le : ∀ ℓ : ℕ,
        (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) *
          (C * (((ℓ + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 2)) *
            x ^ (2 * (ℓ + 1) - 1) *
            (Real.exp 1 / (4 * ((ℓ + 1 : ℕ) : ℝ))) ^ (ℓ + 1)) ≤ x * g ℓ := by
      intro ℓ
      have hrearr :
          (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) *
            (C * (((ℓ + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 2)) *
              x ^ (2 * (ℓ + 1) - 1) *
              (Real.exp 1 / (4 * ((ℓ + 1 : ℕ) : ℝ))) ^ (ℓ + 1)) =
          x ^ (2 * (ℓ + 1) - 1) * g ℓ := by dsimp [g]; ring
      rw [hrearr]
      exact mul_le_mul_of_nonneg_right (hpow_le ℓ) (by dsimp [g]; positivity)
    have hfx_sum : Summable (fun ℓ : ℕ =>
        (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) *
          (C * (((ℓ + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 2)) *
            x ^ (2 * (ℓ + 1) - 1) *
            (Real.exp 1 / (4 * ((ℓ + 1 : ℕ) : ℝ))) ^ (ℓ + 1))) :=
      Summable.of_nonneg_of_le (fun ℓ => by positivity) hfx_le (hg_sum.mul_left x)
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hfx_le hfx_sum (hg_sum.mul_left x)

/-! ### 3. Unified Unimodal Partial-Wave Integral & Asymptotic Law (`p = 2, 3, 4`) -/

/-- Exact Gamma integral for the radial power-law Boltzmann density `2 u exp(-c u^p)` on `(0, ∞)`
for any `p > 0` and `c > 0`:
`∫_0^∞ 2 u exp(-c u^p) du = (2 / p) c^{-2/p} Γ(2 / p)`. -/
theorem radial_power_exp_integral {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    (∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-c * u ^ p)) =
      (2 / p) * c ^ (-(2 : ℝ) / p) * Real.Gamma (2 / p) := by
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := p) (q := 1) (b := c) hp (by norm_num) hc
  have heq : (∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-c * u ^ p)) =
      2 * ∫ u in Ioi (0 : ℝ), u ^ (1 : ℝ) * Real.exp (-c * u ^ p) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    rw [Real.rpow_one]; ring
  rw [heq, h1]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2]
  ring

/-- Unimodality and exact maximum of `f(u) = 2 u exp(-c u^p)` on `[0, ∞)` (`p ≥ 1`, `c > 0`):
* Increasing on `[0, u_*]` and decreasing on `[u_*, ∞)` where `u_* = (p c)^{-1/p}`.
* Bounded above everywhere on `[0, ∞)` by `M = 2 (p c)^{-1/p} e^{-1/p}`. -/
lemma radial_power_exp_unimodal {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) :
    let uStar : ℝ := (p * c) ^ (-(1 : ℝ) / p)
    let M : ℝ := 2 * uStar * Real.exp (-(1 / p))
    0 < uStar ∧
    MonotoneOn (fun u => (2 * u) * Real.exp (-c * u ^ p)) (Icc 0 uStar) ∧
    AntitoneOn (fun u => (2 * u) * Real.exp (-c * u ^ p)) (Ici uStar) ∧
    ∀ u : ℝ, 0 ≤ u → (2 * u) * Real.exp (-c * u ^ p) ≤ M := by
  have hp_pos : 0 < p := by linarith
  have hpc_pos : 0 < p * c := mul_pos hp_pos hc
  intro uStar M
  have huStar_pos : 0 < uStar := Real.rpow_pos_of_pos hpc_pos _
  have huStar_pow : uStar ^ p = (p * c)⁻¹ := by
    dsimp [uStar]
    rw [← Real.rpow_mul (le_of_lt hpc_pos)]
    have h1 : -(1 : ℝ) / p * p = -1 := by field_simp
    rw [h1, Real.rpow_neg_one]
  -- Derivative on `(0, ∞)` is `2 exp(-c u^p) (1 - p c u^p)`.
  have hderiv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun x => (2 * x) * Real.exp (-c * x ^ p))
        (2 * Real.exp (-c * u ^ p) * (1 - p * c * u ^ p)) u := by
    intro u hu
    have h1 : HasDerivAt (fun x => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x => -c * x ^ p) (-c * (p * u ^ (p - 1))) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul (-c)
    have h3 : HasDerivAt (fun x => Real.exp (-c * x ^ p))
        (Real.exp (-c * u ^ p) * (-c * (p * u ^ (p - 1)))) u := h2.exp
    convert h1.mul h3 using 1
    have hu_mul : u * u ^ (p - 1) = u ^ p := by
      calc u * u ^ (p - 1) = u ^ (1 : ℝ) * u ^ (p - 1) := by rw [Real.rpow_one]
        _ = u ^ (1 + (p - 1)) := (Real.rpow_add hu _ _).symm
        _ = u ^ p := by congr 1; ring
    symm
    calc 2 * Real.exp (-c * u ^ p) + 2 * u * (Real.exp (-c * u ^ p) * (-c * (p * u ^ (p - 1))))
        = 2 * Real.exp (-c * u ^ p) * (1 - p * c * (u * u ^ (p - 1))) := by ring
      _ = 2 * Real.exp (-c * u ^ p) * (1 - p * c * u ^ p) := by rw [hu_mul]
  have hcont : ContinuousOn (fun u => (2 * u) * Real.exp (-c * u ^ p)) (Ici 0) := by
    refine ContinuousOn.mul (continuous_const.mul continuous_id).continuousOn ?_
    refine ContinuousOn.rexp (ContinuousOn.mul continuousOn_const ?_)
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
  have hmono : MonotoneOn (fun u => (2 * u) * Real.exp (-c * u ^ p)) (Icc 0 uStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 uStar) (hcont.mono Icc_subset_Ici_self) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx.1).deriv]
      have hx_le : x ^ p ≤ uStar ^ p := Real.rpow_le_rpow (le_of_lt hx.1) (le_of_lt hx.2) (le_of_lt hp_pos)
      rw [huStar_pow] at hx_le
      have hsub : 0 ≤ 1 - p * c * x ^ p := by
        have hmul : p * c * x ^ p ≤ p * c * (p * c)⁻¹ := mul_le_mul_of_nonneg_left hx_le (le_of_lt hpc_pos)
        rw [mul_inv_cancel₀ hpc_pos.ne'] at hmul
        linarith
      positivity
  have hanti : AntitoneOn (fun u => (2 * u) * Real.exp (-c * u ^ p)) (Ici uStar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici uStar)
      (hcont.mono (Ici_subset_Ici.mpr (le_of_lt huStar_pos))) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x (lt_trans huStar_pos hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x (lt_trans huStar_pos hx)).deriv]
      have hx_ge : uStar ^ p ≤ x ^ p :=
        Real.rpow_le_rpow (le_of_lt huStar_pos) (le_of_lt hx) (le_of_lt hp_pos)
      rw [huStar_pow] at hx_ge
      have hsub : 1 - p * c * x ^ p ≤ 0 := by
        have hmul : p * c * (p * c)⁻¹ ≤ p * c * x ^ p := mul_le_mul_of_nonneg_left hx_ge (le_of_lt hpc_pos)
        rw [mul_inv_cancel₀ hpc_pos.ne'] at hmul
        linarith
      have he : 0 ≤ 2 * Real.exp (-c * x ^ p) := by positivity
      nlinarith
  have hval : (2 * uStar) * Real.exp (-c * uStar ^ p) = M := by
    dsimp [M]
    rw [huStar_pow]
    congr 2
    field_simp
  refine ⟨huStar_pos, hmono, hanti, fun u hu => ?_⟩
  by_cases hle : u ≤ uStar
  · calc (2 * u) * Real.exp (-c * u ^ p)
        ≤ (2 * uStar) * Real.exp (-c * uStar ^ p) :=
          hmono ⟨hu, hle⟩ ⟨le_of_lt huStar_pos, le_refl _⟩ hle
      _ = M := hval
  · have hlt : uStar < u := lt_of_not_ge hle
    calc (2 * u) * Real.exp (-c * u ^ p)
        ≤ (2 * uStar) * Real.exp (-c * uStar ^ p) :=
          hanti (le_refl uStar) (le_of_lt hlt) (le_of_lt hlt)
      _ = M := hval

/-- Unimodal Riemann-sum comparison for any nonnegative function `f : ℝ → ℝ` increasing on
`[0, u_*]`, decreasing on `[u_*, ∞)`, bounded by `M`, and integrable on `(0, ∞)`:
`|∑_{ℓ=0}^∞ f(ℓ + 1/2) - ∫_0^∞ f(u) du| ≤ 3 M`. -/
lemma unimodal_midpoint_sum_error (f : ℝ → ℝ) (uStar M : ℝ)
    (huStar : 0 < uStar) (hM : 0 ≤ M)
    (hf_nn : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hf_le : ∀ u, 0 ≤ u → f u ≤ M)
    (hmono : MonotoneOn f (Icc 0 uStar))
    (hanti : AntitoneOn f (Ici uStar))
    (hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    Summable (fun ℓ : ℕ => f ((ℓ : ℝ) + 1 / 2)) ∧
    |(∑' ℓ : ℕ, f ((ℓ : ℝ) + 1 / 2)) - ∫ u in Ioi (0 : ℝ), f u| ≤ 3 * M := by
  -- For each `ℓ : ℕ`, let `I_ℓ = ∫ u in (ℓ : ℝ)..(ℓ + 1 : ℝ), f u`.
  -- Notice `f(ℓ + 1/2) ≤ ∫_{ℓ+1/2}^{ℓ+3/2} f` if `ℓ + 3/2 ≤ uStar`,
  -- and `f(ℓ + 1/2) ≤ ∫_{ℓ-1/2}^{ℓ+1/2} f` if `uStar ≤ ℓ - 1/2`!
  -- Even cleaner: compare each shifted unit interval `J_k = ∫ u in (k : ℝ)..(k + 1 : ℝ), f u`:
  -- Let `K = Nat.ceil uStar`.
  -- For `ℓ + 1 ≤ K`, `ℓ + 1/2 ≤ uStar` or `ℓ + 1/2 ≤ K`: actually let `K = Nat.floor uStar`.
  -- Then `K ≤ uStar < K + 1`:
  --   * For `ℓ < K`: `ℓ + 1 ≤ K ≤ uStar`, so on `[ℓ + 1/2, ℓ + 1]` we have `f(ℓ + 1/2) ≤ f(u)`,
  --     and even simpler, on `[ℓ + 1, ℓ + 2]` if `ℓ + 1 < K`: wait — just shift by 1!
  --     For `ℓ + 1 ≤ K` (i.e. `ℓ + 1 ≤ uStar`): on `[ℓ + 1/2, ℓ + 1] ⊂ [0, uStar]` doesn't cover length 1,
  --     use `[ℓ + 1, ℓ + 2]`? Even simpler: for `ℓ + 1 ≤ K`, `ℓ + 1/2 ≤ u` for all `u ∈ [ℓ + 1, ℓ + 2]`
  --     ONLY when `ℓ + 2 ≤ uStar`! Wait: for `ℓ < K - 1` (i.e. `ℓ + 2 ≤ K`), `ℓ + 2 ≤ uStar`, so
  --     `f(ℓ + 1/2) ≤ ∫_{ℓ+1}^{ℓ+2} f`!
  --     And for `ℓ ≥ K + 2`, `uStar < K + 1 ≤ ℓ - 1`, wait `K + 1 ≤ ℓ`, so on `[ℓ - 1, ℓ] ⊂ [uStar, ∞)`,
  --     `u ≤ ℓ ≤ ℓ + 1/2` so `f(ℓ + 1/2) ≤ f(u)`, hence `f(ℓ + 1/2) ≤ ∫_{ℓ-1}^{ℓ} f`!
  -- Let's check the EXACT intervals!
  -- Let `K = Nat.floor uStar`, so `(K : ℝ) ≤ uStar < (K : ℝ) + 1`.
  let K : ℕ := Nat.floor uStar
  have hK_le : (K : ℝ) ≤ uStar := Nat.floor_le (le_of_lt huStar)
  have hK_gt : uStar < (K : ℝ) + 1 := Nat.lt_floor_add_one uStar
  -- Integrability on every `[a, b]` with `0 ≤ a ≤ b`:
  have hint_Ioc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun a b ha hab => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
  -- Also `∑' n : ℕ, ∫ u in (n : ℝ)..(n + 1 : ℝ), f u = ∫ u in Ioi 0, f u`.
  have hdecomp : HasSum (fun n : ℕ => ∫ u in (n : ℝ)..((n : ℝ) + 1), f u)
      (∫ u in Ioi (0 : ℝ), f u) := by
    -- Decompose `Ioi 0` into disjoint unit intervals via `MeasureTheory.hasSum_integral_iUnion`.
    have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (n : ℝ) ((n : ℝ) + 1) := by
      ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      constructor
      · intro hx
        refine ⟨Nat.ceil x - 1, ?_, ?_⟩
        · have hc : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
          have : ((Nat.ceil x - 1 : ℕ) : ℝ) = (Nat.ceil x : ℝ) - 1 := by
            rw [Nat.cast_sub hc, Nat.cast_one]
          rw [this]
          have hlt := Nat.ceil_lt_add_one (le_of_lt hx)
          linarith
        · have hc : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
          have : ((Nat.ceil x - 1 : ℕ) : ℝ) + 1 = (Nat.ceil x : ℝ) := by
            rw [Nat.cast_sub hc, Nat.cast_one]; ring
          rw [this]
          exact Nat.le_ceil x
      · rintro ⟨n, h1, _⟩
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
    have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => Ioc (n : ℝ) ((n : ℝ) + 1)) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x hi hj
      have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith [hi.2, hj.1]
    have hmeas : ∀ n : ℕ, MeasurableSet (Ioc (n : ℝ) ((n : ℝ) + 1)) :=
      fun _ => measurableSet_Ioc
    have hsum := MeasureTheory.hasSum_integral_iUnion hmeas hdisj (by rwa [← hU])
    rw [← hU] at hsum
    convert hsum using 1
    ext n
    rw [intervalIntegral.integral_of_le (by linarith)]
  -- Define `J n = ∫ u in (n : ℝ)..(n + 1 : ℝ), f u`.
  let J : ℕ → ℝ := fun n => ∫ u in (n : ℝ)..((n : ℝ) + 1), f u
  have hJ_nn : ∀ n : ℕ, 0 ≤ J n := fun n => by
    dsimp [J]
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_nonneg measurableSet_Ioc (fun u hu => hf_nn u (le_trans (Nat.cast_nonneg n) (le_of_lt hu.1)))
  have hJ_le : ∀ n : ℕ, J n ≤ M := fun n => by
    dsimp [J]
    calc (∫ u in (n : ℝ)..((n : ℝ) + 1), f u)
        ≤ ∫ u in (n : ℝ)..((n : ℝ) + 1), M := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hint_Ioc _ _ (Nat.cast_nonneg n) (by linarith)) intervalIntegrable_const
            (fun u hu => hf_le u (le_trans (Nat.cast_nonneg n) hu.1))
      _ = M := by simp
  -- Upper bound on `f(ℓ + 1/2)`:
  -- * If `ℓ + 2 ≤ K`: `∀ u ∈ [ℓ + 1, ℓ + 2]`, `ℓ + 1/2 ≤ u ≤ uStar`, so `f(ℓ + 1/2) ≤ J (ℓ + 1)`.
  -- * If `K + 2 ≤ ℓ`: `∀ u ∈ [ℓ - 1, ℓ]`, `uStar ≤ u ≤ ℓ + 1/2`, so `f(ℓ + 1/2) ≤ J (ℓ - 1)`.
  have hf_le_J_left : ∀ ℓ : ℕ, ℓ + 2 ≤ K → f ((ℓ : ℝ) + 1 / 2) ≤ J (ℓ + 1) := by
    intro ℓ hℓ
    dsimp [J]
    have hle1 : ((ℓ + 1 : ℕ) : ℝ) + 1 ≤ uStar := by
      have : ((ℓ + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hℓ
      push_cast at this ⊢; linarith
    calc f ((ℓ : ℝ) + 1 / 2)
        = ∫ _ in ((ℓ + 1 : ℕ) : ℝ)..(((ℓ + 1 : ℕ) : ℝ) + 1), f ((ℓ : ℝ) + 1 / 2) := by simp
      _ ≤ ∫ u in ((ℓ + 1 : ℕ) : ℝ)..(((ℓ + 1 : ℕ) : ℝ) + 1), f u := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hint_Ioc _ _ (Nat.cast_nonneg _) (by linarith)) (fun u hu => ?_)
          have hℓ_le : (ℓ : ℝ) + 1 / 2 ≤ uStar := by push_cast at hle1; linarith
          refine hmono ⟨by positivity, hℓ_le⟩
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) (ℓ + 1), hu.1], by linarith [hu.2]⟩ ?_
          push_cast at hu; linarith [hu.1]
  have hf_le_J_right : ∀ ℓ : ℕ, K + 2 ≤ ℓ → f ((ℓ : ℝ) + 1 / 2) ≤ J (ℓ - 1) := by
    intro ℓ hℓ
    dsimp [J]
    have h1 : 1 ≤ ℓ := by omega
    have hge1 : uStar ≤ ((ℓ - 1 : ℕ) : ℝ) := by
      have : ((K + 1 : ℕ) : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (show K + 1 ≤ ℓ - 1 by omega)
      push_cast at this; linarith
    calc f ((ℓ : ℝ) + 1 / 2)
        = ∫ _ in ((ℓ - 1 : ℕ) : ℝ)..(((ℓ - 1 : ℕ) : ℝ) + 1), f ((ℓ : ℝ) + 1 / 2) := by simp
      _ ≤ ∫ u in ((ℓ - 1 : ℕ) : ℝ)..(((ℓ - 1 : ℕ) : ℝ) + 1), f u := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hint_Ioc _ _ (Nat.cast_nonneg _) (by linarith)) (fun u hu => ?_)
          have hcast : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by
            rw [Nat.cast_sub h1, Nat.cast_one]; ring
          refine hanti (mem_Ici.mpr (le_trans hge1 hu.1))
            (mem_Ici.mpr (by linarith [hge1, hcast])) (by linarith [hu.2, hcast])
  -- Summability of `f(ℓ + 1/2)` immediately follows from `hdecomp.summable`!
  have hf_sum : Summable (fun ℓ : ℕ => f ((ℓ : ℝ) + 1 / 2)) := by
    rw [← summable_nat_add_iff (K + 2)]
    refine Summable.of_nonneg_of_le (fun ℓ => hf_nn _ (by positivity))
      (fun ℓ => ?_) ((summable_nat_add_iff (K + 1)).mpr hdecomp.summable)
    have h := hf_le_J_right (ℓ + (K + 2)) (by omega)
    have hsub : ℓ + (K + 2) - 1 = ℓ + (K + 1) := by omega
    rwa [hsub] at h
  -- Now compare partial sums `∑_{ℓ < N} f(ℓ + 1/2)` and `∑_{n < N} J n` for any `N ≥ K + 3`!
  -- Actually, we can compare the infinite sums directly via partial sums!
  -- Upper bound on `∑_{ℓ < N} f(ℓ + 1/2)` for `N ≥ K + 3`:
  -- Split `Finset.range N`:
  --   * `ℓ ∈ [0, K - 1)` (i.e. `ℓ + 2 ≤ K`): `f(ℓ + 1/2) ≤ J(ℓ + 1)`, indices `ℓ + 1 ∈ [1, K - 1]`
  --   * `ℓ ∈ [K - 1, K + 1]` (at most 3 values: `K - 1, K, K + 1`): each `f(ℓ + 1/2) ≤ M`, sum ≤ `3 M`
  --   * `ℓ ∈ [K + 2, N)`: `f(ℓ + 1/2) ≤ J(ℓ - 1)`, indices `ℓ - 1 ∈ [K + 1, N - 2]`
  -- Disjoint subsets of `J`! Their sum is `≤ ∑_{n < N} J n`!
  -- Wait: for `K = 0`, the middle block is `{0, 1}` (2 values ≤ 3)!
  -- Lower bound on `∑_{n < N} J n`:
  --   * For `n + 1 ≤ K` (i.e. `n + 1 ≤ uStar`): on `[n, n + 1]`, `u ≤ n + 1 ≤ n + 3/2`? Wait:
  --     If `n + 2 ≤ K`? No: for `n + 1 ≤ K`, `n + 1/2` isn't `≥ n + 1`, so use `f(n + 3/2)`!
  --     Specifically: for `n + 1 < K` (i.e. `n + 2 ≤ K`), `n + 3/2 ≤ K ≤ uStar`, so for `u ∈ [n, n+1]`,
  --     `u ≤ n + 1 ≤ n + 3/2 ≤ uStar`, hence `J n ≤ f((n + 1) + 1/2)`!
  --   * For `n ≥ K + 2`: on `[n, n + 1]`, `uStar < K + 1 ≤ n - 1 + 1/2`? Wait: `K + 1 ≤ n - 1` needs `n ≥ K + 2`,
  --     then `uStar < K + 1 ≤ n - 1 + 1/2 ≤ n ≤ u`, so `f(u) ≤ f((n - 1) + 1/2)`, hence `J n ≤ f((n - 1) + 1/2)`!
  --   * Middle block of `J n`: at most `{K - 1, K, K + 1}` (3 indices!), each `J n ≤ M`, sum ≤ `3 M`!
  -- WHOA! Both upper AND lower bounds have the EXACT SAME 3-index middle block `{K - 1, K, K + 1}`!!
  have hJ_le_f_left : ∀ n : ℕ, n + 2 ≤ K → J n ≤ f (((n + 1 : ℕ) : ℝ) + 1 / 2) := by
    intro n hn
    dsimp [J]
    have hle1 : ((n + 1 : ℕ) : ℝ) + 1 / 2 ≤ uStar := by
      have : ((n + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hn
      push_cast at this ⊢; linarith
    calc (∫ u in (n : ℝ)..((n : ℝ) + 1), f u)
        ≤ ∫ _ in (n : ℝ)..((n : ℝ) + 1), f (((n + 1 : ℕ) : ℝ) + 1 / 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hint_Ioc _ _ (Nat.cast_nonneg n) (by linarith)) intervalIntegrable_const (fun u hu => ?_)
          refine hmono ⟨le_trans (Nat.cast_nonneg n) hu.1, by push_cast at hle1; linarith [hu.2]⟩
            ⟨by positivity, hle1⟩ (by push_cast; linarith [hu.2])
      _ = f (((n + 1 : ℕ) : ℝ) + 1 / 2) := by simp
  have hJ_le_f_right : ∀ n : ℕ, K + 2 ≤ n → J n ≤ f (((n - 1 : ℕ) : ℝ) + 1 / 2) := by
    intro n hn
    dsimp [J]
    have h1 : 1 ≤ n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub h1, Nat.cast_one]; ring
    have hge1 : uStar ≤ ((n - 1 : ℕ) : ℝ) + 1 / 2 := by
      have : ((K + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show K + 1 ≤ n - 1 by omega)
      push_cast at this; linarith
    calc (∫ u in (n : ℝ)..((n : ℝ) + 1), f u)
        ≤ ∫ _ in (n : ℝ)..((n : ℝ) + 1), f (((n - 1 : ℕ) : ℝ) + 1 / 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hint_Ioc _ _ (Nat.cast_nonneg n) (by linarith)) intervalIntegrable_const (fun u hu => ?_)
          refine hanti (mem_Ici.mpr hge1)
            (mem_Ici.mpr (by linarith [hge1, hu.1, hcast])) (by linarith [hu.1, hcast])
      _ = f (((n - 1 : ℕ) : ℝ) + 1 / 2) := by simp
  -- Clean helper: for any two nonnegative summable sequences `a, b` satisfying
  -- `a ℓ ≤ b (ℓ + 1)` for `ℓ + 2 ≤ K`, `a ℓ ≤ b (ℓ - 1)` for `K + 2 ≤ ℓ`, and `a ℓ ≤ M`,
  -- we have `∑' a ≤ (∑' b) + 3 * M`!
  have htsum_shift : ∀ (a b : ℕ → ℝ), Summable a → Summable b →
      (∀ n, 0 ≤ b n) → (∀ n, a n ≤ M) →
      (∀ n, n + 2 ≤ K → a n ≤ b (n + 1)) →
      (∀ n, K + 2 ≤ n → a n ≤ b (n - 1)) →
      (∑' n, a n) ≤ (∑' n, b n) + 3 * M := by
    intro a b ha hb hb_nn ha_le hL hR
    refine le_of_tendsto (ha.hasSum.tendsto_sum_nat) ?_
    filter_upwards [eventually_ge_atTop (K + 3)] with N hN
    -- Split `range N` into `range (K - 1)`, `[K - 1, K + 2)`, and `[K + 2, N)`.
    let A1 := Finset.range (K - 1)
    let A2 := Finset.Ico (K - 1) (K + 2)
    let A3 := Finset.Ico (K + 2) N
    have hsplit : Finset.range N = A1 ∪ A2 ∪ A3 := by
      ext n; simp only [A1, A2, A3, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [A1, A2, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hdisj123 : Disjoint (A1 ∪ A2) A3 := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [A1, A2, A3, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    have hS1 : ∑ n ∈ A1, a n ≤ ∑ n ∈ A1.image (· + 1), b n := by
      rw [Finset.sum_image (fun x _ y _ h => Nat.add_right_cancel h)]
      exact Finset.sum_le_sum (fun n hn => hL n (by simp only [A1, Finset.mem_range] at hn; omega))
    have hS2 : ∑ n ∈ A2, a n ≤ 3 * M := by
      calc ∑ n ∈ A2, a n ≤ ∑ _ ∈ A2, M := Finset.sum_le_sum (fun n _ => ha_le n)
        _ = (A2.card : ℝ) * M := by simp
        _ ≤ 3 * M := by
            have hcard : A2.card ≤ 3 := by simp [A2]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM
    have hS3 : ∑ n ∈ A3, a n ≤ ∑ n ∈ A3.image (· - 1), b n := by
      rw [Finset.sum_image (fun x hx y hy h => by
        simp only [A3, Finset.mem_coe, Finset.mem_Ico] at hx hy; omega)]
      exact Finset.sum_le_sum (fun n hn => hR n (by simp only [A3, Finset.mem_Ico] at hn; omega))
    have hdisjB : Disjoint (A1.image (· + 1)) (A3.image (· - 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [A1, A3, Finset.mem_image, Finset.mem_range, Finset.mem_Ico] at h1 h2
      rcases h1 with ⟨x, hx, h1eq⟩
      rcases h2 with ⟨y, hy, h2eq⟩
      omega
    have hB_le : ∑ m ∈ A1.image (· + 1) ∪ A3.image (· - 1), b m ≤ ∑' n, b n :=
      hb.sum_le_tsum _ (fun n _ => hb_nn n)
    rw [Finset.sum_union hdisjB] at hB_le
    linarith
  refine ⟨hf_sum, ?_⟩
  rw [← hdecomp.tsum_eq, abs_le]
  constructor
  · have h2 := htsum_shift J (fun ℓ => f ((ℓ : ℝ) + 1 / 2)) hdecomp.summable hf_sum
      (fun ℓ => hf_nn _ (by positivity)) hJ_le hJ_le_f_left hJ_le_f_right
    linarith
  · have h1 := htsum_shift (fun ℓ => f ((ℓ : ℝ) + 1 / 2)) J hf_sum hdecomp.summable
      hJ_nn (fun ℓ => hf_le _ (by positivity)) hf_le_J_left hf_le_J_right
    linarith

/-- **Unified High-Temperature Partial-Wave Asymptotic Theorem (`p ≥ 2`):**
For any exponent `p ≥ 2`, as `c → 0⁺`,
`c^{2/p} ∑_{ℓ=0}^∞ (2ℓ + 1) exp(-c (ℓ + 1/2)^p) → (2 / p) Γ(2 / p)`.
This single theorem yields the high-temperature limits for finite-range black-sphere (`p = 2`),
van der Waals Gorin capture (`p = 3`), and ion--neutral Langevin capture (`p = 4`). -/
theorem partial_wave_boltzmann_sum_asymptotic {p : ℝ} (hp : 2 ≤ p) :
    Tendsto (fun c : ℝ =>
      c ^ ((2 : ℝ) / p) * ∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * Real.exp (-c * ((ℓ : ℝ) + 1 / 2) ^ p))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / p) * Real.Gamma (2 / p))) := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  -- Bound `|c^{2/p} S(c) - (2/p) Γ(2/p)| ≤ 6 (p^{-1/p} e^{-1/p}) c^{1/p} → 0`.
  have herr_tendsto : Tendsto (fun c : ℝ =>
      c ^ ((2 : ℝ) / p) * (3 * (2 * (p * c) ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsim : ∀ c : ℝ, 0 < c →
        c ^ ((2 : ℝ) / p) * (3 * (2 * (p * c) ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p)))) =
        (6 * p ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p))) * c ^ ((1 : ℝ) / p) := by
      intro c hc
      rw [Real.mul_rpow (le_of_lt hp_pos) (le_of_lt hc)]
      have hcp : c ^ ((2 : ℝ) / p) * c ^ (-(1 : ℝ) / p) = c ^ ((1 : ℝ) / p) := by
        rw [← Real.rpow_add hc]; congr 1; ring
      calc c ^ ((2 : ℝ) / p) * (3 * (2 * (p ^ (-(1 : ℝ) / p) * c ^ (-(1 : ℝ) / p)) * Real.exp (-(1 / p))))
          = (6 * p ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p))) * (c ^ ((2 : ℝ) / p) * c ^ (-(1 : ℝ) / p)) := by ring
        _ = (6 * p ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p))) * c ^ ((1 : ℝ) / p) := by rw [hcp]
    refine Filter.Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with c hc
      exact (hsim c hc).symm) ?_
    have ht : Tendsto (fun c : ℝ => (6 * p ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p))) * c ^ ((1 : ℝ) / p))
        (𝓝[>] (0 : ℝ)) (𝓝 ((6 * p ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p))) * (0 : ℝ) ^ ((1 : ℝ) / p))) :=
      tendsto_const_nhds.mul
        (((Real.continuous_rpow_const (le_of_lt (div_pos one_pos hp_pos))).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds)
    have h0 : (6 * p ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p))) * (0 : ℝ) ^ ((1 : ℝ) / p) = 0 := by
      rw [Real.zero_rpow (div_pos one_pos hp_pos).ne', mul_zero]
    rwa [h0] at ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hE := (Metric.tendsto_nhds.mp herr_tendsto) ε hε
  filter_upwards [self_mem_nhdsWithin, hE] with c hc hEc
  have hc_pos : 0 < c := hc
  rw [Real.dist_eq] at hEc ⊢
  have huni := radial_power_exp_unimodal hp1 hc_pos
  rcases huni with ⟨huStar, hmono, hanti, hle⟩
  have hf_int : IntegrableOn (fun u : ℝ => (2 * u) * Real.exp (-c * u ^ p)) (Ioi (0 : ℝ)) volume := by
    have hGconv : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((2 : ℝ) / p - 1)) (Ioi (0 : ℝ)) volume :=
      Real.GammaIntegral_convergent (div_pos two_pos hp_pos)
    have hscale : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ ((2 : ℝ) / p - 1))
        (Ioi (0 : ℝ)) volume := by
      exact (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun t : ℝ => Real.exp (-t) * t ^ ((2 : ℝ) / p - 1)) 0 hc_pos).mpr (by simpa using hGconv)
    have hg : IntegrableOn (fun t : ℝ => (2 / p) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1)))
        (Ioi (0 : ℝ)) volume := by
      have h1 : IntegrableOn
          (fun t : ℝ => (2 / p) * c ^ (1 - (2 : ℝ) / p) *
            (Real.exp (-(c * t)) * (c * t) ^ ((2 : ℝ) / p - 1))) (Ioi (0 : ℝ)) volume :=
        hscale.const_mul ((2 / p) * c ^ (1 - (2 : ℝ) / p))
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht_pos : 0 < t := ht
      dsimp only
      rw [Real.mul_rpow (le_of_lt hc_pos) (le_of_lt ht_pos)]
      have hc1 : c ^ (1 - (2 : ℝ) / p) * c ^ ((2 : ℝ) / p - 1) = 1 := by
        rw [← Real.rpow_add hc_pos, show 1 - (2 : ℝ) / p + (2 / p - 1) = 0 by ring, Real.rpow_zero]
      calc (2 / p) * c ^ (1 - (2 : ℝ) / p) * (Real.exp (-(c * t)) * (c ^ ((2 : ℝ) / p - 1) * t ^ ((2 : ℝ) / p - 1)))
          = (2 / p) * (c ^ (1 - (2 : ℝ) / p) * c ^ ((2 : ℝ) / p - 1)) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1)) := by ring
        _ = (2 / p) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1)) := by rw [hc1, mul_one]
    have hchg := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
      (fun t : ℝ => (2 / p) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1))) hp_pos.ne').mpr hg
    refine hchg.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu_pos : 0 < u := hu
    dsimp only
    rw [abs_of_pos hp_pos, ← Real.rpow_mul (le_of_lt hu_pos)]
    have hexp : p * (2 / p - 1) = 2 - p := by field_simp
    rw [hexp, show -(c * u ^ p) = -c * u ^ p by ring]
    have hsmul : u ^ (p - 1) * u ^ (2 - p) = u := by
      rw [← Real.rpow_add hu_pos]
      have h1 : p - 1 + (2 - p) = (1 : ℝ) := by ring
      rw [h1, Real.rpow_one]
    simp only [smul_eq_mul]
    calc p * u ^ (p - 1) * ((2 / p) * (Real.exp (-c * u ^ p) * u ^ (2 - p)))
        = 2 * (u ^ (p - 1) * u ^ (2 - p)) * Real.exp (-c * u ^ p) := by field_simp
      _ = 2 * u * Real.exp (-c * u ^ p) := by rw [hsmul]
  have hM_nn : 0 ≤ 2 * (p * c) ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p)) := by positivity
  have hmid := unimodal_midpoint_sum_error
    (fun u : ℝ => (2 * u) * Real.exp (-c * u ^ p))
    ((p * c) ^ (-(1 : ℝ) / p))
    (2 * (p * c) ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p)))
    huStar hM_nn (fun u hu => by positivity) hle hmono hanti hf_int
  have hsum_eq : (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * Real.exp (-c * ((ℓ : ℝ) + 1 / 2) ^ p)) =
      ∑' ℓ : ℕ, (2 * ((ℓ : ℝ) + 1 / 2)) * Real.exp (-c * ((ℓ : ℝ) + 1 / 2) ^ p) := by
    congr 1; ext ℓ; ring
  rw [hsum_eq]
  have hint := radial_power_exp_integral hp_pos hc_pos
  have hcancel : c ^ ((2 : ℝ) / p) * ((2 / p) * c ^ (-(2 : ℝ) / p) * Real.Gamma (2 / p)) =
      (2 / p) * Real.Gamma (2 / p) := by
    have hc1 : c ^ ((2 : ℝ) / p) * c ^ (-(2 : ℝ) / p) = 1 := by
      rw [← Real.rpow_add hc_pos, show (2 : ℝ) / p + -(2 : ℝ) / p = 0 by ring, Real.rpow_zero]
    calc c ^ ((2 : ℝ) / p) * ((2 / p) * c ^ (-(2 : ℝ) / p) * Real.Gamma (2 / p))
        = (2 / p) * (c ^ ((2 : ℝ) / p) * c ^ (-(2 : ℝ) / p)) * Real.Gamma (2 / p) := by ring
      _ = (2 / p) * Real.Gamma (2 / p) := by rw [hc1, mul_one]
  have hdiff : c ^ ((2 : ℝ) / p) *
      (∑' ℓ : ℕ, (2 * ((ℓ : ℝ) + 1 / 2)) * Real.exp (-c * ((ℓ : ℝ) + 1 / 2) ^ p)) -
      (2 / p) * Real.Gamma (2 / p) =
      c ^ ((2 : ℝ) / p) *
        ((∑' ℓ : ℕ, (2 * ((ℓ : ℝ) + 1 / 2)) * Real.exp (-c * ((ℓ : ℝ) + 1 / 2) ^ p)) -
          ∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-c * u ^ p)) := by
    rw [hint, mul_sub, hcancel]
  rw [hdiff, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc_pos _)]
  have hEc' : c ^ ((2 : ℝ) / p) * (3 * (2 * (p * c) ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p)))) < ε := by
    rw [sub_zero, abs_of_nonneg (by positivity)] at hEc
    exact hEc
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmid.2 (le_of_lt (Real.rpow_pos_of_pos hc_pos _))) hEc'

/-- **Theorem 2.2 Parts 2 & 3 (Finite-range high-`k_th R` Gaussian partial-wave limit):**
For any `δ ∈ (0, 1)`, as `x = k_th R → +∞`,
`(1 / x²) ∑_{ℓ=0}^∞ (2ℓ + 1) exp(-(1 - δ) (ℓ + 1/2)² / x²) → 1 / (1 - δ)`.
Sending `δ → 0⁺` yields `Ψ_inel → 1` (black sphere `π R² ⟨v⟩_T`) and `K_tot / (π R² ⟨v⟩_T) → 4`. -/
theorem finiteRange_high_kthR_gaussian_limit {δ : ℝ} (hδ1 : δ < 1) :
    Tendsto (fun x : ℝ =>
      (1 / x ^ 2) * ∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
        Real.exp (-((1 - δ) / x ^ 2) * ((ℓ : ℝ) + 1 / 2) ^ 2))
      atTop (𝓝 (1 / (1 - δ))) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hbase := partial_wave_boltzmann_sum_asymptotic (p := 2) (le_refl 2)
  have hval : (2 / (2 : ℝ)) * Real.Gamma (2 / (2 : ℝ)) = 1 := by
    norm_num [Real.Gamma_one]
  rw [hval] at hbase
  have hmap : Tendsto (fun x : ℝ => (1 - δ) / x ^ 2) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hinv : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_pos h1δ (sq_pos_of_pos hx)
  have hcomp := (hbase.comp hmap).const_mul (1 / (1 - δ))
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hrpow : ((1 - δ) / x ^ 2) ^ ((2 : ℝ) / 2) = (1 - δ) / x ^ 2 := by
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  have hsq : ∀ ℓ : ℕ, ((ℓ : ℝ) + 1 / 2) ^ (2 : ℝ) = ((ℓ : ℝ) + 1 / 2) ^ (2 : ℕ) :=
    fun ℓ => Real.rpow_natCast _ 2
  simp only [Function.comp_apply, hrpow, hsq]
  have hcoef : (1 / (1 - δ)) * ((1 - δ) / x ^ 2) = 1 / x ^ 2 := by field_simp
  rw [← mul_assoc, hcoef]

/-- **Theorem 2.2 Part 3 (Uniform `S_ℓ → -1` total cross-section saturation):**
If `S = -(1 - ε₂) / (1 - ε₁)` with `‖ε₁‖ < 1`, then
`‖S + 1‖ ≤ (‖ε₁‖ + ‖ε₂‖) / (1 - ‖ε₁‖)` and `4 - 2 (‖ε₁‖ + ‖ε₂‖) / (1 - ‖ε₁‖) ≤ 2 (1 - Re S)`.
Hence as `ε₁, ε₂ → 0`, `S → -1` and `2(1 - Re S) → 4`. -/
theorem s_matrix_total_cross_section_near_neg_one (ε₁ ε₂ : ℂ) (hε₁ : ‖ε₁‖ < 1) :
    let S : ℂ := -(1 - ε₂) / (1 - ε₁)
    ‖S + 1‖ ≤ (‖ε₁‖ + ‖ε₂‖) / (1 - ‖ε₁‖) ∧
    4 - 2 * (‖ε₁‖ + ‖ε₂‖) / (1 - ‖ε₁‖) ≤ 2 * (1 - S.re) := by
  intro S
  have h1ne : (1 : ℂ) - ε₁ ≠ 0 := by
    intro h0
    have h1 : ε₁ = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hε₁
    linarith
  have h1norm : 1 - ‖ε₁‖ ≤ ‖(1 : ℂ) - ε₁‖ := by
    have := norm_sub_norm_le (1 : ℂ) ε₁
    simpa only [norm_one] using this
  have hpos : 0 < 1 - ‖ε₁‖ := by linarith
  have hS1 : S + 1 = (ε₂ - ε₁) / (1 - ε₁) := by
    dsimp [S]; field_simp [h1ne]; ring
  have hbound : ‖S + 1‖ ≤ (‖ε₁‖ + ‖ε₂‖) / (1 - ‖ε₁‖) := by
    rw [hS1, norm_div]
    calc ‖ε₂ - ε₁‖ / ‖(1 : ℂ) - ε₁‖
        ≤ (‖ε₂‖ + ‖ε₁‖) / (1 - ‖ε₁‖) := by
          refine div_le_div₀ (by positivity) (norm_sub_le ε₂ ε₁) hpos h1norm
      _ = (‖ε₁‖ + ‖ε₂‖) / (1 - ‖ε₁‖) := by ring
  refine ⟨hbound, ?_⟩
  have hre : (S + 1).re ≤ ‖S + 1‖ := Complex.re_le_norm (S + 1)
  simp only [Complex.add_re, Complex.one_re] at hre
  have hmul : 2 * ((‖ε₁‖ + ‖ε₂‖) / (1 - ‖ε₁‖)) = 2 * (‖ε₁‖ + ‖ε₂‖) / (1 - ‖ε₁‖) := by ring
  linarith

/-! ### 4. Exact Classical Gorin (`s = 6`) & Langevin (`s = 4`) Capture Recovery (Theorem 3.2 Part 3) -/

/-- **Exact centrifugal-barrier Boltzmann sum asymptotic (`ℓ(ℓ + 1)`):**
For any `p ≥ 2`, replacing `(ℓ + 1/2)^p` by the exact centrifugal barrier `(ℓ(ℓ + 1))^{p/2}`
yields the identical high-temperature limit as `c → 0⁺`:
`c^{2/p} ∑_{ℓ=0}^∞ (2ℓ + 1) exp(-c (ℓ(ℓ + 1))^{p/2}) → (2 / p) Γ(2 / p)`. -/
theorem partial_wave_centrifugal_barrier_sum_asymptotic {p : ℝ} (hp : 2 ≤ p) :
    Tendsto (fun c : ℝ =>
      c ^ ((2 : ℝ) / p) * ∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
        Real.exp (-c * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ (p / 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / p) * Real.Gamma (2 / p))) := by
  have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  have hbase := partial_wave_boltzmann_sum_asymptotic hp
  -- Upper sandwich: for `ℓ = 0`, term is `1`; for `ℓ = k + 1 ≥ 1`,
  -- `(k + 1/2)^2 < (k + 1)(k + 2) < (k + 3/2)^2`, so `exp(-c (ℓ(ℓ+1))^{p/2}) ≤ exp(-c (k+1/2)^p)`
  -- and `(2(k+1) + 1) = (2k + 1) + 2`.
  -- Bound `∑' k, exp(-c (k + 1/2)^p) ≤ 1 + c^{-1/p} Γ(1/p + 1)` by antitone integral comparison!
  have hzero_err : Tendsto (fun c : ℝ =>
      c ^ ((2 : ℝ) / p) * (1 + 2 * (1 + c ^ (-(1 : ℝ) / p) * Real.Gamma (1 / p + 1))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => c ^ ((2 : ℝ) / p)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 / p)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.zero_rpow (by positivity)] at ht
    have h2 : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / p)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.zero_rpow (by positivity)] at ht
    have hsum : Tendsto (fun c : ℝ =>
        3 * c ^ ((2 : ℝ) / p) + (2 * Real.Gamma (1 / p + 1)) * c ^ ((1 : ℝ) / p))
        (𝓝[>] (0 : ℝ)) (𝓝 (3 * 0 + (2 * Real.Gamma (1 / p + 1)) * 0)) :=
      (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
    rw [mul_zero, mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc_pos : 0 < c := hc
    have hcp : c ^ ((2 : ℝ) / p) * c ^ (-(1 : ℝ) / p) = c ^ ((1 : ℝ) / p) := by
      rw [← Real.rpow_add hc_pos]; congr 1; ring
    calc 3 * c ^ ((2 : ℝ) / p) + 2 * Real.Gamma (1 / p + 1) * c ^ ((1 : ℝ) / p)
        = 3 * c ^ ((2 : ℝ) / p) + 2 * Real.Gamma (1 / p + 1) * (c ^ ((2 : ℝ) / p) * c ^ (-(1 : ℝ) / p)) := by
            rw [hcp]
      _ = c ^ ((2 : ℝ) / p) * (1 + 2 * (1 + c ^ (-(1 : ℝ) / p) * Real.Gamma (1 / p + 1))) := by ring
  have hupper_lim : Tendsto (fun c : ℝ =>
      c ^ ((2 : ℝ) / p) * ∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * Real.exp (-c * ((ℓ : ℝ) + 1 / 2) ^ p) +
      c ^ ((2 : ℝ) / p) * (1 + 2 * (1 + c ^ (-(1 : ℝ) / p) * Real.Gamma (1 / p + 1))))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / p) * Real.Gamma (2 / p))) := by
    simpa using hbase.add hzero_err
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase hupper_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hc_pos : 0 < c := hc
    have hsum_mid : Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * Real.exp (-c * ((ℓ : ℝ) + 1 / 2) ^ p)) := by
      have huni := radial_power_exp_unimodal (by linarith : 1 ≤ p) hc_pos
      rcases huni with ⟨huStar, hmono, hanti, hle⟩
      have hf_int : IntegrableOn (fun u : ℝ => (2 * u) * Real.exp (-c * u ^ p)) (Ioi (0 : ℝ)) volume := by
        have hGconv : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((2 : ℝ) / p - 1)) (Ioi (0 : ℝ)) volume :=
          Real.GammaIntegral_convergent (div_pos two_pos hp_pos)
        have hscale : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ ((2 : ℝ) / p - 1))
            (Ioi (0 : ℝ)) volume :=
          (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
            (fun t : ℝ => Real.exp (-t) * t ^ ((2 : ℝ) / p - 1)) 0 hc_pos).mpr (by simpa using hGconv)
        have hg : IntegrableOn (fun t : ℝ => (2 / p) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1)))
            (Ioi (0 : ℝ)) volume := by
          have h1 : IntegrableOn (fun t : ℝ => (2 / p) * c ^ (1 - (2 : ℝ) / p) *
              (Real.exp (-(c * t)) * (c * t) ^ ((2 : ℝ) / p - 1))) (Ioi (0 : ℝ)) volume :=
            hscale.const_mul ((2 / p) * c ^ (1 - (2 : ℝ) / p))
          refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
          have ht_pos : 0 < t := ht; dsimp only
          rw [Real.mul_rpow (le_of_lt hc_pos) (le_of_lt ht_pos)]
          have hc1 : c ^ (1 - (2 : ℝ) / p) * c ^ ((2 : ℝ) / p - 1) = 1 := by
            rw [← Real.rpow_add hc_pos, show 1 - (2 : ℝ) / p + (2 / p - 1) = 0 by ring, Real.rpow_zero]
          calc (2 / p) * c ^ (1 - (2 : ℝ) / p) * (Real.exp (-(c * t)) * (c ^ ((2 : ℝ) / p - 1) * t ^ ((2 : ℝ) / p - 1)))
              = (2 / p) * (c ^ (1 - (2 : ℝ) / p) * c ^ ((2 : ℝ) / p - 1)) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1)) := by ring
            _ = (2 / p) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1)) := by rw [hc1, mul_one]
        have hchg := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
          (fun t : ℝ => (2 / p) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1))) hp_pos.ne').mpr hg
        refine hchg.congr_fun (fun u hu => ?_) measurableSet_Ioi
        have hu_pos : 0 < u := hu; dsimp only
        rw [abs_of_pos hp_pos, ← Real.rpow_mul (le_of_lt hu_pos)]
        have hexp : p * (2 / p - 1) = 2 - p := by field_simp
        rw [hexp, show -(c * u ^ p) = -c * u ^ p by ring]
        have hsmul : u ^ (p - 1) * u ^ (2 - p) = u := by
          rw [← Real.rpow_add hu_pos, show p - 1 + (2 - p) = (1 : ℝ) by ring, Real.rpow_one]
        simp only [smul_eq_mul]
        calc p * u ^ (p - 1) * ((2 / p) * (Real.exp (-c * u ^ p) * u ^ (2 - p)))
            = 2 * (u ^ (p - 1) * u ^ (2 - p)) * Real.exp (-c * u ^ p) := by field_simp
          _ = 2 * u * Real.exp (-c * u ^ p) := by rw [hsmul]
      have hmid := unimodal_midpoint_sum_error
        (fun u : ℝ => (2 * u) * Real.exp (-c * u ^ p))
        ((p * c) ^ (-(1 : ℝ) / p))
        (2 * (p * c) ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p)))
        huStar (by positivity) (fun u hu => by positivity) hle hmono hanti hf_int
      convert hmid.1 using 1; ext ℓ; ring
    have hsum_bar : Summable (fun ℓ : ℕ =>
        (2 * (ℓ : ℝ) + 1) * Real.exp (-c * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ (p / 2))) := by
      rw [← summable_nat_add_iff 1]
      have hmaj : Summable (fun k : ℕ => 3 * ((2 * (k : ℝ) + 1) * Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p))) :=
        hsum_mid.mul_left 3
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hmaj
      have hk_le : ((k : ℝ) + 1 / 2) ^ p ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2) := by
        have hsq : ((k : ℝ) + 1 / 2) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast; nlinarith
        calc ((k : ℝ) + 1 / 2) ^ p
            = (((k : ℝ) + 1 / 2) ^ (2 : ℕ)) ^ (p / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                congr 1; ring
          _ ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2) :=
                Real.rpow_le_rpow (by positivity) hsq (le_of_lt hp2_pos)
      have hexp : Real.exp (-c * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2)) ≤
          Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2k : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ 3 * (2 * (k : ℝ) + 1) := by push_cast; linarith
      calc (2 * ((k + 1 : ℕ) : ℝ) + 1) *
              Real.exp (-c * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2))
          ≤ (3 * (2 * (k : ℝ) + 1)) * Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p) :=
            mul_le_mul h2k hexp (by positivity) (by positivity)
        _ = 3 * ((2 * (k : ℝ) + 1) * Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p)) := by ring
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Summable.tsum_le_tsum (fun ℓ => ?_) hsum_mid hsum_bar
    have hle : ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ (p / 2) ≤ ((ℓ : ℝ) + 1 / 2) ^ p := by
      have hsq : (ℓ : ℝ) * ((ℓ : ℝ) + 1) ≤ ((ℓ : ℝ) + 1 / 2) ^ 2 := by nlinarith
      calc ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ (p / 2)
          ≤ (((ℓ : ℝ) + 1 / 2) ^ (2 : ℕ)) ^ (p / 2) :=
            Real.rpow_le_rpow (by positivity) hsq (le_of_lt hp2_pos)
        _ = ((ℓ : ℝ) + 1 / 2) ^ p := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
    have hexp : Real.exp (-c * ((ℓ : ℝ) + 1 / 2) ^ p) ≤
        Real.exp (-c * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ (p / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hc_pos : 0 < c := hc
    have hsum_mid : Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * Real.exp (-c * ((ℓ : ℝ) + 1 / 2) ^ p)) := by
      have huni := radial_power_exp_unimodal (by linarith : 1 ≤ p) hc_pos
      rcases huni with ⟨huStar, hmono, hanti, hle⟩
      have hf_int : IntegrableOn (fun u : ℝ => (2 * u) * Real.exp (-c * u ^ p)) (Ioi (0 : ℝ)) volume := by
        have hGconv : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((2 : ℝ) / p - 1)) (Ioi (0 : ℝ)) volume :=
          Real.GammaIntegral_convergent (div_pos two_pos hp_pos)
        have hscale : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ ((2 : ℝ) / p - 1))
            (Ioi (0 : ℝ)) volume :=
          (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
            (fun t : ℝ => Real.exp (-t) * t ^ ((2 : ℝ) / p - 1)) 0 hc_pos).mpr (by simpa using hGconv)
        have hg : IntegrableOn (fun t : ℝ => (2 / p) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1)))
            (Ioi (0 : ℝ)) volume := by
          have h1 : IntegrableOn (fun t : ℝ => (2 / p) * c ^ (1 - (2 : ℝ) / p) *
              (Real.exp (-(c * t)) * (c * t) ^ ((2 : ℝ) / p - 1))) (Ioi (0 : ℝ)) volume :=
            hscale.const_mul ((2 / p) * c ^ (1 - (2 : ℝ) / p))
          refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
          have ht_pos : 0 < t := ht; dsimp only
          rw [Real.mul_rpow (le_of_lt hc_pos) (le_of_lt ht_pos)]
          have hc1 : c ^ (1 - (2 : ℝ) / p) * c ^ ((2 : ℝ) / p - 1) = 1 := by
            rw [← Real.rpow_add hc_pos, show 1 - (2 : ℝ) / p + (2 / p - 1) = 0 by ring, Real.rpow_zero]
          calc (2 / p) * c ^ (1 - (2 : ℝ) / p) * (Real.exp (-(c * t)) * (c ^ ((2 : ℝ) / p - 1) * t ^ ((2 : ℝ) / p - 1)))
              = (2 / p) * (c ^ (1 - (2 : ℝ) / p) * c ^ ((2 : ℝ) / p - 1)) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1)) := by ring
            _ = (2 / p) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1)) := by rw [hc1, mul_one]
        have hchg := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
          (fun t : ℝ => (2 / p) * (Real.exp (-(c * t)) * t ^ ((2 : ℝ) / p - 1))) hp_pos.ne').mpr hg
        refine hchg.congr_fun (fun u hu => ?_) measurableSet_Ioi
        have hu_pos : 0 < u := hu; dsimp only
        rw [abs_of_pos hp_pos, ← Real.rpow_mul (le_of_lt hu_pos)]
        have hexp : p * (2 / p - 1) = 2 - p := by field_simp
        rw [hexp, show -(c * u ^ p) = -c * u ^ p by ring]
        have hsmul : u ^ (p - 1) * u ^ (2 - p) = u := by
          rw [← Real.rpow_add hu_pos, show p - 1 + (2 - p) = (1 : ℝ) by ring, Real.rpow_one]
        simp only [smul_eq_mul]
        calc p * u ^ (p - 1) * ((2 / p) * (Real.exp (-c * u ^ p) * u ^ (2 - p)))
            = 2 * (u ^ (p - 1) * u ^ (2 - p)) * Real.exp (-c * u ^ p) := by field_simp
          _ = 2 * u * Real.exp (-c * u ^ p) := by rw [hsmul]
      have hmid := unimodal_midpoint_sum_error
        (fun u : ℝ => (2 * u) * Real.exp (-c * u ^ p))
        ((p * c) ^ (-(1 : ℝ) / p))
        (2 * (p * c) ^ (-(1 : ℝ) / p) * Real.exp (-(1 / p)))
        huStar (by positivity) (fun u hu => by positivity) hle hmono hanti hf_int
      convert hmid.1 using 1; ext ℓ; ring
    have hsum_exp : Summable (fun k : ℕ => Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p)) :=
      Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        hsum_mid
    -- Bound `∑' k, exp(-c (k + 1/2)^p) ≤ 1 + ∫_0^∞ exp(-c u^p) du = 1 + c^{-1/p} Γ(1/p + 1)`:
    have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-c * u ^ p)) (Ioi (0 : ℝ)) volume := by
      have hGconv : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) / p - 1)) (Ioi (0 : ℝ)) volume :=
        Real.GammaIntegral_convergent (div_pos one_pos hp_pos)
      have hscale : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ ((1 : ℝ) / p - 1))
          (Ioi (0 : ℝ)) volume :=
        (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) / p - 1)) 0 hc_pos).mpr (by simpa using hGconv)
      have hg : IntegrableOn (fun t : ℝ => (1 / p) * (Real.exp (-(c * t)) * t ^ ((1 : ℝ) / p - 1)))
          (Ioi (0 : ℝ)) volume := by
        have h1 : IntegrableOn (fun t : ℝ => (1 / p) * c ^ (1 - (1 : ℝ) / p) *
            (Real.exp (-(c * t)) * (c * t) ^ ((1 : ℝ) / p - 1))) (Ioi (0 : ℝ)) volume :=
          hscale.const_mul ((1 / p) * c ^ (1 - (1 : ℝ) / p))
        refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have ht_pos : 0 < t := ht; dsimp only
        rw [Real.mul_rpow (le_of_lt hc_pos) (le_of_lt ht_pos)]
        have hc1 : c ^ (1 - (1 : ℝ) / p) * c ^ ((1 : ℝ) / p - 1) = 1 := by
          rw [← Real.rpow_add hc_pos, show 1 - (1 : ℝ) / p + (1 / p - 1) = 0 by ring, Real.rpow_zero]
        calc (1 / p) * c ^ (1 - (1 : ℝ) / p) * (Real.exp (-(c * t)) * (c ^ ((1 : ℝ) / p - 1) * t ^ ((1 : ℝ) / p - 1)))
            = (1 / p) * (c ^ (1 - (1 : ℝ) / p) * c ^ ((1 : ℝ) / p - 1)) * (Real.exp (-(c * t)) * t ^ ((1 : ℝ) / p - 1)) := by ring
          _ = (1 / p) * (Real.exp (-(c * t)) * t ^ ((1 : ℝ) / p - 1)) := by rw [hc1, mul_one]
      have hchg := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
        (fun t : ℝ => (1 / p) * (Real.exp (-(c * t)) * t ^ ((1 : ℝ) / p - 1))) hp_pos.ne').mpr hg
      refine hchg.congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hu_pos : 0 < u := hu; dsimp only
      rw [abs_of_pos hp_pos, ← Real.rpow_mul (le_of_lt hu_pos)]
      have hexp' : p * (1 / p - 1) = 1 - p := by field_simp
      rw [hexp', show -(c * u ^ p) = -c * u ^ p by ring]
      have hsmul : u ^ (p - 1) * u ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hu_pos, show p - 1 + (1 - p) = (0 : ℝ) by ring, Real.rpow_zero]
      simp only [smul_eq_mul]
      calc p * u ^ (p - 1) * ((1 / p) * (Real.exp (-c * u ^ p) * u ^ (1 - p)))
          = (u ^ (p - 1) * u ^ (1 - p)) * Real.exp (-c * u ^ p) := by field_simp
        _ = Real.exp (-c * u ^ p) := by rw [hsmul, one_mul]
    have htsum_exp_le : (∑' k : ℕ, Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p)) ≤
        1 + c ^ (-(1 : ℝ) / p) * Real.Gamma (1 / p + 1) := by
      rw [← integral_exp_neg_mul_rpow hp_pos hc_pos]
      have hanti_e : AntitoneOn (fun u : ℝ => Real.exp (-c * u ^ p)) (Ici 0) := by
        intro a ha b hb hab
        exact Real.exp_le_exp.mpr (by
          have hp_le := Real.rpow_le_rpow ha hab (le_of_lt hp_pos)
          nlinarith)
      have htail_le : (∑' k : ℕ, Real.exp (-c * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ p)) ≤
          ∫ u in Ioi (0 : ℝ), Real.exp (-c * u ^ p) := by
        have hdecomp : HasSum (fun k : ℕ => ∫ u in (k : ℝ)..((k : ℝ) + 1), Real.exp (-c * u ^ p))
            (∫ u in Ioi (0 : ℝ), Real.exp (-c * u ^ p)) := by
          have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (n : ℝ) ((n : ℝ) + 1) := by
            ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
            constructor
            · intro hx
              refine ⟨Nat.ceil x - 1, ?_, ?_⟩
              · have hc1 : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
                rw [Nat.cast_sub hc1, Nat.cast_one]
                linarith [Nat.ceil_lt_add_one (le_of_lt hx)]
              · have hc1 : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
                rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [Nat.le_ceil x]
            · rintro ⟨n, h1, _⟩; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => Ioc (n : ℝ) ((n : ℝ) + 1)) := by
            intro i j hij
            wlog hlt : i < j generalizing i j
            · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
            change Disjoint _ _; rw [Set.disjoint_left]; intro x hi hj
            have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
            linarith [hi.2, hj.1]
          have hsum := MeasureTheory.hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj (by rwa [← hU])
          rw [← hU] at hsum
          convert hsum using 1; ext n; rw [intervalIntegral.integral_of_le (by linarith)]
        rw [← hdecomp.tsum_eq]
        refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 1).mpr hsum_exp) hdecomp.summable
        have hint : IntervalIntegrable (fun u : ℝ => Real.exp (-c * u ^ p)) volume (k : ℝ) ((k : ℝ) + 1) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
          exact hexp_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Nat.cast_nonneg k)))
        calc Real.exp (-c * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ p)
            = ∫ _ in (k : ℝ)..((k : ℝ) + 1), Real.exp (-c * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ p) := by simp
          _ ≤ ∫ u in (k : ℝ)..((k : ℝ) + 1), Real.exp (-c * u ^ p) := by
              refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint (fun u hu => ?_)
              refine hanti_e (mem_Ici.mpr (le_trans (Nat.cast_nonneg k) hu.1)) (mem_Ici.mpr (by positivity)) ?_
              push_cast; linarith [hu.2]
      rw [hsum_exp.tsum_eq_zero_add]
      have h0 : Real.exp (-c * ((0 : ℕ) + 1 / 2 : ℝ) ^ p) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ c * ((0 : ℕ) + 1 / 2 : ℝ) ^ p := by positivity
        linarith
      linarith
    have hsum_bar : Summable (fun ℓ : ℕ =>
        (2 * (ℓ : ℝ) + 1) * Real.exp (-c * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ (p / 2))) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hsum_mid.mul_left 3)
      have hk_le : ((k : ℝ) + 1 / 2) ^ p ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2) := by
        have hsq : ((k : ℝ) + 1 / 2) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast; nlinarith
        calc ((k : ℝ) + 1 / 2) ^ p
            = (((k : ℝ) + 1 / 2) ^ (2 : ℕ)) ^ (p / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
          _ ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2) :=
                Real.rpow_le_rpow (by positivity) hsq (le_of_lt hp2_pos)
      have hexp : Real.exp (-c * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2)) ≤
          Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p) := Real.exp_le_exp.mpr (by nlinarith)
      have h2k : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ 3 * (2 * (k : ℝ) + 1) := by push_cast; linarith
      calc (2 * ((k + 1 : ℕ) : ℝ) + 1) *
              Real.exp (-c * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2))
          ≤ (3 * (2 * (k : ℝ) + 1)) * Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p) :=
            mul_le_mul h2k hexp (by positivity) (by positivity)
        _ = 3 * ((2 * (k : ℝ) + 1) * Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p)) := by ring
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hsum_bar.tsum_eq_zero_add]
    have h0_eq : (2 * ((0 : ℕ) : ℝ) + 1) * Real.exp (-c * (((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1)) ^ (p / 2)) = 1 := by
      simp [Real.zero_rpow hp2_pos.ne']
    rw [h0_eq]
    have htail_bar : (∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) + 1) *
        Real.exp (-c * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2))) ≤
        (∑' k : ℕ, (2 * (k : ℝ) + 1) * Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p)) +
        2 * (∑' k : ℕ, Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p)) := by
      rw [← tsum_mul_left, ← hsum_mid.tsum_add (hsum_exp.mul_left 2)]
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 1).mpr hsum_bar)
        (hsum_mid.add (hsum_exp.mul_left 2))
      have hk_le : ((k : ℝ) + 1 / 2) ^ p ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2) := by
        have hsq : ((k : ℝ) + 1 / 2) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast; nlinarith
        calc ((k : ℝ) + 1 / 2) ^ p
            = (((k : ℝ) + 1 / 2) ^ (2 : ℕ)) ^ (p / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
          _ ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2) :=
                Real.rpow_le_rpow (by positivity) hsq (le_of_lt hp2_pos)
      have hexp : Real.exp (-c * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) ^ (p / 2)) ≤
          Real.exp (-c * ((k : ℝ) + 1 / 2) ^ p) := Real.exp_le_exp.mpr (by nlinarith)
      have h2k : 2 * ((k + 1 : ℕ) : ℝ) + 1 = (2 * (k : ℝ) + 1) + 2 := by push_cast; ring
      rw [h2k]
      nlinarith
    linarith

/-- **Theorem 3.2 Part 3 (Exact classical Langevin capture integral & high-`τ` limit, `s = 4`):**
1. Exact integral identity: `K₀^unit(T) · ∫_0^∞ 2u exp(-u⁴ / (4 τ)) du = K_Langevin(ℏ, R_4, μ)`.
2. For any `δ < 1`, as `τ → +∞`, the discrete classical centrifugal-barrier sum using the exact
   barrier `E_b^{(4)}(ℓ) = (ℓ(ℓ + 1))² / 4` normalized by `K_Langevin / K₀^unit(T) = √(π τ)`
   converges to `(1 - δ)^{-1/2}` (which tends to `1` as `δ → 0⁺`). -/
theorem langevin_classical_capture_recovery
    (ℏ R_4 μ kBT : ℝ) (hℏ : 0 < ℏ) (hR4 : 0 < R_4) (hμ : 0 < μ) (hkBT : 0 < kBT) :
    let E_4 : ℝ := ℏ ^ 2 / (2 * μ * R_4 ^ 2)
    let τ : ℝ := kBT / E_4
    (K0Unit ℏ μ kBT * (∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-u ^ 4 / (4 * τ))) =
      K_Langevin ℏ R_4 μ) ∧
    ∀ δ : ℝ, δ < 1 →
      Tendsto (fun t : ℝ =>
        (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
          Real.exp (-((1 - δ) / (4 * t)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2)) /
        Real.sqrt (Real.pi * t))
        atTop (𝓝 ((1 - δ) ^ (-(1 : ℝ) / 2))) := by
  intro E_4 τ
  have hE4_pos : 0 < E_4 := by dsimp [E_4]; positivity
  have hτ_pos : 0 < τ := div_pos hkBT hE4_pos
  constructor
  · have hint := radial_power_exp_integral (p := 4) (c := 1 / (4 * τ)) (by norm_num) (by positivity)
    have heq_fn : (∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-u ^ 4 / (4 * τ))) =
        ∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-(1 / (4 * τ)) * u ^ (4 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 2; ring
    rw [heq_fn, hint]
    have hG : Real.Gamma ((2 : ℝ) / 4) = Real.sqrt Real.pi := by
      rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    have hpow : (1 / (4 * τ)) ^ (-(2 : ℝ) / 4) = 2 * Real.sqrt τ := by
      rw [show -(2 : ℝ) / 4 = -(1 / 2 : ℝ) by norm_num, one_div,
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hG, hpow]
    have hτ_sqrt : Real.sqrt τ = R_4 * Real.sqrt (2 * μ * kBT) / ℏ := by
      dsimp [τ, E_4]
      rw [div_div_eq_mul_div, mul_comm kBT,
        show 2 * μ * R_4 ^ 2 * kBT / ℏ ^ 2 = (R_4 ^ 2 / ℏ ^ 2) * (2 * μ * kBT) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg R_4),
        Real.sqrt_sq (le_of_lt hR4), Real.sqrt_sq (le_of_lt hℏ)]
      ring
    rw [hτ_sqrt]
    unfold K0Unit K_Langevin
    have hsq_prod : Real.sqrt (2 * Real.pi / (μ * kBT)) * Real.sqrt (2 * μ * kBT) =
        2 * Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : 2 * Real.pi / (μ * kBT) * (2 * μ * kBT) = 2 ^ 2 * Real.pi := by field_simp
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    calc (ℏ ^ 2 / μ * Real.sqrt (2 * Real.pi / (μ * kBT))) *
            (2 / 4 * (2 * (R_4 * Real.sqrt (2 * μ * kBT) / ℏ)) * Real.sqrt Real.pi)
        = (ℏ * R_4 / μ) * (Real.sqrt (2 * Real.pi / (μ * kBT)) * Real.sqrt (2 * μ * kBT)) *
            Real.sqrt Real.pi := by field_simp; norm_num
      _ = (ℏ * R_4 / μ) * (2 * Real.sqrt Real.pi) * Real.sqrt Real.pi := by rw [hsq_prod]
      _ = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * (ℏ * R_4 / μ) := by ring
      _ = 2 * Real.pi * (ℏ * R_4 / μ) := by rw [Real.mul_self_sqrt (le_of_lt Real.pi_pos)]
  · intro δ hδ1
    have h1δ : 0 < 1 - δ := by linarith
    have hbase := partial_wave_centrifugal_barrier_sum_asymptotic (p := 4) (by norm_num)
    have hval : (2 / (4 : ℝ)) * Real.Gamma (2 / (4 : ℝ)) = Real.sqrt Real.pi / 2 := by
      rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]; ring
    rw [hval] at hbase
    have hmap : Tendsto (fun t : ℝ => (1 - δ) / (4 * t)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have : (fun t : ℝ => (1 - δ) / (4 * t)) = fun t => ((1 - δ) / 4) * t⁻¹ := by
          ext t; ring
        rw [this]
        have ht := tendsto_const_nhds (x := (1 - δ) / 4) |>.mul hinv
        simpa using ht
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact div_pos h1δ (mul_pos (by norm_num) ht)
    have hcomp := (hbase.comp hmap).const_mul (2 * (1 - δ) ^ (-(1 : ℝ) / 2) / Real.sqrt Real.pi)
    have hlim : (2 * (1 - δ) ^ (-(1 : ℝ) / 2) / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) =
        (1 - δ) ^ (-(1 : ℝ) / 2) := by
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsp]
    rw [hlim] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpow2 : ∀ ℓ : ℕ, ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ ((4 : ℝ) / 2) = ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ (2 : ℕ) := by
      intro ℓ; rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [Function.comp_apply, hpow2]
    have hcrpow : ((1 - δ) / (4 * t)) ^ ((2 : ℝ) / 4) =
        (1 - δ) ^ ((1 : ℝ) / 2) / (2 * Real.sqrt t) := by
      rw [show (2 : ℝ) / 4 = (1 : ℝ) / 2 by norm_num,
        Real.div_rpow (le_of_lt h1δ) (by positivity), ← Real.sqrt_eq_rpow (4 * t),
        Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hcrpow]
    have hcancel : (1 - δ) ^ (-(1 : ℝ) / 2) * (1 - δ) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h1δ, show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero]
    rw [Real.sqrt_mul (le_of_lt Real.pi_pos)]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    calc (2 * (1 - δ) ^ (-(1 : ℝ) / 2) / Real.sqrt Real.pi) *
            ((1 - δ) ^ ((1 : ℝ) / 2) / (2 * Real.sqrt t) *
              ∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
                Real.exp (-((1 - δ) / (4 * t)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2))
        = (((1 - δ) ^ (-(1 : ℝ) / 2) * (1 - δ) ^ ((1 : ℝ) / 2)) *
            ∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
              Real.exp (-((1 - δ) / (4 * t)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2)) /
            (Real.sqrt Real.pi * Real.sqrt t) := by
          field_simp [hsp, hst]
      _ = (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
            Real.exp (-((1 - δ) / (4 * t)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2)) /
          (Real.sqrt Real.pi * Real.sqrt t) := by
        rw [hcancel, one_mul]

/-- **Theorem 3.2 Part 3 (Exact classical Gorin capture integral & high-`τ` limit, `s = 6`):**
1. Exact integral identity:
   `K₀^unit(T) · ∫_0^∞ 2u exp(-u³ / (6√3 τ)) du = K_Gorin(ℏ, R_vdW, μ, τ)`.
2. For any `δ < 1`, as `τ → +∞`, the discrete classical centrifugal-barrier sum using the exact
   barrier `E_b^{(6)}(ℓ) = (ℓ(ℓ + 1))^{3/2} / (6√3)` normalized by
   `K_Gorin / K₀^unit(T) = 3 · 2^{2/3} Γ(5/3) τ^{2/3}` converges to `(1 - δ)^{-2/3}`. -/
theorem gorin_classical_capture_recovery
    (ℏ R_vdw μ kBT : ℝ) (hℏ : 0 < ℏ) (hR : 0 < R_vdw) (hμ : 0 < μ) (hkBT : 0 < kBT) :
    let E_vdw : ℝ := ℏ ^ 2 / (2 * μ * R_vdw ^ 2)
    let τ : ℝ := kBT / E_vdw
    (K0Unit ℏ μ kBT *
      (∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-u ^ 3 / (6 * Real.sqrt 3 * τ))) =
      K_Gorin ℏ R_vdw μ τ) ∧
    ∀ δ : ℝ, δ < 1 →
      Tendsto (fun t : ℝ =>
        (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
          Real.exp (-((1 - δ) / (6 * Real.sqrt 3 * t)) *
            ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ ((3 : ℝ) / 2))) /
        (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) * t ^ ((2 : ℝ) / 3)))
        atTop (𝓝 ((1 - δ) ^ (-(2 : ℝ) / 3))) := by
  intro E_vdw τ
  have hEvdw_pos : 0 < E_vdw := by dsimp [E_vdw]; positivity
  have hτ_pos : 0 < τ := div_pos hkBT hEvdw_pos
  have hGamma53 : Real.Gamma ((5 : ℝ) / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
    have h := Real.Gamma_add_one (show (2 : ℝ) / 3 ≠ 0 by norm_num)
    simpa [show (2 : ℝ) / 3 + 1 = 5 / 3 by norm_num] using h
  have h6s3_pow : (6 * Real.sqrt 3) ^ ((2 : ℝ) / 3) = 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h6 : (6 * Real.sqrt 3 : ℝ) = 2 * (3 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    rw [h6, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
    have h1 : (3 : ℝ) / 2 * (2 / 3) = 1 := by norm_num
    rw [h1, Real.rpow_one]; ring
  constructor
  · have hint := radial_power_exp_integral (p := 3) (c := 1 / (6 * Real.sqrt 3 * τ))
      (by norm_num) (by positivity)
    have heq_fn : (∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-u ^ 3 / (6 * Real.sqrt 3 * τ))) =
        ∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-(1 / (6 * Real.sqrt 3 * τ)) * u ^ (3 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 2; ring
    rw [heq_fn, hint]
    have hpow : (1 / (6 * Real.sqrt 3 * τ)) ^ (-(2 : ℝ) / 3) =
        3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * τ ^ ((2 : ℝ) / 3) := by
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, one_div,
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        Real.mul_rpow (by positivity) (le_of_lt hτ_pos), h6s3_pow]
    rw [hpow]
    have hcoeff : (2 / 3 : ℝ) * (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * τ ^ ((2 : ℝ) / 3)) * Real.Gamma (2 / 3) =
        3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) * τ ^ ((2 : ℝ) / 3) := by
      rw [hGamma53]; ring
    rw [hcoeff]
    have hK0 : K0Unit ℏ μ kBT = (2 * Real.sqrt Real.pi) * (ℏ * R_vdw / μ) * τ ^ (-(1 : ℝ) / 2) := by
      have hτ_sqrt : Real.sqrt τ = R_vdw * Real.sqrt (2 * μ * kBT) / ℏ := by
        dsimp [τ, E_vdw]
        rw [div_div_eq_mul_div, mul_comm kBT,
          show 2 * μ * R_vdw ^ 2 * kBT / ℏ ^ 2 = (R_vdw ^ 2 / ℏ ^ 2) * (2 * μ * kBT) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg R_vdw),
          Real.sqrt_sq (le_of_lt hR), Real.sqrt_sq (le_of_lt hℏ)]
        ring
      have hsq_prod : Real.sqrt (2 * Real.pi / (μ * kBT)) * Real.sqrt (2 * μ * kBT) =
          2 * Real.sqrt Real.pi := by
        rw [← Real.sqrt_mul (by positivity)]
        have harg : 2 * Real.pi / (μ * kBT) * (2 * μ * kBT) = 2 ^ 2 * Real.pi := by field_simp
        rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hτ_pos),
        ← Real.sqrt_eq_rpow, hτ_sqrt]
      unfold K0Unit
      have hne1 : Real.sqrt (2 * μ * kBT) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc ℏ ^ 2 / μ * Real.sqrt (2 * Real.pi / (μ * kBT))
          = (ℏ ^ 2 / μ * (Real.sqrt (2 * Real.pi / (μ * kBT)) * Real.sqrt (2 * μ * kBT))) /
              Real.sqrt (2 * μ * kBT) := by field_simp [hne1]
        _ = (ℏ ^ 2 / μ * (2 * Real.sqrt Real.pi)) / Real.sqrt (2 * μ * kBT) := by rw [hsq_prod]
        _ = 2 * Real.sqrt Real.pi * (ℏ * R_vdw / μ) * (R_vdw * Real.sqrt (2 * μ * kBT) / ℏ)⁻¹ := by
            field_simp [hne1, hℏ.ne', hR.ne', hμ.ne']
    rw [hK0]
    unfold K_Gorin
    have hτ_exp : τ ^ (-(1 : ℝ) / 2) * τ ^ ((2 : ℝ) / 3) = τ ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hτ_pos]; congr 1; norm_num
    calc (2 * Real.sqrt Real.pi * (ℏ * R_vdw / μ) * τ ^ (-(1 : ℝ) / 2)) *
            (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) * τ ^ ((2 : ℝ) / 3))
        = 6 * Real.sqrt Real.pi * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) *
            (ℏ * R_vdw / μ) * (τ ^ (-(1 : ℝ) / 2) * τ ^ ((2 : ℝ) / 3)) := by ring
      _ = 6 * Real.sqrt Real.pi * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) *
            (ℏ * R_vdw / μ) * τ ^ ((1 : ℝ) / 6) := by rw [hτ_exp]
  · intro δ hδ1
    have h1δ : 0 < 1 - δ := by linarith
    have hbase := partial_wave_centrifugal_barrier_sum_asymptotic (p := 3) (by norm_num)
    have hG53_pos : 0 < Real.Gamma ((5 : ℝ) / 3) := Real.Gamma_pos_of_pos (by norm_num)
    have hmap : Tendsto (fun t : ℝ => (1 - δ) / (6 * Real.sqrt 3 * t)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : (fun t : ℝ => (1 - δ) / (6 * Real.sqrt 3 * t)) =
            fun t => ((1 - δ) / (6 * Real.sqrt 3)) * t⁻¹ := by ext t; ring
        rw [this]
        have ht := (tendsto_const_nhds (x := (1 - δ) / (6 * Real.sqrt 3))).mul tendsto_inv_atTop_zero
        simpa using ht
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact div_pos h1δ (mul_pos (by positivity) ht)
    have hcomp := (hbase.comp hmap).const_mul ((1 - δ) ^ (-(2 : ℝ) / 3) / Real.Gamma (5 / 3))
    have hlim : ((1 - δ) ^ (-(2 : ℝ) / 3) / Real.Gamma (5 / 3)) * ((2 / 3 : ℝ) * Real.Gamma (2 / 3)) =
        (1 - δ) ^ (-(2 : ℝ) / 3) := by
      rw [hGamma53]
      have hG23_ne : Real.Gamma ((2 : ℝ) / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      field_simp [hG23_ne]
    rw [hlim] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply]
    have hcrpow : ((1 - δ) / (6 * Real.sqrt 3 * t)) ^ ((2 : ℝ) / 3) =
        (1 - δ) ^ ((2 : ℝ) / 3) / (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3)) := by
      rw [Real.div_rpow (le_of_lt h1δ) (by positivity),
        Real.mul_rpow (by positivity) (le_of_lt ht), h6s3_pow]
    rw [hcrpow]
    have hcancel : (1 - δ) ^ (-(2 : ℝ) / 3) * (1 - δ) ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add h1δ, show -(2 : ℝ) / 3 + 2 / 3 = 0 by ring, Real.rpow_zero]
    have hden_ne : 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) * t ^ ((2 : ℝ) / 3) ≠ 0 := by
      positivity
    calc ((1 - δ) ^ (-(2 : ℝ) / 3) / Real.Gamma (5 / 3)) *
            ((1 - δ) ^ ((2 : ℝ) / 3) / (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3)) *
              ∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
                Real.exp (-((1 - δ) / (6 * Real.sqrt 3 * t)) *
                  ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ ((3 : ℝ) / 2)))
        = (((1 - δ) ^ (-(2 : ℝ) / 3) * (1 - δ) ^ ((2 : ℝ) / 3)) *
            ∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
              Real.exp (-((1 - δ) / (6 * Real.sqrt 3 * t)) *
                ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ ((3 : ℝ) / 2))) /
            (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) * t ^ ((2 : ℝ) / 3)) := by
          field_simp [hG53_pos.ne', hden_ne]
      _ = (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
            Real.exp (-((1 - δ) / (6 * Real.sqrt 3 * t)) *
              ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ ((3 : ℝ) / 2))) /
          (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) * t ^ ((2 : ℝ) / 3)) := by
        rw [hcancel, one_mul]

/-! ### 5. Born-Subleading Split for `K_ℓ^{(s),tot}` (`1 ≤ ℓ < s - 3/2`, Theorem 3.2 Part 2) -/

/-- **Theorem 3.2 Part 2 / Step 3 (Young--Born total-rate split for `1 ≤ ℓ < s - 3/2`):**
1. For any `S, S_u : ℂ` and any `ε > 0`,
   `‖S - 1‖² ≤ (1 + ε) ‖S - S_u‖² + (1 + ε⁻¹) ‖S_u - 1‖²`.
2. For any `s > 2` and `ℓ ≥ 1` with `(ℓ : ℝ) < s - 3/2`, choosing
   `δ = min(s - 3/2 - ℓ, ℓ + 3/2) / 2 > 0` and `ε(τ) = τ^δ`, both `ε(τ) → 0` and the
   normalized Born elastic background ratios
   `ε(τ)⁻¹ τ^{s - 2} / τ^{ℓ - 1/2} → 0` and `ε(τ)⁻¹ τ^{2ℓ + 1} / τ^{ℓ - 1/2} → 0` as `τ → 0⁺`. -/
theorem powerLaw_born_total_split (s : ℝ) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓs : (ℓ : ℝ) < s - 3 / 2) :
    (∀ S S_u : ℂ, ∀ ε : ℝ, 0 < ε →
      ‖S - 1‖ ^ 2 ≤ (1 + ε) * ‖S - S_u‖ ^ 2 + (1 + ε⁻¹) * ‖S_u - 1‖ ^ 2) ∧
    let δ : ℝ := min (s - 3 / 2 - (ℓ : ℝ)) ((ℓ : ℝ) + 3 / 2) / 2
    0 < δ ∧
    Tendsto (fun τ : ℝ => τ ^ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun τ : ℝ => (τ ^ δ)⁻¹ * τ ^ (s - 2) / τ ^ ((ℓ : ℝ) - 1 / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun τ : ℝ => (τ ^ δ)⁻¹ * (τ ^ (2 * (ℓ : ℝ) + 1) * (Real.log τ) ^ 2) / τ ^ ((ℓ : ℝ) - 1 / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  constructor
  · intro S S_u ε hε
    have htri : ‖S - 1‖ ≤ ‖S - S_u‖ + ‖S_u - 1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (S - S_u) (S_u - 1)
    have hsq : ‖S - 1‖ ^ 2 ≤ (‖S - S_u‖ + ‖S_u - 1‖) ^ 2 := by
      nlinarith [norm_nonneg (S - 1), norm_nonneg (S - S_u), norm_nonneg (S_u - 1)]
    have hcross : 2 * ‖S - S_u‖ * ‖S_u - 1‖ ≤ ε * ‖S - S_u‖ ^ 2 + ε⁻¹ * ‖S_u - 1‖ ^ 2 := by
      have h0 : 0 ≤ (Real.sqrt ε * ‖S - S_u‖ - (Real.sqrt ε)⁻¹ * ‖S_u - 1‖) ^ 2 := sq_nonneg _
      have hsq_e : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
      have hsq_inv : ((Real.sqrt ε)⁻¹) ^ 2 = ε⁻¹ := by rw [inv_pow, hsq_e]
      have hprod : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne'
      nlinarith [h0, hsq_e, hsq_inv, hprod]
    nlinarith
  · intro δ
    have hℓ_pos : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      have h1 : 0 < s - 3 / 2 - (ℓ : ℝ) := by linarith
      have h2 : 0 < (ℓ : ℝ) + 3 / 2 := by linarith
      linarith [lt_min h1 h2]
    have htend_pos : ∀ α : ℝ, 0 < α → Tendsto (fun τ : ℝ => τ ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro α hα
      have ht : Tendsto (fun τ : ℝ => τ ^ α) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ α)) :=
        ((Real.continuous_rpow_const (le_of_lt hα)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      rwa [Real.zero_rpow hα.ne'] at ht
    refine ⟨hδ_pos, htend_pos δ hδ_pos, ?_, ?_⟩
    · have hexp1 : 0 < s - 3 / 2 - (ℓ : ℝ) - δ := by
        dsimp [δ]
        have hm := min_le_left (s - 3 / 2 - (ℓ : ℝ)) ((ℓ : ℝ) + 3 / 2)
        linarith
      refine (htend_pos _ hexp1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [← Real.rpow_neg (le_of_lt hτ), ← Real.rpow_add hτ, ← Real.rpow_sub hτ]
      congr 1; ring
    · have hexp2 : 0 < (ℓ : ℝ) + 3 / 2 - δ := by
        dsimp [δ]
        have hm := min_le_right (s - 3 / 2 - (ℓ : ℝ)) ((ℓ : ℝ) + 3 / 2)
        linarith
      have hhalf : 0 < ((ℓ : ℝ) + 3 / 2 - δ) / 2 := by linarith
      -- `τ^{α/2} log τ → 0` as `τ → 0⁺` via elementary `log u ≤ u` with `u = τ^{-α/4}`:
      have hlog_half : Tendsto (fun τ : ℝ => τ ^ (((ℓ : ℝ) + 3 / 2 - δ) / 2) * Real.log τ)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        set α : ℝ := ((ℓ : ℝ) + 3 / 2 - δ) / 2
        have hα2 : 0 < α / 2 := by positivity
        have hupper : Tendsto (fun τ : ℝ => (2 / α) * τ ^ (α / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := 2 / α)).mul (htend_pos (α / 2) hα2)
        have hlower : Tendsto (fun τ : ℝ => -((2 / α) * τ ^ (α / 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using hupper.neg
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ
          have hτ_pos : 0 < τ := hτ.1
          have hlog_le : Real.log (τ ^ (-(α / 2))) ≤ τ ^ (-(α / 2)) :=
            le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hτ_pos _)) (by linarith)
          rw [Real.log_rpow hτ_pos] at hlog_le
          have hmul : -(τ ^ α * Real.log τ) ≤ (2 / α) * τ ^ (α / 2) := by
            have h1 : -Real.log τ ≤ (2 / α) * τ ^ (-(α / 2)) := by
              have hne : α / 2 ≠ 0 := hα2.ne'
              have := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 2 / α)
              have hcoef : (2 / α) * (-(α / 2) * Real.log τ) = -Real.log τ := by field_simp [hne]
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.rpow_pos_of_pos hτ_pos α))
            have hpow : τ ^ α * ((2 / α) * τ ^ (-(α / 2))) = (2 / α) * τ ^ (α / 2) := by
              rw [mul_left_comm, ← Real.rpow_add hτ_pos]; congr 2; ring
            linarith
          linarith
        · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ
          have h1 : Real.log τ ≤ 0 := Real.log_nonpos (le_of_lt hτ.1) (le_of_lt hτ.2)
          have h2 : τ ^ α * Real.log τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
            (le_of_lt (Real.rpow_pos_of_pos hτ.1 α)) h1
          have h3 : 0 ≤ (2 / α) * τ ^ (α / 2) :=
            mul_nonneg (div_nonneg (by norm_num) (le_of_lt hhalf))
              (le_of_lt (Real.rpow_pos_of_pos hτ.1 _))
          linarith
      have hsq : Tendsto (fun τ : ℝ => (τ ^ (((ℓ : ℝ) + 3 / 2 - δ) / 2) * Real.log τ) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ 2)) := hlog_half.pow 2
      rw [zero_pow (by norm_num : 2 ≠ 0)] at hsq
      refine hsq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ_pos : 0 < τ := hτ
      have hpow_eq : τ ^ ((((ℓ : ℝ) + 3 / 2 - δ) / 2) * ((2 : ℕ) : ℝ)) =
          τ ^ (-δ) * (τ ^ (2 * (ℓ : ℝ) + 1) / τ ^ ((ℓ : ℝ) - 1 / 2)) := by
        rw [← Real.rpow_sub hτ_pos, ← Real.rpow_add hτ_pos]
        congr 1; push_cast; ring
      rw [mul_pow, ← Real.rpow_natCast (τ ^ _) 2, ← Real.rpow_mul (le_of_lt hτ_pos), hpow_eq,
        Real.rpow_neg (le_of_lt hτ_pos)]
      ring

/-! ### 6. Zero-Loss Orientation-Averaged Non-Spherical Thermal Law (Theorem 4.1 Part 2) -/

/-- **Theorem 4.1 Part 2 (Zero-loss orientation-averaged thermal gas law):**
For any finite mode set `ι` (in particular `m ∈ {-ℓ, …, ℓ}` of cardinality `2ℓ + 1`), if each
individual angular mode `m : ι` satisfies `0 ≤ a m E ≤ 1` and the causal constraint
`∫_0^∞ phi(E) (1 - √(1 - a m E)) dE ≤ B`, then the orientation-averaged absorption
`a_avg(E) = (1/|ι|) ∑_m a m E` obeys the **identical** water-filling dual upper bound
`∫_0^∞ β e^{-β E} a_avg(E) dE ≤ λ B + ∫_0^∞ wfIntegrandInelastic β E (λ phi(E)) dE`
with zero constant loss. -/
theorem nonspherical_zero_loss_orientation_avg_thermal
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (β B lam : ℝ) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (a : ι → ℝ → ℝ) (phi : ℝ → ℝ)
    (ha0 : ∀ m E, 0 < E → 0 ≤ a m E)
    (ha1 : ∀ m E, 0 < E → a m E ≤ 1)
    (hphi : ∀ E, 0 < E → 0 ≤ phi E)
    (hInt_mode : ∀ m, IntegrableOn (fun E => phi E * (1 - Real.sqrt (1 - a m E)))
      (Ioi (0 : ℝ)) volume)
    (hCausal_mode : ∀ m, (∫ E in Ioi (0 : ℝ), phi E * (1 - Real.sqrt (1 - a m E))) ≤ B)
    (hInt_obj : IntegrableOn (fun E =>
      thermalWeight β E * ((∑ m : ι, a m E) / (Fintype.card ι : ℝ))) (Ioi (0 : ℝ)) volume)
    (hInt_con : IntegrableOn (fun E =>
      phi E * (1 - Real.sqrt (1 - (∑ m : ι, a m E) / (Fintype.card ι : ℝ)))) (Ioi (0 : ℝ)) volume)
    (hInt_wf : IntegrableOn (fun E => wfIntegrandInelastic β E (lam * phi E))
      (Ioi (0 : ℝ)) volume) :
    (∫ E in Ioi (0 : ℝ), thermalWeight β E * ((∑ m : ι, a m E) / (Fintype.card ι : ℝ))) ≤
      lam * B + ∫ E in Ioi (0 : ℝ), wfIntegrandInelastic β E (lam * phi E) := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let a_avg : ℝ → ℝ := fun E => (∑ m : ι, a m E) / n
  let s_avg : ℝ → ℝ := fun E => Real.sqrt (1 - a_avg E)
  have ha_avg_bounds : ∀ E, 0 < E → 0 ≤ a_avg E ∧ a_avg E ≤ 1 := by
    intro E hE
    dsimp [a_avg]
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun m _ => ha0 m E hE)) (le_of_lt hn_pos)
    · rw [div_le_one hn_pos]
      calc ∑ m : ι, a m E ≤ ∑ _m : ι, (1 : ℝ) := Finset.sum_le_sum (fun m _ => ha1 m E hE)
        _ = n := by simp [n]
  have hs0 : ∀ E, 0 < E → 0 ≤ s_avg E := fun E _ => Real.sqrt_nonneg _
  have hs1 : ∀ E, 0 < E → s_avg E ≤ 1 := fun E hE => by
    dsimp [s_avg]
    rw [Real.sqrt_le_one]
    linarith [(ha_avg_bounds E hE).1]
  have h1_sub_sq : ∀ E, 0 < E → 1 - (s_avg E) ^ 2 = a_avg E := fun E hE => by
    dsimp [s_avg]
    rw [Real.sq_sqrt (by linarith [(ha_avg_bounds E hE).2])]
    ring
  -- Mode-averaged causal constraint via Jensen (`jensen_one_sub_sqrt`):
  have hCausal_avg : (∫ E in Ioi (0 : ℝ), phi E * (1 - s_avg E)) ≤ B := by
    have hsum_int : ∀ (s : Finset ι),
        IntegrableOn (fun E => ∑ m ∈ s, phi E * (1 - Real.sqrt (1 - a m E))) (Ioi (0 : ℝ)) volume ∧
        (∫ E in Ioi (0 : ℝ), ∑ m ∈ s, phi E * (1 - Real.sqrt (1 - a m E))) =
          ∑ m ∈ s, ∫ E in Ioi (0 : ℝ), phi E * (1 - Real.sqrt (1 - a m E)) := by
      intro s
      classical
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro m s hm ih
        have h1 : (fun E => ∑ k ∈ insert m s, phi E * (1 - Real.sqrt (1 - a k E))) =
            fun E => phi E * (1 - Real.sqrt (1 - a m E)) +
              ∑ k ∈ s, phi E * (1 - Real.sqrt (1 - a k E)) := by
          ext E; exact Finset.sum_insert hm
        rw [h1]
        refine ⟨(hInt_mode m).add ih.1, ?_⟩
        rw [integral_add (hInt_mode m) ih.1, Finset.sum_insert hm, ih.2]
    have hInt_avg_rhs : IntegrableOn (fun E =>
        (∑ m : ι, phi E * (1 - Real.sqrt (1 - a m E))) / n) (Ioi (0 : ℝ)) volume :=
      (hsum_int Finset.univ).1.div_const n
    have hpt : ∀ E ∈ Ioi (0 : ℝ),
        phi E * (1 - s_avg E) ≤ (∑ m : ι, phi E * (1 - Real.sqrt (1 - a m E))) / n := by
      intro E hE
      have hj := jensen_one_sub_sqrt (fun m => a m E) (fun m => ha0 m E hE) (fun m => ha1 m E hE)
      have hmul := mul_le_mul_of_nonneg_left hj (hphi E hE)
      calc phi E * (1 - s_avg E)
          ≤ phi E * ((∑ m : ι, (1 - Real.sqrt (1 - a m E))) / n) := hmul
        _ = (∑ m : ι, phi E * (1 - Real.sqrt (1 - a m E))) / n := by
            rw [mul_div_assoc', Finset.mul_sum]
    calc (∫ E in Ioi (0 : ℝ), phi E * (1 - s_avg E))
        ≤ ∫ E in Ioi (0 : ℝ), (∑ m : ι, phi E * (1 - Real.sqrt (1 - a m E))) / n :=
          setIntegral_mono_on hInt_con hInt_avg_rhs measurableSet_Ioi hpt
      _ = (∫ E in Ioi (0 : ℝ), ∑ m : ι, phi E * (1 - Real.sqrt (1 - a m E))) / n :=
          integral_div n _
      _ = (∑ m : ι, ∫ E in Ioi (0 : ℝ), phi E * (1 - Real.sqrt (1 - a m E))) / n := by
          rw [(hsum_int Finset.univ).2]
      _ ≤ (∑ _m : ι, B) / n :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun m _ => hCausal_mode m)) (le_of_lt hn_pos)
      _ = B := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_div_cancel_left₀ B hn_pos.ne'
  have hInt_obj' : IntegrableOn (fun E => thermalWeight β E * (1 - (s_avg E) ^ 2))
      (Ioi (0 : ℝ)) volume :=
    hInt_obj.congr_fun (fun E hE => by rw [h1_sub_sq E hE]) measurableSet_Ioi
  have hwf := finiteRange_water_filling_dual β B lam hβ hlam s_avg phi hs0 hs1 hphi
    hInt_obj' hInt_con hInt_wf hCausal_avg
  have heq_int : (∫ E in Ioi (0 : ℝ), thermalWeight β E * a_avg E) =
      ∫ E in Ioi (0 : ℝ), thermalWeight β E * (1 - (s_avg E) ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun E hE => by rw [h1_sub_sq E hE])
  simpa only [a_avg, n] using heq_int.trans_le hwf

end QuantumScattering

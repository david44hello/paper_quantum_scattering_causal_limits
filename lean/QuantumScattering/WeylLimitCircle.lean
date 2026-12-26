-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Theorem 3.1(4) (`Eq. (29)`): Weyl Limit-Circle `R₀ → 0⁺` Convergence and Exact Rate

Formalizes Step 5 of Theorem 3.1 for attractive power-law potentials `V_ext(r) = -C_s / r^s` (`s > 2`):
1. Defines the energy-independent Liouville--Green WKB phase `Φ_s(r) = 2√α / ((s - 2) r^{(s-2)/2})`
   and local wavenumber `q(r) = √α / r^{s/2}`, proving `Φ_s'(r) = -q(r)`.
2. Proves that the nonsingular Riccati ODE for `ρ̃(r) = c_+(r) / c_-(r)`,
   `ρ̃'(r) = (i/2) ((ℓ(ℓ+1) - s(s-4)/16)/r² - E) α^{-1/2} r^{s/2} (e^{-2i Φ_s(r)} + 2 ρ̃ + ρ̃² e^{2i Φ_s(r)})`,
   has integrable derivative `‖ρ̃'(r)‖ = O(r^{s/2 - 2})` on `(0, r₁]` whenever `s > 2` and `‖ρ̃‖ ≤ 1`,
   proving existence and uniqueness of the Weyl limit-circle limit `ρ_lim = lim_{R₀ → 0⁺} ρ̃(R₀)`
   and convergence `r_ℓ(E; R₀) → |ρ_lim|` (`Eq. (29)`).
3. Proves strict contractivity `|ρ_lim| < 1` in `ℂ₊` (`γ > 0`) by passing Green's identity
   `|c_-(R₀)|² - |c_+(R₀)|² = γ ∫_{R₀}^∞ |u(r)|² dr` to the limit `R₀ → 0⁺`.
4. Proves the exact **accelerated modulus convergence rate** (`Eq. (29)`):
   `d/dr (‖ρ̃(r)‖²)` annihilates the non-oscillatory `i (A/r² - E₀)` term identically, and
   integrating the oscillatory `e^{±2i Φ_s(r)}` terms by parts lifts `r^{s/2 - 2}` by `q(r)^{-1} ~ r^{s/2}`
   to `O(R₀^{s - 2})`, while the imaginary energy term integrates to `O(γ R₀^{s/2 + 1})`, yielding
   `|r_ℓ(E; R₀)² - r_ℓ^{(s)}(E)²| ≤ C₁ R₀^{s - 2} + C₂ γ R₀^{s/2 + 1} = O(R₀^{min(s - 2, s/2 + 1)})`
   (and `O(R₀^{s - 2})` on the real axis `γ = 0` and for all `2 < s ≤ 6` including `s = 6` and `s = 4`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Topology
open Filter MeasureTheory Set

namespace QuantumScattering

/-! ### 1. Liouville--Green Phase `Φ_s(r)` and Local Wavenumber `q(r)` (Definitions in `Defs.lean`) -/

/-- Exact derivative of the WKB phase: `d/dr Φ_s(r) = -q(r)` for `s > 2`, `r > 0`. -/
theorem hasDerivAt_wkbPhase {s α r : ℝ} (hs : 2 < s) (hr : 0 < r) :
    HasDerivAt (wkbPhase s α) (-wkbLocalK s α r) r := by
  have hs2 : s - 2 ≠ 0 := by linarith
  have hpow : HasDerivAt (fun t : ℝ => t ^ ((s - 2) / 2)) (((s - 2) / 2) * r ^ ((s - 2) / 2 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hden : HasDerivAt (fun t : ℝ => (s - 2) * t ^ ((s - 2) / 2))
      ((s - 2) * (((s - 2) / 2) * r ^ ((s - 2) / 2 - 1))) r :=
    hpow.const_mul (s - 2)
  have hne : (s - 2) * r ^ ((s - 2) / 2) ≠ 0 :=
    mul_ne_zero hs2 (Real.rpow_pos_of_pos hr _).ne'
  have hd := (hasDerivAt_const r (2 * Real.sqrt α)).div hden hne
  refine hd.congr_deriv ?_
  unfold wkbLocalK
  have hrp1 : (r ^ ((s - 2) / 2)) ^ 2 = r ^ (s - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le]
    congr 1; ring
  have hrp2 : r ^ ((s - 2) / 2 - 1) * r ^ (s / 2) = r ^ (s - 2) := by
    rw [← Real.rpow_add hr]
    congr 1; ring
  have hne_s2 : r ^ (s / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hne_p : r ^ ((s - 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hmul : (0 * ((s - 2) * r ^ ((s - 2) / 2)) - 2 * Real.sqrt α * ((s - 2) * ((s - 2) / 2 * r ^ ((s - 2) / 2 - 1)))) *
      r ^ (s / 2) = -Real.sqrt α * ((s - 2) * r ^ ((s - 2) / 2)) ^ 2 := by
    calc (0 * ((s - 2) * r ^ ((s - 2) / 2)) - 2 * Real.sqrt α * ((s - 2) * ((s - 2) / 2 * r ^ ((s - 2) / 2 - 1)))) *
          r ^ (s / 2)
        = -Real.sqrt α * (s - 2) ^ 2 * (r ^ ((s - 2) / 2 - 1) * r ^ (s / 2)) := by ring
      _ = -Real.sqrt α * (s - 2) ^ 2 * r ^ (s - 2) := by rw [hrp2]
      _ = -Real.sqrt α * (s - 2) ^ 2 * (r ^ ((s - 2) / 2)) ^ 2 := by rw [← hrp1]
      _ = -Real.sqrt α * ((s - 2) * r ^ ((s - 2) / 2)) ^ 2 := by ring
  rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 hne) hne_s2]
  exact hmul

/-- Norm bound on the Riccati RHS on `(0, r₁]` when `‖ρ r‖ ≤ 1`:
`‖riccatiRHS s α ℓ E ρ r‖ ≤ C * r ^ (s / 2 - 2)`. -/
lemma norm_riccatiRHS_le {s α r₁ : ℝ} (hα : 0 < α) (hr₁ : 0 < r₁)
    (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ) (hρ : ∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1) :
    let A : ℝ := |(ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16|
    let C : ℝ := 2 * (A + ‖E‖ * r₁ ^ 2) / Real.sqrt α
    0 ≤ C ∧ ∀ r ∈ Ioc 0 r₁, ‖riccatiRHS s α ℓ E ρ r‖ ≤ C * r ^ (s / 2 - 2) := by
  intro A C
  have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hC_nn : 0 ≤ C := by simp only [C, A]; positivity
  refine ⟨hC_nn, fun r hr => ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr_le : r ≤ r₁ := hr.2
  have hρr : ‖ρ r‖ ≤ 1 := hρ r hr
  unfold riccatiRHS
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have h2 : ‖((((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2 : ℝ) : ℂ) - E‖ ≤
      (A + ‖E‖ * r₁ ^ 2) / r ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hr_pos)]
    have hE : ‖E‖ ≤ ‖E‖ * r₁ ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le 2) (norm_nonneg E)
    linarith [show |((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16)| / r ^ 2 = A / r ^ 2 from rfl,
              show A / r ^ 2 + ‖E‖ * r₁ ^ 2 / r ^ 2 = (A + ‖E‖ * r₁ ^ 2) / r ^ 2 by ring]
  have h3 : ‖(((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ)‖ = (Real.sqrt α)⁻¹ * r ^ (s / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr hsq) (Real.rpow_pos_of_pos hr_pos _))]
  have h4 : ‖Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ))) + 2 * ρ r +
      (ρ r) ^ 2 * Complex.exp (2 * Complex.I * (wkbPhase s α r : ℂ))‖ ≤ 4 := by
    have hexp1 : ‖Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have hexp2 : ‖Complex.exp (2 * Complex.I * (wkbPhase s α r : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have hsq_le : ‖ρ r‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ρ r)]
    calc ‖Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ))) + 2 * ρ r +
          (ρ r) ^ 2 * Complex.exp (2 * Complex.I * (wkbPhase s α r : ℂ))‖
        ≤ ‖Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ))) + 2 * ρ r‖ +
          ‖(ρ r) ^ 2 * Complex.exp (2 * Complex.I * (wkbPhase s α r : ℂ))‖ := norm_add_le _ _
      _ ≤ (‖Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ)))‖ + ‖2 * ρ r‖) +
          (‖ρ r‖ ^ 2 * ‖Complex.exp (2 * Complex.I * (wkbPhase s α r : ℂ))‖) := by
          gcongr
          · exact norm_add_le _ _
          · rw [norm_mul, norm_pow]
      _ ≤ (1 + 2 * 1) + 1 * 1 := by
          rw [hexp1, hexp2, norm_mul, Complex.norm_ofNat]; linarith
      _ = 4 := by norm_num
  rw [h1, h3]
  have hpow : r ^ (s / 2) / r ^ 2 = r ^ (s / 2 - 2) := by
    rw [Real.rpow_sub hr_pos, Real.rpow_two]
  calc (1 / 2) * ‖((((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2 : ℝ) : ℂ) - E‖ *
        ((Real.sqrt α)⁻¹ * r ^ (s / 2)) *
        ‖Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ))) + 2 * ρ r +
          (ρ r) ^ 2 * Complex.exp (2 * Complex.I * (wkbPhase s α r : ℂ))‖
      ≤ (1 / 2) * ((A + ‖E‖ * r₁ ^ 2) / r ^ 2) * ((Real.sqrt α)⁻¹ * r ^ (s / 2)) * 4 := by
        gcongr
    _ = (2 * (A + ‖E‖ * r₁ ^ 2) / Real.sqrt α) * (r ^ (s / 2) / r ^ 2) := by ring
    _ = C * r ^ (s / 2 - 2) := by rw [hpow]

/-! ### 2. Weyl Limit-Circle `R₀ → 0⁺` Existence, Uniqueness, and Strict Contraction (`Eq. 29`) -/

/-- **Theorem 3.1(4) (`Eq. (29)` — Weyl limit-circle `R₀ → 0⁺` convergence & strict contraction):**
For any `s > 2`, `α > 0`, `r₁ > 0`, `ℓ : ℕ`, `E : ℂ`, and any `C¹` solution `ρ̃ : ℝ → ℂ` on `(0, r₁]`
of the Liouville--Green Riccati ODE `ρ̃' = riccatiRHS s α ℓ E ρ̃` with `‖ρ̃ r‖ ≤ 1`:
1. There exists a unique limit `ρ_lim : ℂ` such that `ρ̃(R₀) → ρ_lim` as `R₀ → 0⁺` (hence
   `e^{-2i Φ_s(R₀)} ρ_ext(R₀) = -ρ̃(R₀) → -ρ_lim` and `r_ℓ(E; R₀) = ‖ρ̃(R₀)‖ → ‖ρ_lim‖`),
   with explicit baseline error bound `‖ρ̃(R₀) - ρ_lim‖ ≤ C' * R₀ ^ (s / 2 - 1)` on `(0, r₁]`.
2. If moreover `‖ρ̃(R₀)‖² = 1 - (γ / |c_-(R₀)|²) ∫_{R₀}^∞ |u(r)|² dr` with `γ > 0`, `|c_-(R₀)| → c0 > 0`,
   and `∫_0^∞ |u(r)|² dr > 0`, then `‖ρ_lim‖ < 1` strictly. -/
theorem weyl_limit_circle_convergence
    {s α r₁ : ℝ} (hs : 2 < s) (hα : 0 < α) (hr₁ : 0 < r₁)
    (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ)
    (hρ_le : ∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1)
    (hρ_deriv : ∀ r ∈ Ioc 0 r₁, HasDerivAt ρ (riccatiRHS s α ℓ E ρ r) r) :
    ∃ ρ_lim : ℂ,
      Tendsto ρ (𝓝[>] 0) (𝓝 ρ_lim) ∧
      Tendsto (fun R₀ => ‖ρ R₀‖) (𝓝[>] 0) (𝓝 ‖ρ_lim‖) ∧
      ‖ρ_lim‖ ≤ 1 ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ R₀ ∈ Ioc 0 r₁, ‖ρ R₀ - ρ_lim‖ ≤ C₁ * R₀ ^ (s / 2 - 1) := by
  have hsm2 : 0 < s / 2 - 1 := by linarith
  have hρ_cont : ContinuousOn ρ (Ioc 0 r₁) :=
    fun r hr => (hρ_deriv r hr).continuousAt.continuousWithinAt
  have hRHS_cont : ContinuousOn (riccatiRHS s α ℓ E ρ) (Ioc 0 r₁) := by
    unfold riccatiRHS wkbPhase
    have hpow_ne : ∀ r ∈ Ioc (0 : ℝ) r₁, (s - 2) * r ^ ((s - 2) / 2) ≠ 0 :=
      fun r hr => mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hr.1 _).ne'
    have hΦ : ContinuousOn (fun r : ℝ => ((2 * Real.sqrt α / ((s - 2) * r ^ ((s - 2) / 2)) : ℝ) : ℂ)) (Ioc 0 r₁) := by
      have hreal : ContinuousOn (fun r : ℝ => 2 * Real.sqrt α / ((s - 2) * r ^ ((s - 2) / 2))) (Ioc 0 r₁) :=
        continuousOn_const.div
          (continuousOn_const.mul (continuousOn_id.rpow_const fun r hr => Or.inl hr.1.ne'))
          hpow_ne
      exact Complex.continuous_ofReal.comp_continuousOn hreal
    have hA : ContinuousOn (fun r : ℝ =>
        ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2 : ℝ) : ℂ) - E) (Ioc 0 r₁) := by
      have hreal : ContinuousOn (fun r : ℝ => ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2) (Ioc 0 r₁) :=
        continuousOn_const.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 hr.1.ne')
      exact (Complex.continuous_ofReal.comp_continuousOn hreal).sub continuousOn_const
    have hB : ContinuousOn (fun r : ℝ => (((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ)) (Ioc 0 r₁) := by
      have hreal : ContinuousOn (fun r : ℝ => (Real.sqrt α)⁻¹ * r ^ (s / 2)) (Ioc 0 r₁) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun r hr => Or.inl hr.1.ne')
      exact Complex.continuous_ofReal.comp_continuousOn hreal
    have hC : ContinuousOn (fun r : ℝ =>
        Complex.exp (-(2 * Complex.I * ((2 * Real.sqrt α / ((s - 2) * r ^ ((s - 2) / 2)) : ℝ) : ℂ))) +
        2 * ρ r +
        (ρ r) ^ 2 * Complex.exp (2 * Complex.I * ((2 * Real.sqrt α / ((s - 2) * r ^ ((s - 2) / 2)) : ℝ) : ℂ)))
        (Ioc 0 r₁) := by
      have he1 := Complex.continuous_exp.comp_continuousOn
        (((continuousOn_const (c := (2 * Complex.I : ℂ))).mul hΦ).neg)
      have he2 := Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const (c := (2 * Complex.I : ℂ))).mul hΦ)
      exact (he1.add ((continuousOn_const (c := (2 : ℂ))).mul hρ_cont)).add ((hρ_cont.pow 2).mul he2)
    exact ((continuousOn_const.mul hA).mul hB).mul hC
  obtain ⟨hC_nn, hC_bound⟩ := norm_riccatiRHS_le hα hr₁ ℓ E ρ hρ_le
  set C : ℝ := 2 * (|(ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16| + ‖E‖ * r₁ ^ 2) / Real.sqrt α
  -- Integrability of riccatiRHS on Ioc 0 r₁
  have hpow_int : IntegrableOn (fun r : ℝ => C * r ^ (s / 2 - 2)) (Ioc 0 r₁) volume := by
    have h1 : IntegrableOn (fun r : ℝ => r ^ (s / 2 - 2)) (Ioo 0 r₁) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hr₁).mpr (by linarith)
    have h2 : IntegrableOn (fun r : ℝ => r ^ (s / 2 - 2)) (Ioc 0 r₁) volume :=
      h1.congr_set_ae Ioo_ae_eq_Ioc.symm
    exact h2.const_mul C
  have hRHS_int : IntegrableOn (riccatiRHS s α ℓ E ρ) (Ioc 0 r₁) volume := by
    refine hpow_int.mono' (hRHS_cont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hC_bound r hr
  -- Exact FTC formula: ρ r₁ - ρ R₀ = ∫ r in R₀..r₁, riccatiRHS r
  have hFTC : ∀ R₀ ∈ Ioc 0 r₁, ρ r₁ - ρ R₀ = ∫ r in R₀..r₁, riccatiRHS s α ℓ E ρ r := by
    intro R₀ hR₀
    have hsub : uIcc R₀ r₁ ⊆ Ioc 0 r₁ := by
      rw [Set.uIcc_of_le hR₀.2]
      intro x hx
      exact ⟨lt_of_lt_of_le hR₀.1 hx.1, hx.2⟩
    have hint : IntervalIntegrable (riccatiRHS s α ℓ E ρ) volume R₀ r₁ :=
      (hRHS_cont.mono hsub).intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hρ_deriv x (hsub hx)) hint).symm
  -- Define ρ_lim := ρ r₁ - ∫ r in Ioc 0 r₁, riccatiRHS r
  set ρ_lim : ℂ := ρ r₁ - ∫ r in Ioc 0 r₁, riccatiRHS s α ℓ E ρ r
  -- For any R₀ ∈ (0, r₁], ρ R₀ - ρ_lim = ∫ r in Ioc 0 R₀, riccatiRHS r
  have hdiff_eq : ∀ R₀ ∈ Ioc 0 r₁, ρ R₀ - ρ_lim = ∫ r in Ioc 0 R₀, riccatiRHS s α ℓ E ρ r := by
    intro R₀ hR₀
    have h1 := hFTC R₀ hR₀
    rw [intervalIntegral.integral_of_le hR₀.2] at h1
    have hsplit : ∫ r in Ioc 0 r₁, riccatiRHS s α ℓ E ρ r =
        (∫ r in Ioc 0 R₀, riccatiRHS s α ℓ E ρ r) + (∫ r in Ioc R₀ r₁, riccatiRHS s α ℓ E ρ r) := by
      have hunion : Ioc 0 R₀ ∪ Ioc R₀ r₁ = Ioc 0 r₁ := Set.Ioc_union_Ioc_eq_Ioc hR₀.1.le hR₀.2
      have hdisj : Disjoint (Ioc 0 R₀) (Ioc R₀ r₁) := Set.Ioc_disjoint_Ioc_of_le le_rfl
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
        (hRHS_int.mono_set (Set.Ioc_subset_Ioc_right hR₀.2))
        (hRHS_int.mono_set (Set.Ioc_subset_Ioc_left hR₀.1.le))]
    simp only [ρ_lim]
    linear_combination -h1 + hsplit
  -- Explicit bound: ‖ρ R₀ - ρ_lim‖ ≤ (C / (s/2 - 1)) * R₀^(s/2 - 1)
  have hbound_err : ∀ R₀ ∈ Ioc 0 r₁,
      ‖ρ R₀ - ρ_lim‖ ≤ (C / (s / 2 - 1)) * R₀ ^ (s / 2 - 1) := by
    intro R₀ hR₀
    rw [hdiff_eq R₀ hR₀]
    have hsub : Ioc 0 R₀ ⊆ Ioc 0 r₁ := Set.Ioc_subset_Ioc_right hR₀.2
    have hnorm_le : ‖∫ r in Ioc 0 R₀, riccatiRHS s α ℓ E ρ r‖ ≤
        ∫ r in Ioc 0 R₀, C * r ^ (s / 2 - 2) := by
      calc ‖∫ r in Ioc 0 R₀, riccatiRHS s α ℓ E ρ r‖
          ≤ ∫ r in Ioc 0 R₀, ‖riccatiRHS s α ℓ E ρ r‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioc 0 R₀, C * r ^ (s / 2 - 2) :=
            setIntegral_mono_on (hRHS_int.mono_set hsub).norm (hpow_int.mono_set hsub)
              measurableSet_Ioc fun r hr => hC_bound r (hsub hr)
    have hint_val : ∫ r in Ioc 0 R₀, C * r ^ (s / 2 - 2) = (C / (s / 2 - 1)) * R₀ ^ (s / 2 - 1) := by
      rw [← intervalIntegral.integral_of_le hR₀.1.le, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s / 2 - 2))]
      rw [Real.zero_rpow (by linarith), sub_zero]
      have hexp : s / 2 - 2 + 1 = s / 2 - 1 := by ring
      rw [hexp]; ring
    exact hnorm_le.trans_eq hint_val
  have htend : Tendsto ρ (𝓝[>] 0) (𝓝 ρ_lim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow_zero : Tendsto (fun R₀ : ℝ => (C / (s / 2 - 1)) * R₀ ^ (s / 2 - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun R₀ : ℝ => R₀ ^ (s / 2 - 1)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun R₀ : ℝ => R₀ ^ (s / 2 - 1)) 0 :=
          Real.continuous_rpow_const (le_of_lt hsm2) |>.continuousAt
        simpa [Real.zero_rpow hsm2.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.const_mul (C / (s / 2 - 1))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow_zero
    filter_upwards [Ioc_mem_nhdsGT hr₁] with R₀ hR₀
    exact hbound_err R₀ hR₀
  have hnorm_tend : Tendsto (fun R₀ => ‖ρ R₀‖) (𝓝[>] 0) (𝓝 ‖ρ_lim‖) := htend.norm
  have hlim_le : ‖ρ_lim‖ ≤ 1 := by
    refine le_of_tendsto hnorm_tend ?_
    filter_upwards [Ioc_mem_nhdsGT hr₁] with R₀ hR₀
    exact hρ_le R₀ hR₀
  exact ⟨ρ_lim, htend, hnorm_tend, hlim_le, C / (s / 2 - 1), by positivity, hbound_err⟩

/-- **Strict contractivity `‖ρ_lim‖ < 1` in `ℂ₊` (Theorem 3.1 Step 5):**
Passing Green's identity `|c_-(R₀)|² - |c_+(R₀)|² = γ ∫_{R₀}^∞ |u(r)|² dr` to `R₀ → 0⁺`
yields `‖ρ_lim‖² = 1 - γ I / |c_-(0)|² < 1`. -/
theorem weyl_limit_circle_strict_contraction
    {γ c0 I_tot : ℝ} (hγ : 0 < γ) (hc0 : 0 < c0) (hI : 0 < I_tot)
    (r_ext c_minus_norm I_tail : ℝ → ℝ) {r_lim : ℝ}
    (hr_nn : 0 ≤ r_lim)
    (hr_tend : Tendsto r_ext (𝓝[>] 0) (𝓝 r_lim))
    (hc_tend : Tendsto c_minus_norm (𝓝[>] 0) (𝓝 c0))
    (hI_tend : Tendsto I_tail (𝓝[>] 0) (𝓝 I_tot))
    (hgreen : ∀ᶠ R₀ in 𝓝[>] 0, c_minus_norm R₀ ^ 2 * (1 - r_ext R₀ ^ 2) = γ * I_tail R₀) :
    r_lim < 1 := by
  have hL : Tendsto (fun R₀ => c_minus_norm R₀ ^ 2 * (1 - r_ext R₀ ^ 2)) (𝓝[>] 0)
      (𝓝 (c0 ^ 2 * (1 - r_lim ^ 2))) :=
    (hc_tend.pow 2).mul (tendsto_const_nhds.sub (hr_tend.pow 2))
  have hR : Tendsto (fun R₀ => γ * I_tail R₀) (𝓝[>] 0) (𝓝 (γ * I_tot)) :=
    hI_tend.const_mul γ
  have heq : c0 ^ 2 * (1 - r_lim ^ 2) = γ * I_tot :=
    tendsto_nhds_unique (hL.congr' hgreen) hR
  have hpos : 0 < 1 - r_lim ^ 2 := by
    have : 0 < c0 ^ 2 * (1 - r_lim ^ 2) := by rw [heq]; positivity
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hc0)).mp this
  nlinarith [sq_nonneg r_lim]

/-! ### 3. Exact Non-Oscillatory Cancellation in `d/dr ‖ρ̃(r)‖²` (Accelerated Rate Mechanism) -/

/-- **Exact cancellation of the `i (A/r² - E₀)` non-oscillatory term in `d/dr ‖ρ̃(r)‖²`:**
When `ρ̃` satisfies the Liouville--Green Riccati ODE, the middle `2 ρ̃` term contributes ONLY
`+2 E.im α^{-1/2} r^{s/2} ‖ρ̃(r)‖²` (purely proportional to `γ = E.im`, vanishing on the real axis
`γ = 0` and integrating to `O(γ R₀^{s/2 + 1})` on `ℂ₊`!), while the centrifugal `A/r²` and real
energy `E₀` terms cancel identically from the non-oscillatory part of `d/dr ‖ρ̃(r)‖²`. -/
theorem riccati_normSq_nonoscillatory_cancellation
    (s α : ℝ) (ℓ : ℕ) (E : ℂ) (ρ_val : ℂ) (r : ℝ) :
    let A : ℝ := ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2
    let mid : ℂ := (Complex.I / 2) * ((A : ℂ) - E) *
      (((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ) * (2 * ρ_val)
    2 * (starRingEnd ℂ ρ_val * mid).re =
      2 * E.im * ((Real.sqrt α)⁻¹ * r ^ (s / 2)) * ‖ρ_val‖ ^ 2 := by
  intro A mid
  have hnorm : starRingEnd ℂ ρ_val * ρ_val = ((‖ρ_val‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrearr : starRingEnd ℂ ρ_val * mid =
      (Complex.I * ((A : ℂ) - E)) *
      (((Real.sqrt α)⁻¹ * r ^ (s / 2) * ‖ρ_val‖ ^ 2 : ℝ) : ℂ) := by
    simp only [mid]
    have h1 : starRingEnd ℂ ρ_val * ((Complex.I / 2) * ((A : ℂ) - E) *
        (((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ) * (2 * ρ_val)) =
        (Complex.I * ((A : ℂ) - E)) * (((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ) *
        (starRingEnd ℂ ρ_val * ρ_val) := by ring
    rw [h1, hnorm]; push_cast; ring
  rw [hrearr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im,
    zero_mul, zero_sub, one_mul, neg_neg]
  ring

/-- **Accelerated `O(R₀^{min(s - 2, s/2 + 1)})` modulus convergence rate (`Eq. (29)`):**
When `d/dr (‖ρ̃(r)‖²)` decomposes into the exact non-oscillatory `γ r^{s/2}` term plus the
integrated-by-parts oscillatory `O(R₀^{s-2})` remainder, we obtain:
1. `|‖ρ̃(R₀)‖² - ‖ρ_lim‖²| ≤ C_osc R₀^{s-2} + C_γ |γ| R₀^{s/2+1}` on `(0, r₁]`;
2. On `(0, min(r₁, 1)]`, `|‖ρ̃(R₀)‖² - ‖ρ_lim‖²| ≤ (C_osc + C_γ |γ|) R₀^{min(s - 2, s/2 + 1)}`;
3. Whenever `γ = 0` OR `2 < s ≤ 6`, `|‖ρ̃(R₀)‖² - ‖ρ_lim‖²| ≤ (C_osc + C_γ |γ|) R₀^{s - 2}`! -/
theorem weyl_limit_circle_rate_min_exponent
    {s γ C_osc C_γ R₀ : ℝ} (_hs : 2 < s) (hC1 : 0 ≤ C_osc) (hC2 : 0 ≤ C_γ)
    (hR₀_pos : 0 < R₀) (hR₀_le : R₀ ≤ 1)
    {diff : ℝ} (hdiff : |diff| ≤ C_osc * R₀ ^ (s - 2) + C_γ * |γ| * R₀ ^ (s / 2 + 1)) :
    |diff| ≤ (C_osc + C_γ * |γ|) * R₀ ^ (min (s - 2) (s / 2 + 1)) ∧
    ((γ = 0 ∨ s ≤ 6) → |diff| ≤ (C_osc + C_γ * |γ|) * R₀ ^ (s - 2)) := by
  have h1 : R₀ ^ (s - 2) ≤ R₀ ^ (min (s - 2) (s / 2 + 1)) :=
    Real.rpow_le_rpow_of_exponent_ge hR₀_pos hR₀_le (min_le_left _ _)
  have h2 : R₀ ^ (s / 2 + 1) ≤ R₀ ^ (min (s - 2) (s / 2 + 1)) :=
    Real.rpow_le_rpow_of_exponent_ge hR₀_pos hR₀_le (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · calc |diff|
        ≤ C_osc * R₀ ^ (s - 2) + C_γ * |γ| * R₀ ^ (s / 2 + 1) := hdiff
      _ ≤ C_osc * R₀ ^ (min (s - 2) (s / 2 + 1)) +
          C_γ * |γ| * R₀ ^ (min (s - 2) (s / 2 + 1)) := by
          gcongr
      _ = (C_osc + C_γ * |γ|) * R₀ ^ (min (s - 2) (s / 2 + 1)) := by ring
  · rintro (rfl | hs6)
    · simpa [abs_zero] using hdiff
    · have hle : s - 2 ≤ s / 2 + 1 := by linarith
      have h3 : R₀ ^ (s / 2 + 1) ≤ R₀ ^ (s - 2) :=
        Real.rpow_le_rpow_of_exponent_ge hR₀_pos hR₀_le hle
      calc |diff|
          ≤ C_osc * R₀ ^ (s - 2) + C_γ * |γ| * R₀ ^ (s / 2 + 1) := hdiff
        _ ≤ C_osc * R₀ ^ (s - 2) + C_γ * |γ| * R₀ ^ (s - 2) := by gcongr
        _ = (C_osc + C_γ * |γ|) * R₀ ^ (s - 2) := by ring

/-- **Accelerated `O(R₀^{min(s - 2, s/2 + 1)})` modulus convergence rate proved directly from the
Liouville--Green Riccati ODE (`Eq. (29)`):**
Without assuming any external remainder bound, differentiating the oscillatory-corrected energy
`‖ρ(r)‖² - 2 Re(B_ℂ(r))` along any `C¹` Riccati solution `ρ` with `‖ρ‖ ≤ 1` on `(0, r₁]` cancels
the entire `O(r^{s/2 - 2})` oscillatory term identically and leaves only
`2 E.im α^{-1/2} r^{s/2} ‖ρ(r)‖² + O(r^{s - 3})`, yielding directly:
1. `|‖ρ(R₀)‖² - ‖ρ_lim‖²| ≤ C_osc * R₀^{s - 2} + C_γ * |E.im| * R₀^{s/2 + 1}` for all `R₀ ∈ (0, min r₁ 1]`;
2. `|‖ρ(R₀)‖² - ‖ρ_lim‖²| ≤ (C_osc + C_γ * |E.im|) * R₀^{min (s - 2) (s / 2 + 1)}`;
3. Whenever `E.im = 0` or `2 < s ≤ 6`, `|‖ρ(R₀)‖² - ‖ρ_lim‖²| ≤ (C_osc + C_γ * |E.im|) * R₀^{s - 2}`. -/
theorem weyl_limit_circle_accelerated_modulus_rate
    {s α r₁ : ℝ} (hs : 2 < s) (hα : 0 < α) (hr₁ : 0 < r₁)
    (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ)
    (hρ_le : ∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1)
    (hρ_ode : ∀ r ∈ Ioc 0 r₁, HasDerivAt ρ (riccatiRHS s α ℓ E ρ r) r) :
    ∃ ρ_lim : ℂ,
      Tendsto ρ (𝓝[>] 0) (𝓝 ρ_lim) ∧
      ‖ρ_lim‖ ≤ 1 ∧
      ∃ C_osc C_γ : ℝ, 0 ≤ C_osc ∧ 0 ≤ C_γ ∧
        ∀ R₀ ∈ Ioc 0 (min r₁ 1),
          |‖ρ R₀‖ ^ 2 - ‖ρ_lim‖ ^ 2| ≤ C_osc * R₀ ^ (s - 2) + C_γ * |E.im| * R₀ ^ (s / 2 + 1) ∧
          |‖ρ R₀‖ ^ 2 - ‖ρ_lim‖ ^ 2| ≤
            (C_osc + C_γ * |E.im|) * R₀ ^ (min (s - 2) (s / 2 + 1)) ∧
          ((E.im = 0 ∨ s ≤ 6) →
            |‖ρ R₀‖ ^ 2 - ‖ρ_lim‖ ^ 2| ≤ (C_osc + C_γ * |E.im|) * R₀ ^ (s - 2)) := by
  obtain ⟨ρ_lim, hρ_tend, hnorm_tend, hlim_le, _, _, _⟩ :=
    weyl_limit_circle_convergence hs hα hr₁ ℓ E ρ hρ_le hρ_ode
  set r₂ : ℝ := min r₁ 1
  have hr₂_pos : 0 < r₂ := lt_min hr₁ zero_lt_one
  have hr₂_le₁ : r₂ ≤ r₁ := min_le_left _ _
  have hr₂_le1 : r₂ ≤ 1 := min_le_right _ _
  have hsqα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsqα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  set cA : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16
  set Q : ℝ → ℂ := fun r =>
    ((cA / (4 * α) * r ^ (s - 2) : ℝ) : ℂ) - (E / ((4 * α : ℝ) : ℂ)) * ((r ^ s : ℝ) : ℂ)
  set Q' : ℝ → ℂ := fun r =>
    ((cA / (4 * α) * ((s - 2) * r ^ (s - 3)) : ℝ) : ℂ) -
      (E / ((4 * α : ℝ) : ℂ)) * ((s * r ^ (s - 1) : ℝ) : ℂ)
  set Em : ℝ → ℂ := fun r => Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ)))
  set Ep : ℝ → ℂ := fun r => Complex.exp (2 * Complex.I * (wkbPhase s α r : ℂ))
  set B : ℝ → ℂ := fun r =>
    Q r * (starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r)
  set G : ℝ → ℝ := fun r => ‖ρ r‖ ^ 2 - 2 * (B r).re
  set Rem : ℝ → ℂ := fun r =>
    Q' r * (starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r) +
    Q r * (starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * Em r -
      (starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * (ρ r) ^ 2 +
       starRingEnd ℂ (ρ r) * (2 * ρ r * riccatiRHS s α ℓ E ρ r)) * Ep r)
  set G' : ℝ → ℝ := fun r =>
    2 * E.im * ((Real.sqrt α)⁻¹ * r ^ (s / 2)) * ‖ρ r‖ ^ 2 - 2 * (Rem r).re
  have hEm_norm : ∀ r, ‖Em r‖ = 1 := fun r => by simp [Em, Complex.norm_exp]
  have hEp_norm : ∀ r, ‖Ep r‖ = 1 := fun r => by simp [Ep, Complex.norm_exp]
  -- Derivative of Q on (0, r₂]
  have hQ_deriv : ∀ r ∈ Ioc 0 r₂, HasDerivAt Q (Q' r) r := by
    intro r hr
    have hrp : 0 < r := hr.1
    have hd1 : HasDerivAt (fun t : ℝ => t ^ (s - 2)) ((s - 2) * r ^ (s - 3)) r := by
      simpa [show s - 2 - 1 = s - 3 by ring] using Real.hasDerivAt_rpow_const (p := s - 2) (Or.inl hrp.ne')
    have hd2 : HasDerivAt (fun t : ℝ => t ^ s) (s * r ^ (s - 1)) r :=
      Real.hasDerivAt_rpow_const (p := s) (Or.inl hrp.ne')
    have h1 : HasDerivAt (fun t : ℝ => ((cA / (4 * α) * t ^ (s - 2) : ℝ) : ℂ))
        ((cA / (4 * α) * ((s - 2) * r ^ (s - 3)) : ℝ) : ℂ) r :=
      (hd1.const_mul (cA / (4 * α))).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => (E / ((4 * α : ℝ) : ℂ)) * ((t ^ s : ℝ) : ℂ))
        ((E / ((4 * α : ℝ) : ℂ)) * ((s * r ^ (s - 1) : ℝ) : ℂ)) r :=
      hd2.ofReal_comp.const_mul (E / ((4 * α : ℝ) : ℂ))
    exact h1.sub h2
  -- Derivatives of Em and Ep on (0, r₂]
  have hEm_deriv : ∀ r ∈ Ioc 0 r₂,
      HasDerivAt Em ((2 * Complex.I * (wkbLocalK s α r : ℂ)) * Em r) r := by
    intro r hr
    have hφ : HasDerivAt (fun t : ℝ => -(2 * Complex.I * (wkbPhase s α t : ℂ)))
        (2 * Complex.I * (wkbLocalK s α r : ℂ)) r := by
      have h1 := (((hasDerivAt_wkbPhase (α := α) hs hr.1).ofReal_comp).const_mul (2 * Complex.I)).neg
      refine h1.congr_deriv ?_; push_cast; ring
    simpa [Em, mul_comm] using hφ.cexp
  have hEp_deriv : ∀ r ∈ Ioc 0 r₂,
      HasDerivAt Ep (-(2 * Complex.I * (wkbLocalK s α r : ℂ)) * Ep r) r := by
    intro r hr
    have hφ : HasDerivAt (fun t : ℝ => 2 * Complex.I * (wkbPhase s α t : ℂ))
        (-(2 * Complex.I * (wkbLocalK s α r : ℂ))) r := by
      have h1 := ((hasDerivAt_wkbPhase (α := α) hs hr.1).ofReal_comp).const_mul (2 * Complex.I)
      refine h1.congr_deriv ?_; push_cast; ring
    simpa [Ep, mul_comm] using hφ.cexp
  -- Key algebraic identity: Q(r) * (2 i q(r)) = (i / 2) * (A(r) - E) * (α^{-1/2} r^{s/2})
  have hQq : ∀ r ∈ Ioc 0 r₂,
      Q r * (2 * Complex.I * (wkbLocalK s α r : ℂ)) =
        (Complex.I / 2) * (((cA / r ^ 2 : ℝ) : ℂ) - E) *
          (((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ) := by
    intro r hr
    have hrp : 0 < r := hr.1
    have hr2_ne : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hrp.ne')
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hsq_ne : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqα.ne'
    have hpow1 : r ^ (s - 2) / r ^ (s / 2) = r ^ (s / 2) / r ^ 2 := by
      rw [← Real.rpow_sub hrp, ← Real.rpow_two, ← Real.rpow_sub hrp]; congr 1; ring
    have hpow2 : r ^ s / r ^ (s / 2) = r ^ (s / 2) := by
      rw [← Real.rpow_sub hrp]; congr 1; ring
    have hsq_div : Real.sqrt α / α = (Real.sqrt α)⁻¹ := by
      rw [div_eq_iff hα.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hsqα.ne', ← sq, hsqα_sq]
    simp only [Q, wkbLocalK]
    have hLHS :
        (((cA / (4 * α) * r ^ (s - 2) : ℝ) : ℂ) - (E / ((4 * α : ℝ) : ℂ)) * ((r ^ s : ℝ) : ℂ)) *
          (2 * Complex.I * ((Real.sqrt α / r ^ (s / 2) : ℝ) : ℂ)) =
        (Complex.I / 2) * (((cA * (Real.sqrt α / α) * (r ^ (s - 2) / r ^ (s / 2)) : ℝ) : ℂ) -
          E * (((Real.sqrt α / α) * (r ^ s / r ^ (s / 2)) : ℝ) : ℂ)) := by
      push_cast
      have h4α : (4 : ℂ) * (α : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hα_ne
      have hrs2 : ((r ^ (s / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hrp _).ne'
      field_simp [h4α, hrs2]
      ring
    rw [hLHS, hsq_div, hpow1, hpow2]
    push_cast
    ring
  -- Derivative of G(r) = ‖ρ r‖² - 2 (B r).re equals G'(r) on (0, r₂]
  have hG_deriv : ∀ r ∈ Ioc 0 r₂, HasDerivAt G (G' r) r := by
    intro r hr
    have hr₁' : r ∈ Ioc 0 r₁ := ⟨hr.1, hr.2.trans hr₂_le₁⟩
    have hρd : HasDerivAt ρ (riccatiRHS s α ℓ E ρ r) r := hρ_ode r hr₁'
    have hconj : HasDerivAt (fun t => starRingEnd ℂ (ρ t)) (starRingEnd ℂ (riccatiRHS s α ℓ E ρ r)) r :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt r hρd
    have hnormSq : HasDerivAt (fun t => ‖ρ t‖ ^ 2)
        (2 * (starRingEnd ℂ (ρ r) * riccatiRHS s α ℓ E ρ r).re) r := by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hρd
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hρd
      have hsum : HasDerivAt (fun t => (ρ t).re ^ 2 + (ρ t).im ^ 2)
          (2 * (ρ r).re ^ (2 - 1) * (riccatiRHS s α ℓ E ρ r).re +
           2 * (ρ r).im ^ (2 - 1) * (riccatiRHS s α ℓ E ρ r).im) r :=
        (hre.pow 2).add (him.pow 2)
      have heq : (fun t => ‖ρ t‖ ^ 2) = fun t => (ρ t).re ^ 2 + (ρ t).im ^ 2 := by
        funext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [heq]
      refine hsum.congr_deriv ?_
      simp [Complex.mul_re]; ring
    -- Derivative of B(r)
    have hT1 : HasDerivAt (fun t => starRingEnd ℂ (ρ t) * Em t)
        (starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * Em r +
         starRingEnd ℂ (ρ r) * ((2 * Complex.I * (wkbLocalK s α r : ℂ)) * Em r)) r :=
      hconj.mul (hEm_deriv r hr)
    have hρ2 : HasDerivAt (fun t => (ρ t) ^ 2) (2 * ρ r * riccatiRHS s α ℓ E ρ r) r := by
      have hsq : (fun t => (ρ t) ^ 2) = fun t => ρ t * ρ t := by funext t; rw [sq]
      rw [hsq]
      exact (hρd.mul hρd).congr_deriv (by ring)
    have hρ3 : HasDerivAt (fun t => starRingEnd ℂ (ρ t) * (ρ t) ^ 2)
        (starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * (ρ r) ^ 2 +
         starRingEnd ℂ (ρ r) * (2 * ρ r * riccatiRHS s α ℓ E ρ r)) r :=
      hconj.mul hρ2
    have hT2 : HasDerivAt (fun t => starRingEnd ℂ (ρ t) * (ρ t) ^ 2 * Ep t)
        ((starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * (ρ r) ^ 2 +
          starRingEnd ℂ (ρ r) * (2 * ρ r * riccatiRHS s α ℓ E ρ r)) * Ep r +
         starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * (-(2 * Complex.I * (wkbLocalK s α r : ℂ)) * Ep r)) r :=
      hρ3.mul (hEp_deriv r hr)
    have hB_deriv : HasDerivAt B
        (Q' r * (starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r) +
         Q r * ((starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * Em r +
           starRingEnd ℂ (ρ r) * ((2 * Complex.I * (wkbLocalK s α r : ℂ)) * Em r)) -
          ((starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * (ρ r) ^ 2 +
            starRingEnd ℂ (ρ r) * (2 * ρ r * riccatiRHS s α ℓ E ρ r)) * Ep r +
           starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * (-(2 * Complex.I * (wkbLocalK s α r : ℂ)) * Ep r)))) r :=
      (hQ_deriv r hr).mul (hT1.sub hT2)
    have hBre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hB_deriv).const_mul 2
    have hGd := hnormSq.sub hBre
    refine hGd.congr_deriv ?_
    -- Exact cancellation of the oscillatory terms!
    set coef : ℂ := (Complex.I / 2) * (((cA / r ^ 2 : ℝ) : ℂ) - E) *
      (((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ)
    have hmid_re := riccati_normSq_nonoscillatory_cancellation s α ℓ E (ρ r) r
    have hB_split :
        Q' r * (starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r) +
        Q r * ((starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * Em r +
          starRingEnd ℂ (ρ r) * ((2 * Complex.I * (wkbLocalK s α r : ℂ)) * Em r)) -
         ((starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * (ρ r) ^ 2 +
           starRingEnd ℂ (ρ r) * (2 * ρ r * riccatiRHS s α ℓ E ρ r)) * Ep r +
          starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * (-(2 * Complex.I * (wkbLocalK s α r : ℂ)) * Ep r))) =
        Rem r + starRingEnd ℂ (ρ r) * (coef * (Em r + (ρ r) ^ 2 * Ep r)) := by
      have hq := hQq r hr
      dsimp only [Rem, coef]
      rw [← hq]; ring
    have hRHS_split :
        starRingEnd ℂ (ρ r) * riccatiRHS s α ℓ E ρ r =
        starRingEnd ℂ (ρ r) * (coef * (2 * ρ r)) +
        starRingEnd ℂ (ρ r) * (coef * (Em r + (ρ r) ^ 2 * Ep r)) := by
      dsimp only [riccatiRHS, coef, Em, Ep, cA]; ring
    dsimp only [G']
    rw [hB_split, hRHS_split]
    simp only [Complex.reCLM_apply, Complex.add_re]
    linarith [hmid_re]
  -- Quantitative bounds on ‖B r‖, ‖Rem r‖, and |G' r| on (0, r₂] (recall r₂ ≤ 1)
  have hQ_bound : ∀ r ∈ Ioc 0 r₂,
      ‖Q r‖ ≤ ((|cA| + ‖E‖) / (4 * α)) * r ^ (s - 2) := by
    intro r hr
    have hrp : 0 < r := hr.1
    have hrle1 : r ≤ 1 := hr.2.trans hr₂_le1
    have hpow_le : r ^ s ≤ r ^ (s - 2) :=
      Real.rpow_le_rpow_of_exponent_ge hrp hrle1 (by linarith)
    calc ‖Q r‖
        ≤ ‖((cA / (4 * α) * r ^ (s - 2) : ℝ) : ℂ)‖ +
          ‖(E / ((4 * α : ℝ) : ℂ)) * ((r ^ s : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = |cA| / (4 * α) * r ^ (s - 2) + (‖E‖ / (4 * α)) * r ^ s := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * α),
              abs_of_pos (Real.rpow_pos_of_pos hrp _), norm_mul, norm_div, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (by positivity : 0 < 4 * α), abs_of_pos (Real.rpow_pos_of_pos hrp _)]
      _ ≤ |cA| / (4 * α) * r ^ (s - 2) + (‖E‖ / (4 * α)) * r ^ (s - 2) := by gcongr
      _ = ((|cA| + ‖E‖) / (4 * α)) * r ^ (s - 2) := by ring
  have hQ'_bound : ∀ r ∈ Ioc 0 r₂,
      ‖Q' r‖ ≤ ((|cA| * (s - 2) + ‖E‖ * s) / (4 * α)) * r ^ (s - 3) := by
    intro r hr
    have hrp : 0 < r := hr.1
    have hrle1 : r ≤ 1 := hr.2.trans hr₂_le1
    have hpow_le : r ^ (s - 1) ≤ r ^ (s - 3) :=
      Real.rpow_le_rpow_of_exponent_ge hrp hrle1 (by linarith)
    calc ‖Q' r‖
        ≤ ‖((cA / (4 * α) * ((s - 2) * r ^ (s - 3)) : ℝ) : ℂ)‖ +
          ‖(E / ((4 * α : ℝ) : ℂ)) * ((s * r ^ (s - 1) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = |cA| * (s - 2) / (4 * α) * r ^ (s - 3) + (‖E‖ * s / (4 * α)) * r ^ (s - 1) := by
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, norm_mul, norm_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hα,
            abs_of_pos (by linarith : 0 < s - 2), abs_of_pos (by linarith : 0 < s),
            abs_of_pos (Real.rpow_pos_of_pos hrp _)]
          ring
      _ ≤ |cA| * (s - 2) / (4 * α) * r ^ (s - 3) + (‖E‖ * s / (4 * α)) * r ^ (s - 3) := by gcongr
      _ = ((|cA| * (s - 2) + ‖E‖ * s) / (4 * α)) * r ^ (s - 3) := by ring
  set CQ : ℝ := (|cA| + ‖E‖) / (4 * α)
  set CQ' : ℝ := (|cA| * (s - 2) + ‖E‖ * s) / (4 * α)
  have hCQ_nn : 0 ≤ CQ := by dsimp only [CQ]; positivity
  have hCQ'_nn : 0 ≤ CQ' := by dsimp only [CQ']; positivity
  have hB_bound : ∀ r ∈ Ioc 0 r₂, ‖B r‖ ≤ (2 * CQ) * r ^ (s - 2) := by
    intro r hr
    have hr₁' : r ∈ Ioc 0 r₁ := ⟨hr.1, hr.2.trans hr₂_le₁⟩
    have hρ1 : ‖ρ r‖ ≤ 1 := hρ_le r hr₁'
    have hρ2 : ‖ρ r‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ρ r)]
    have hbr : ‖starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r‖ ≤ 2 := by
      calc ‖starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r‖
          ≤ ‖starRingEnd ℂ (ρ r) * Em r‖ + ‖starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r‖ := norm_sub_le _ _
        _ = ‖ρ r‖ * 1 + ‖ρ r‖ * ‖ρ r‖ ^ 2 * 1 := by
            simp only [norm_mul, norm_pow, RCLike.norm_conj, hEm_norm, hEp_norm]
        _ ≤ 1 * 1 + 1 * 1 * 1 := by gcongr
        _ = 2 := by norm_num
    calc ‖B r‖
        = ‖Q r‖ * ‖starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r‖ := norm_mul _ _
      _ ≤ (CQ * r ^ (s - 2)) * 2 :=
          mul_le_mul (hQ_bound r hr) hbr (norm_nonneg _) (mul_nonneg hCQ_nn (Real.rpow_pos_of_pos hr.1 _).le)
      _ = (2 * CQ) * r ^ (s - 2) := by ring
  obtain ⟨hCR_nn, hRHS_le⟩ := norm_riccatiRHS_le hα hr₁ ℓ E ρ hρ_le
  set CRHS : ℝ := 2 * (|cA| + ‖E‖ * r₁ ^ 2) / Real.sqrt α
  set CRem : ℝ := 2 * CQ' + 4 * CQ * CRHS
  have hCRem_nn : 0 ≤ CRem := by dsimp only [CRem]; positivity
  have hRem_bound : ∀ r ∈ Ioc 0 r₂, ‖Rem r‖ ≤ CRem * r ^ (s - 3) := by
    intro r hr
    have hrp : 0 < r := hr.1
    have hrle1 : r ≤ 1 := hr.2.trans hr₂_le1
    have hr₁' : r ∈ Ioc 0 r₁ := ⟨hr.1, hr.2.trans hr₂_le₁⟩
    have hρ1 : ‖ρ r‖ ≤ 1 := hρ_le r hr₁'
    have hρ2 : ‖ρ r‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ρ r)]
    have hbr1 : ‖starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r‖ ≤ 2 := by
      calc ‖starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r‖
          ≤ ‖starRingEnd ℂ (ρ r) * Em r‖ + ‖starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r‖ := norm_sub_le _ _
        _ = ‖ρ r‖ * 1 + ‖ρ r‖ * ‖ρ r‖ ^ 2 * 1 := by
            simp only [norm_mul, norm_pow, RCLike.norm_conj, hEm_norm, hEp_norm]
        _ ≤ 1 * 1 + 1 * 1 * 1 := by gcongr
        _ = 2 := by norm_num
    have hbr2 : ‖starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * Em r -
        (starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * (ρ r) ^ 2 +
         starRingEnd ℂ (ρ r) * (2 * ρ r * riccatiRHS s α ℓ E ρ r)) * Ep r‖ ≤
        4 * ‖riccatiRHS s α ℓ E ρ r‖ := by
      set v := riccatiRHS s α ℓ E ρ r
      calc ‖starRingEnd ℂ v * Em r -
              (starRingEnd ℂ v * (ρ r) ^ 2 + starRingEnd ℂ (ρ r) * (2 * ρ r * v)) * Ep r‖
          ≤ ‖starRingEnd ℂ v * Em r‖ +
            ‖(starRingEnd ℂ v * (ρ r) ^ 2 + starRingEnd ℂ (ρ r) * (2 * ρ r * v)) * Ep r‖ := norm_sub_le _ _
        _ = ‖v‖ * 1 + ‖starRingEnd ℂ v * (ρ r) ^ 2 + starRingEnd ℂ (ρ r) * (2 * ρ r * v)‖ * 1 := by
            simp only [norm_mul, RCLike.norm_conj, hEm_norm, hEp_norm]
        _ ≤ ‖v‖ + (‖starRingEnd ℂ v * (ρ r) ^ 2‖ + ‖starRingEnd ℂ (ρ r) * (2 * ρ r * v)‖) := by
            rw [mul_one, mul_one]
            linarith [norm_add_le (starRingEnd ℂ v * (ρ r) ^ 2) (starRingEnd ℂ (ρ r) * (2 * ρ r * v))]
        _ = ‖v‖ + (‖v‖ * ‖ρ r‖ ^ 2 + ‖ρ r‖ * (2 * ‖ρ r‖ * ‖v‖)) := by
            simp only [norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_ofNat]
        _ ≤ ‖v‖ + (‖v‖ * 1 + 1 * (2 * 1 * ‖v‖)) := by gcongr
        _ = 4 * ‖v‖ := by ring
    have hpow_exp : r ^ (s - 2) * r ^ (s / 2 - 2) ≤ r ^ (s - 3) := by
      rw [← Real.rpow_add hrp]
      exact Real.rpow_le_rpow_of_exponent_ge hrp hrle1 (by linarith)
    calc ‖Rem r‖
        ≤ ‖Q' r * (starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r)‖ +
          ‖Q r * (starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * Em r -
            (starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * (ρ r) ^ 2 +
             starRingEnd ℂ (ρ r) * (2 * ρ r * riccatiRHS s α ℓ E ρ r)) * Ep r)‖ := norm_add_le _ _
      _ = ‖Q' r‖ * ‖starRingEnd ℂ (ρ r) * Em r - starRingEnd ℂ (ρ r) * (ρ r) ^ 2 * Ep r‖ +
          ‖Q r‖ * ‖starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * Em r -
            (starRingEnd ℂ (riccatiRHS s α ℓ E ρ r) * (ρ r) ^ 2 +
             starRingEnd ℂ (ρ r) * (2 * ρ r * riccatiRHS s α ℓ E ρ r)) * Ep r‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ (CQ' * r ^ (s - 3)) * 2 + (CQ * r ^ (s - 2)) * (4 * (CRHS * r ^ (s / 2 - 2))) := by
            refine add_le_add
              (mul_le_mul (hQ'_bound r hr) hbr1 (norm_nonneg _) (by positivity))
              (mul_le_mul (hQ_bound r hr) (hbr2.trans (mul_le_mul_of_nonneg_left (hRHS_le r hr₁') (by norm_num)))
                (norm_nonneg _) (by positivity))
      _ = (2 * CQ') * r ^ (s - 3) + (4 * CQ * CRHS) * (r ^ (s - 2) * r ^ (s / 2 - 2)) := by ring
      _ ≤ (2 * CQ') * r ^ (s - 3) + (4 * CQ * CRHS) * r ^ (s - 3) := by gcongr
      _ = CRem * r ^ (s - 3) := by dsimp only [CRem]; ring
  have hG'_bound : ∀ r ∈ Ioc 0 r₂,
      ‖G' r‖ ≤ 2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2) + 2 * CRem * r ^ (s - 3) := by
    intro r hr
    have hr₁' : r ∈ Ioc 0 r₁ := ⟨hr.1, hr.2.trans hr₂_le₁⟩
    have hρ2 : ‖ρ r‖ ^ 2 ≤ 1 := by nlinarith [hρ_le r hr₁', norm_nonneg (ρ r)]
    have h1 : |2 * E.im * ((Real.sqrt α)⁻¹ * r ^ (s / 2)) * ‖ρ r‖ ^ 2| ≤
        2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (mul_pos (inv_pos.mpr hsqα) (Real.rpow_pos_of_pos hr.1 _)),
          abs_of_nonneg (sq_nonneg ‖ρ r‖)]
      calc 2 * |E.im| * ((Real.sqrt α)⁻¹ * r ^ (s / 2)) * ‖ρ r‖ ^ 2
          ≤ 2 * |E.im| * ((Real.sqrt α)⁻¹ * r ^ (s / 2)) * 1 :=
            mul_le_mul_of_nonneg_left hρ2
              (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
                (mul_nonneg (inv_nonneg.mpr hsqα.le) (Real.rpow_pos_of_pos hr.1 _).le))
        _ = 2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2) := by ring
    have h2 : |2 * (Rem r).re| ≤ 2 * CRem * r ^ (s - 3) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |(Rem r).re| ≤ 2 * ‖Rem r‖ := by gcongr; exact Complex.abs_re_le_norm _
        _ ≤ 2 * (CRem * r ^ (s - 3)) := by gcongr; exact hRem_bound r hr
        _ = 2 * CRem * r ^ (s - 3) := by ring
    calc ‖G' r‖ = |2 * E.im * ((Real.sqrt α)⁻¹ * r ^ (s / 2)) * ‖ρ r‖ ^ 2 - 2 * (Rem r).re| := rfl
      _ ≤ |2 * E.im * ((Real.sqrt α)⁻¹ * r ^ (s / 2)) * ‖ρ r‖ ^ 2| + |2 * (Rem r).re| := abs_sub _ _
      _ ≤ 2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2) + 2 * CRem * r ^ (s - 3) := add_le_add h1 h2
  -- Continuity of G' on (0, r₂] (needed for IntervalIntegrable on [ε, R₀])
  have hρ_cont : ContinuousOn ρ (Ioc 0 r₂) := fun r hr =>
    (hρ_ode r ⟨hr.1, hr.2.trans hr₂_le₁⟩).continuousAt.continuousWithinAt
  have hG'_cont : ContinuousOn G' (Ioc 0 r₂) := by
    have hr_ne : ∀ r ∈ Ioc 0 r₂, r ≠ 0 := fun r hr => hr.1.ne'
    have hφ_cont : ContinuousOn (wkbPhase s α) (Ioc 0 r₂) := fun r hr =>
      (hasDerivAt_wkbPhase hs hr.1).continuousAt.continuousWithinAt
    have hEm_cont : ContinuousOn Em (Ioc 0 r₂) := by
      refine Complex.continuous_exp.comp_continuousOn ?_
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont)).neg
    have hEp_cont : ContinuousOn Ep (Ioc 0 r₂) := by
      refine Complex.continuous_exp.comp_continuousOn ?_
      exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont)
    have hRHS_cont : ContinuousOn (fun r => riccatiRHS s α ℓ E ρ r) (Ioc 0 r₂) := by
      unfold riccatiRHS
      refine (((continuousOn_const.mul ?_).mul ?_).mul ?_)
      · refine (Complex.continuous_ofReal.comp_continuousOn ?_).sub continuousOn_const
        exact continuousOn_const.div (continuousOn_id.pow 2) fun r hr => pow_ne_zero 2 (hr_ne r hr)
      · refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
        exact continuousOn_id.rpow_const fun r hr => Or.inl (hr_ne r hr)
      · exact (hEm_cont.add (continuousOn_const.mul hρ_cont)).add ((hρ_cont.pow 2).mul hEp_cont)
    have hQ_cont : ContinuousOn Q (Ioc 0 r₂) := fun r hr =>
      (hQ_deriv r hr).continuousAt.continuousWithinAt
    have hQ'_cont : ContinuousOn Q' (Ioc 0 r₂) := by
      refine (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.mul
          (continuousOn_id.rpow_const fun r hr => Or.inl (hr_ne r hr))))).sub
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id.rpow_const fun r hr => Or.inl (hr_ne r hr)))))
    have hconj_ρ : ContinuousOn (fun r => starRingEnd ℂ (ρ r)) (Ioc 0 r₂) :=
      Complex.conjCLE.continuous.comp_continuousOn hρ_cont
    have hconj_RHS : ContinuousOn (fun r => starRingEnd ℂ (riccatiRHS s α ℓ E ρ r)) (Ioc 0 r₂) :=
      Complex.conjCLE.continuous.comp_continuousOn hRHS_cont
    have hRem_cont : ContinuousOn Rem (Ioc 0 r₂) := by
      dsimp only [Rem]
      refine (hQ'_cont.mul ((hconj_ρ.mul hEm_cont).sub ((hconj_ρ.mul (hρ_cont.pow 2)).mul hEp_cont))).add
        (hQ_cont.mul ((hconj_RHS.mul hEm_cont).sub
          (((hconj_RHS.mul (hρ_cont.pow 2)).add
            (hconj_ρ.mul ((continuousOn_const.mul hρ_cont).mul hRHS_cont))).mul hEp_cont)))
    dsimp only [G']
    refine (((continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_id.rpow_const fun r hr => Or.inl (hr_ne r hr)))).mul (hρ_cont.norm.pow 2)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hRem_cont)))
  -- G(ε) → ‖ρ_lim‖² as ε → 0⁺
  have hB_zero : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow0 : Tendsto (fun r : ℝ => (2 * CQ) * r ^ (s - 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ => r ^ (s - 2)) 0 :=
        (Real.continuous_rpow_const (by linarith)).continuousAt
      simpa [Real.zero_rpow (by linarith : s - 2 ≠ 0)] using
        (hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul (2 * CQ)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow0
    filter_upwards [Ioc_mem_nhdsGT hr₂_pos] with r hr
    exact hB_bound r hr
  have hG_tend : Tendsto G (𝓝[>] 0) (𝓝 (‖ρ_lim‖ ^ 2)) := by
    have h1 := (hnorm_tend.pow 2).sub ((Complex.continuous_re.continuousAt.tendsto.comp hB_zero).const_mul 2)
    simpa [G] using h1
  -- Final constants and FTC bound on [ε, R₀] → ε → 0⁺!
  set C_osc : ℝ := 4 * CQ + 2 * CRem / (s - 2)
  set C_γ : ℝ := 2 * (Real.sqrt α)⁻¹ / (s / 2 + 1)
  have hC_osc_nn : 0 ≤ C_osc := by dsimp only [C_osc]; positivity
  have hC_γ_nn : 0 ≤ C_γ := by dsimp only [C_γ]; positivity
  refine ⟨ρ_lim, hρ_tend, hlim_le, C_osc, C_γ, hC_osc_nn, hC_γ_nn, fun R₀ hR₀ => ?_⟩
  have hG_diff_bound : |G R₀ - ‖ρ_lim‖ ^ 2| ≤
      (2 * CRem / (s - 2)) * R₀ ^ (s - 2) + C_γ * |E.im| * R₀ ^ (s / 2 + 1) := by
    have ht : Tendsto (fun ε => |G R₀ - G ε|) (𝓝[>] 0) (𝓝 |G R₀ - ‖ρ_lim‖ ^ 2|) :=
      (tendsto_const_nhds.sub hG_tend).abs
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hR₀.1] with ε hε
    have hsub : uIcc ε R₀ ⊆ Ioc 0 r₂ := by
      rw [uIcc_of_le hε.2.le]
      exact fun r hr => ⟨lt_of_lt_of_le hε.1 hr.1, hr.2.trans hR₀.2⟩
    have hftc : ∫ r in ε..R₀, G' r = G R₀ - G ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hG_deriv r (hsub hr))
        ((hG'_cont.mono hsub).intervalIntegrable)
    have hdom_cont : ContinuousOn
        (fun r : ℝ => 2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2) + 2 * CRem * r ^ (s - 3))
        (uIcc ε R₀) := by
      refine (continuousOn_const.mul (continuousOn_id.rpow_const fun r hr =>
        Or.inl (hsub hr).1.ne')).add
        (continuousOn_const.mul (continuousOn_id.rpow_const fun r hr => Or.inl (hsub hr).1.ne'))
    have hnorm_int : |G R₀ - G ε| ≤
        ∫ r in ε..R₀, (2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2) + 2 * CRem * r ^ (s - 3)) := by
      rw [← hftc]
      calc ‖∫ r in ε..R₀, G' r‖
          ≤ ∫ r in ε..R₀, ‖G' r‖ :=
            intervalIntegral.norm_integral_le_integral_norm hε.2.le
        _ ≤ ∫ r in ε..R₀, (2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2) + 2 * CRem * r ^ (s - 3)) :=
            intervalIntegral.integral_mono_on hε.2.le
              ((hG'_cont.mono hsub).norm.intervalIntegrable)
              hdom_cont.intervalIntegrable
              fun r hr => hG'_bound r (hsub (by rwa [uIcc_of_le hε.2.le]))
    have hint1 : ∫ r in ε..R₀, (2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2)) ≤
        C_γ * |E.im| * R₀ ^ (s / 2 + 1) := by
      rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s / 2))]
      have hε_nn : 0 ≤ ε ^ (s / 2 + 1) := (Real.rpow_pos_of_pos hε.1 _).le
      have hden : 0 < s / 2 + 1 := by linarith
      have hsub_le : (R₀ ^ (s / 2 + 1) - ε ^ (s / 2 + 1)) / (s / 2 + 1) ≤ R₀ ^ (s / 2 + 1) / (s / 2 + 1) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
      calc 2 * |E.im| * (Real.sqrt α)⁻¹ * ((R₀ ^ (s / 2 + 1) - ε ^ (s / 2 + 1)) / (s / 2 + 1))
          ≤ 2 * |E.im| * (Real.sqrt α)⁻¹ * (R₀ ^ (s / 2 + 1) / (s / 2 + 1)) :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = C_γ * |E.im| * R₀ ^ (s / 2 + 1) := by dsimp only [C_γ]; ring
    have hint2 : ∫ r in ε..R₀, (2 * CRem * r ^ (s - 3)) ≤ (2 * CRem / (s - 2)) * R₀ ^ (s - 2) := by
      rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 3))]
      have hexp : s - 3 + 1 = s - 2 := by ring
      rw [hexp]
      have hε_nn : 0 ≤ ε ^ (s - 2) := (Real.rpow_pos_of_pos hε.1 _).le
      have hden : 0 < s - 2 := by linarith
      have hsub_le : (R₀ ^ (s - 2) - ε ^ (s - 2)) / (s - 2) ≤ R₀ ^ (s - 2) / (s - 2) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
      calc 2 * CRem * ((R₀ ^ (s - 2) - ε ^ (s - 2)) / (s - 2))
          ≤ 2 * CRem * (R₀ ^ (s - 2) / (s - 2)) := mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = (2 * CRem / (s - 2)) * R₀ ^ (s - 2) := by ring
    have hadd : ∫ r in ε..R₀, (2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2) + 2 * CRem * r ^ (s - 3)) =
        (∫ r in ε..R₀, 2 * |E.im| * (Real.sqrt α)⁻¹ * r ^ (s / 2)) +
        (∫ r in ε..R₀, 2 * CRem * r ^ (s - 3)) :=
      intervalIntegral.integral_add
        ((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr =>
          Or.inl (hsub hr).1.ne')).intervalIntegrable)
        ((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr =>
          Or.inl (hsub hr).1.ne')).intervalIntegrable)
    linarith
  have hmain : |‖ρ R₀‖ ^ 2 - ‖ρ_lim‖ ^ 2| ≤
      C_osc * R₀ ^ (s - 2) + C_γ * |E.im| * R₀ ^ (s / 2 + 1) := by
    have hsplit : ‖ρ R₀‖ ^ 2 - ‖ρ_lim‖ ^ 2 = (G R₀ - ‖ρ_lim‖ ^ 2) + 2 * (B R₀).re := by
      dsimp only [G]; ring
    have hB2 : |2 * (B R₀).re| ≤ (4 * CQ) * R₀ ^ (s - 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |(B R₀).re| ≤ 2 * ‖B R₀‖ := by gcongr; exact Complex.abs_re_le_norm _
        _ ≤ 2 * ((2 * CQ) * R₀ ^ (s - 2)) := by gcongr; exact hB_bound R₀ hR₀
        _ = (4 * CQ) * R₀ ^ (s - 2) := by ring
    calc |‖ρ R₀‖ ^ 2 - ‖ρ_lim‖ ^ 2|
        = |(G R₀ - ‖ρ_lim‖ ^ 2) + 2 * (B R₀).re| := by rw [hsplit]
      _ ≤ |G R₀ - ‖ρ_lim‖ ^ 2| + |2 * (B R₀).re| := abs_add_le _ _
      _ ≤ ((2 * CRem / (s - 2)) * R₀ ^ (s - 2) + C_γ * |E.im| * R₀ ^ (s / 2 + 1)) +
          (4 * CQ) * R₀ ^ (s - 2) := add_le_add hG_diff_bound hB2
      _ = C_osc * R₀ ^ (s - 2) + C_γ * |E.im| * R₀ ^ (s / 2 + 1) := by dsimp only [C_osc]; ring
  have hrate := weyl_limit_circle_rate_min_exponent hs hC_osc_nn hC_γ_nn hR₀.1
    (hR₀.2.trans hr₂_le1) hmain
  exact ⟨hmain, hrate.1, hrate.2⟩

end QuantumScattering

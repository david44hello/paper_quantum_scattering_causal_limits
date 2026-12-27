-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.WeylLimitCircle
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

open scoped Topology
open Filter MeasureTheory Set
open Complex (I)

namespace QuantumScattering

/-! ## Theorem 3.1(4) — Convergence of the WKB minus coefficient

Rescale the radial solution and its shifted derivative by opposite powers of the
local wavenumber. Removing the phase cancels the leading oscillation. -/

private lemma coeff_wkbLocalK_pos {s α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    0 < wkbLocalK s α r :=
  div_pos (Real.sqrt_pos.mpr hα) (Real.rpow_pos_of_pos hr _)

private lemma coeff_wkbLocalK_deriv {s α r : ℝ} (hr : 0 < r) :
    HasDerivAt (wkbLocalK s α) (-(s / (2 * r)) * wkbLocalK s α r) r := by
  have hp := Real.hasDerivAt_rpow_const (p := s / 2) (Or.inl hr.ne')
  have hpow := (Real.rpow_pos_of_pos hr (s / 2)).ne'
  refine ((hasDerivAt_const r (Real.sqrt α)).div hp hpow).congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne', wkbLocalK]
  field_simp
  ring

private lemma hasDerivAt_sqrt_wkbLocalK {s α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    HasDerivAt (fun t => Real.sqrt (wkbLocalK s α t))
      (-(s / (4 * r)) * Real.sqrt (wkbLocalK s α r)) r := by
  have hq := coeff_wkbLocalK_pos (s := s) hα hr
  refine ((coeff_wkbLocalK_deriv (s := s) (α := α) hr).sqrt hq.ne').congr_deriv ?_
  rw [div_eq_iff (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hq).ne')]
  linear_combination (s / (2 * r)) * Real.sq_sqrt hq.le

/-- The amplitude coordinate satisfies `y' = q p`. -/
theorem hasDerivAt_wkbY {s α r : ℝ} {u v : ℝ → ℂ}
    (hα : 0 < α) (hr : 0 < r) (hu : HasDerivAt u (v r) r) :
    HasDerivAt (wkbY s α u) ((wkbLocalK s α r : ℂ) * wkbP s α u v r) r := by
  have hq := coeff_wkbLocalK_pos (s := s) hα hr
  have hb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have hb₂ : (Real.sqrt (wkbLocalK s α r) : ℂ) ^ 2 = (wkbLocalK s α r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  refine ((hasDerivAt_sqrt_wkbLocalK (s := s) hα hr).ofReal_comp.mul hu).congr_deriv ?_
  rw [wkbP, Complex.ofReal_mul, Complex.ofReal_neg, ← hb₂]
  field_simp
  ring

/-- The derivative of `p` consists of `-q y` and the lower order potential term. -/
theorem hasDerivAt_wkbP {s α r : ℝ} {ℓ : ℕ} {E : ℂ} {u v : ℝ → ℂ}
    (hα : 0 < α) (hr : 0 < r) (hu : HasDerivAt u (v r) r)
    (hv : HasDerivAt v
      (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - α / r ^ s : ℝ) : ℂ) - E) * u r) r) :
    let q : ℂ := wkbLocalK s α r
    let D := ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2 : ℝ) : ℂ) - E
    HasDerivAt (wkbP s α u v) (-q * wkbY s α u r + D / q * wkbY s α u r) r := by
  intro q D
  have hq := coeff_wkbLocalK_pos (s := s) hα hr
  have hq₂ : wkbLocalK s α r ^ 2 = α / r ^ s := by
    rw [wkbLocalK, div_pow, Real.sq_sqrt hα.le, ← Real.rpow_two, ← Real.rpow_mul hr.le,
      div_mul_cancel₀ s two_ne_zero]
  have hb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have hb₂ : (Real.sqrt (wkbLocalK s α r) : ℂ) ^ 2 = (wkbLocalK s α r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  have hshift : HasDerivAt (fun t : ℝ => s / (4 * t)) (-(s / (4 * r ^ 2))) r := by
    refine ((hasDerivAt_const r s).div ((hasDerivAt_id' r).const_mul 4)
      (by positivity)).congr_deriv ?_
    field_simp
    ring
  have hrc := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnum := hv.sub (hshift.ofReal_comp.mul hu)
  refine (hnum.div (hasDerivAt_sqrt_wkbLocalK (s := s) hα hr).ofReal_comp hb).congr_deriv ?_
  dsimp only [q, D, wkbY, Pi.sub_apply, Pi.mul_apply]
  rw [← hq₂]
  push_cast
  rw [← hb₂]
  field_simp
  ring

/-- Differentiating the exponential cancels the leading `q` terms of both coordinates. -/
theorem hasDerivAt_wkbMinusCoeff {s α r : ℝ} {ℓ : ℕ} {E : ℂ} {u v : ℝ → ℂ}
    (hs : 2 < s) (hα : 0 < α) (hr : 0 < r) (hu : HasDerivAt u (v r) r)
    (hv : HasDerivAt v
      (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - α / r ^ s : ℝ) : ℂ) - E) * u r) r) :
    let q : ℂ := wkbLocalK s α r
    let D := ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2 : ℝ) : ℂ) - E
    HasDerivAt (wkbMinusCoeff s α u v)
      (-I / 2 * (D / q) * Complex.exp (I * (wkbPhase s α r : ℂ)) * wkbY s α u r) r := by
  intro q D
  have hp := hasDerivAt_wkbP hα hr hu hv
  have hy := hasDerivAt_wkbY (s := s) hα hr hu
  have hphase := ((hasDerivAt_wkbPhase (α := α) hs hr).ofReal_comp.const_mul I).cexp
  refine ((hphase.mul (hy.sub (hp.const_mul I))).div_const 2).congr_deriv ?_
  rw [Complex.ofReal_neg]
  dsimp only [Pi.sub_apply, q, D]
  linear_combination (Complex.exp (I * (wkbPhase s α r : ℂ)) * (wkbLocalK s α r : ℂ) *
    wkbP s α u v r / 2) * Complex.I_sq

/-- An integrable logarithmic derivative gives a nonzero endpoint limit.
The exponential of its primitive avoids a choice of complex logarithm. -/
private lemma coeff_limit_of_integrable_quotient {f g : ℝ → ℂ}
    (hd : ∀ r > 0, HasDerivAt f (g r) r) (hne : ∀ r > 0, f r ≠ 0)
    (hc : ContinuousOn (fun r => g r / f r) (Ioi 0))
    (hi : IntegrableOn (fun r => g r / f r) (Ioc 0 1)) :
    ∃ c : ℂ, Tendsto f (𝓝[>] 0) (𝓝 c) ∧ c ≠ 0 := by
  let A : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, g t / f t
  have hA (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt A (g x / f x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mpr
        (hi.mono_set (Ioc_subset_Ioc_right hx.2.le))
    · exact hc.stronglyMeasurableAtFilter isOpen_Ioi x hx.1
    · exact hc.continuousAt (Ioi_mem_nhds hx.1)
  have hzero (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => f t / Complex.exp (A t)) 0 x := by
    refine ((hd x hx.1).div (hA x hx).cexp (Complex.exp_ne_zero _)).congr_deriv ?_
    have hxne := hne x hx.1
    field_simp
    ring
  obtain ⟨c, hconst⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hzero x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hzero x hx).deriv)
  have hA₀ : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
    have hcont : ContinuousOn A (Icc 0 1) := by
      simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
        intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
      mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self
    have heq : A 0 = 0 := by simp [A]
    exact heq ▸ (hcont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem hmem)
  refine ⟨c, ?_, ?_⟩
  · have ht : Tendsto (fun r => c * Complex.exp (A r)) (𝓝[>] 0) (𝓝 c) := by
      simpa using (Complex.continuous_exp.continuousAt.tendsto.comp hA₀).const_mul c
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact ((div_eq_iff (Complex.exp_ne_zero _)).mp (hconst x hx)).symm
  · obtain ⟨x, hx⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
    rw [← hconst x hx]
    exact div_ne_zero (hne x hx.1) (Complex.exp_ne_zero _)

/-- At zero ratio the Riccati right-hand side has the same norm as the factor
multiplying `y` in the derivative of the minus coefficient. -/
private lemma wkbMinusCoeff_norm_factor (s α : ℝ) (ℓ : ℕ) (E : ℂ) (r : ℝ) :
    let q : ℂ := wkbLocalK s α r
    let D := ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2 : ℝ) : ℂ) - E
    ‖-I / 2 * (D / q) * Complex.exp (I * (wkbPhase s α r : ℂ))‖ =
      ‖riccatiRHS s α ℓ E 0 r‖ := by
  intro q D
  have hinv : (Real.sqrt α)⁻¹ * r ^ (s / 2) = (wkbLocalK s α r)⁻¹ := by
    rw [wkbLocalK, inv_div, div_eq_mul_inv (r ^ (s / 2)), mul_comm]
  unfold riccatiRHS
  rw [hinv]
  simp [q, D, Complex.norm_exp, mul_assoc, div_eq_mul_inv]

/-- **Theorem 3.1(4).** For the radial Schrödinger system with `s > 2`, the minus
coefficient has a finite nonzero limit at the origin. The two coefficient
inequalities are the inputs supplied by positivity of the current. -/
theorem weyl_minus_coeff_convergence {s α : ℝ} (hs : 2 < s) (hα : 0 < α)
    (ℓ : ℕ) (E : ℂ) (u v : ℝ → ℂ)
    (hu : ∀ r > 0, HasDerivAt u (v r) r)
    (hv : ∀ r > 0, HasDerivAt v
      (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - α / r ^ s : ℝ) : ℂ) - E) * u r) r)
    (hy : ∀ r > 0, ‖wkbY s α u r‖ ≤ 2 * ‖wkbMinusCoeff s α u v r‖)
    (hne : ∀ r > 0, wkbMinusCoeff s α u v r ≠ 0) :
    ∃ c : ℂ, Tendsto (wkbMinusCoeff s α u v) (𝓝[>] 0) (𝓝 c) ∧ c ≠ 0 := by
  let D (r : ℝ) := ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2 : ℝ) : ℂ) - E
  let g (r : ℝ) := -I / 2 * (D r / (wkbLocalK s α r : ℂ)) *
    Complex.exp (I * (wkbPhase s α r : ℂ)) * wkbY s α u r
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt (wkbMinusCoeff s α u v) (g r) r :=
    hasDerivAt_wkbMinusCoeff hs hα hr (hu r hr) (hv r hr)
  have hc : ContinuousOn (fun r => g r / wkbMinusCoeff s α u v r) (Ioi 0) := by
    intro r hr
    have hrp : 0 < r := hr
    have hD : ContinuousAt D r := by
      unfold D
      fun_prop (disch := positivity)
    have hq := (coeff_wkbLocalK_deriv (s := s) (α := α) hrp).ofReal_comp.continuousAt
    have hqn := Complex.ofReal_ne_zero.mpr (coeff_wkbLocalK_pos (s := s) hα hrp).ne'
    have hφ := ((hasDerivAt_wkbPhase (α := α) hs hrp).ofReal_comp.const_mul I).cexp
    have hY := hasDerivAt_wkbY (s := s) hα hrp (hu r hrp)
    have hg : ContinuousAt g r :=
      ((continuousAt_const.mul (hD.div hq hqn)).mul hφ.continuousAt).mul hY.continuousAt
    exact (hg.div (hd r hrp).continuousAt (hne r hrp)).continuousWithinAt
  apply coeff_limit_of_integrable_quotient hd hne hc
  -- The integrable power comes from the fixed-energy Riccati estimate at zero ratio.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      ‖riccatiRHS s α ℓ E 0 r‖ ≤ C * r ^ (s / 2 - 2) :=
    ⟨_, (norm_riccatiRHS_le hα zero_lt_one ℓ E 0 (by simp)).2⟩
  have hp : IntegrableOn (fun r : ℝ => r ^ (s / 2 - 2)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hi : IntegrableOn (fun r : ℝ => 2 * (C * r ^ (s / 2 - 2))) (Ioc 0 1) :=
    ((hp.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul C).const_mul 2
  refine hi.mono' ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hne r hr.1))]
  unfold g D
  rw [norm_mul, wkbMinusCoeff_norm_factor]
  calc
    _ ≤ C * r ^ (s / 2 - 2) * (2 * ‖wkbMinusCoeff s α u v r‖) :=
      mul_le_mul (hC r hr) (hy r hr.1) (norm_nonneg _) ((norm_nonneg _).trans (hC r hr))
    _ = _ := by ring

end QuantumScattering

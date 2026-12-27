-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.RadialFlux

/-! # Recovering the high-energy limit from the current comparison -/

@[expose] public section
noncomputable section
open scoped Topology ComplexConjugate
open Filter
namespace QuantumScattering

/-- A comparison with a wave of slope m and the same initial value u.
Cancel the initial value only after establishing that it is nonzero. -/
theorem slope_comparison {u v m : ℂ} (hu : u ≠ 0) (b : ℝ)
    (h : ‖v * u - u * (m * u)‖ ≤ b * ((conj u * v).im + (conj u * (m * u)).im)) :
    ‖v / u - m‖ ≤ b * ((v / u).im + m.im) := by
  have hind (x : ℂ) : (conj u * x).im = (x / u).im * ‖u‖ ^ 2 := by
    have hx : conj u * x = (x / u) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      field_simp
    rw [hx, Complex.im_mul_ofReal]
  have hw : v * u - u * (m * u) = (v / u - m) * u ^ 2 := by field_simp
  rw [hw, norm_mul, norm_pow, hind v, hind (m * u), mul_div_cancel_right₀ _ hu,
    ← add_mul, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hu))

/-- The inequality contains the unknown logarithmic derivative on both sides.
For γ ≥ B the error term can be absorbed without any a priori growth bound. -/
theorem slope_error {m d : ℂ} {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ) (hb : B ≤ γ)
    (h : ‖d - m‖ ≤ B / (2 * γ) * (d.im + m.im)) :
    ‖d - m‖ ≤ (2 * B / γ) * m.im := by
  have hi := Complex.im_le_norm (d - m)
  rw [Complex.sub_im] at hi
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * γ)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  linarith only [h, mul_le_mul_of_nonneg_left hi hB,
    mul_le_mul_of_nonneg_right hb (norm_nonneg (d - m))]

theorem slope_tendsto {D : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B) (a : ℂ)
    (h : ∀ γ : ℝ, 0 < γ →
      let m := (Real.sqrt γ : ℂ) * a
      ‖D γ - m‖ ≤ B / (2 * γ) * ((D γ).im + m.im)) :
    Tendsto (fun γ => D γ / (Real.sqrt γ : ℂ)) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun γ : ℝ => (2 * B / γ) * a.im) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 2 * B)).div_atTop
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).mul_const a.im
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (0 : ℝ)] with γ hb hγ
  have hs := Real.sqrt_pos.mpr hγ
  have he := slope_error hB hγ hb (h γ hγ)
  rw [Complex.im_ofReal_mul] at he
  have hdiff : D γ / (Real.sqrt γ : ℂ) - a =
      (D γ - (Real.sqrt γ : ℂ) * a) / (Real.sqrt γ : ℂ) := by
    rw [sub_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
  rwa [mul_assoc, mul_comm a.im]

end QuantumScattering

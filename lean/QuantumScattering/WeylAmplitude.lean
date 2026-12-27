-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.WeylFromRadial
public import QuantumScattering.WeylCoefficients

/-! # Theorem 3.1, Step 5. Current and recovery in WKB coordinates -/

@[expose] public section

noncomputable section

namespace QuantumScattering

open scoped ComplexConjugate
open Complex (I)

variable {s α r : ℝ} {u v : ℝ → ℂ}

private lemma amplitude_wkbLocalK_pos (hα : 0 < α) (hr : 0 < r) :
    0 < wkbLocalK s α r :=
  div_pos (Real.sqrt_pos.mpr hα) (Real.rpow_pos_of_pos hr _)

/-- The opposite scalings in `Y` and `P` cancel, and the real shift leaves the
imaginary part unchanged. -/
private lemma current_wkbCoordinates (s : ℝ) (hα : 0 < α) (hr : 0 < r) (u v : ℝ → ℂ) :
    (conj (u r) * v r).im = (conj (wkbY s α u r) * wkbP s α u v r).im := by
  have hb := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (amplitude_wkbLocalK_pos (s := s) hα hr)).ne'
  have h : conj (wkbY s α u r) * wkbP s α u v r =
      conj (u r) * v r - ((s / (4 * r) : ℝ) : ℂ) * (u r * conj (u r)) := by
    rw [wkbY, wkbP, map_mul, Complex.conj_ofReal]
    field_simp
  rw [h, Complex.mul_conj, ← Complex.ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]

private lemma current_polarization (Y P : ℂ) :
    (conj Y * P).im = (‖Y - I * P‖ / 2) ^ 2 - (‖Y + I * P‖ / 2) ^ 2 := by
  rw [div_pow, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_add]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Exact flux identity at a positive radius. -/
theorem current_eq_wkbCoeff_norm_sq_sub (s : ℝ) (hα : 0 < α) (hr : 0 < r) (u v : ℝ → ℂ) :
    (conj (u r) * v r).im =
      ‖wkbMinusCoeff s α u v r‖ ^ 2 - ‖wkbPlusCoeff s α u v r‖ ^ 2 := by
  rw [current_wkbCoordinates s hα hr u v, current_polarization]
  simp [wkbMinusCoeff, wkbPlusCoeff, Complex.norm_exp]

/-- Recombining the two waves exactly recovers the rescaled radial solution. -/
theorem wkbY_eq_coeff_sum (s α : ℝ) (u v : ℝ → ℂ) (r : ℝ) :
    wkbY s α u r =
      wkbMinusCoeff s α u v r * Complex.exp (-(I * (wkbPhase s α r : ℂ))) +
      wkbPlusCoeff s α u v r * Complex.exp (I * (wkbPhase s α r : ℂ)) := by
  rw [wkbMinusCoeff, wkbPlusCoeff, Complex.exp_neg]
  have h := Complex.exp_ne_zero (I * (wkbPhase s α r : ℂ))
  field_simp
  ring

/-- Positive current forces the minus coefficient to dominate in modulus. -/
theorem norm_wkbPlusCoeff_lt_norm_wkbMinusCoeff (s : ℝ) (hα : 0 < α) (hr : 0 < r)
    (hj : 0 < (conj (u r) * v r).im) :
    ‖wkbPlusCoeff s α u v r‖ < ‖wkbMinusCoeff s α u v r‖ := by
  rw [current_eq_wkbCoeff_norm_sq_sub s hα hr u v] at hj
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_pos.mp hj)

/-- In particular the denominator of the WKB coefficient ratio is nonzero. -/
theorem wkbMinusCoeff_ne_zero (s : ℝ) (hα : 0 < α) (hr : 0 < r)
    (hj : 0 < (conj (u r) * v r).im) : wkbMinusCoeff s α u v r ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (norm_wkbPlusCoeff_lt_norm_wkbMinusCoeff s hα hr hj))

/-- The amplitude is bounded by twice the modulus of the minus coefficient. -/
theorem norm_wkbY_le_two_mul_norm_wkbMinusCoeff (s : ℝ) (hα : 0 < α) (hr : 0 < r)
    (hj : 0 < (conj (u r) * v r).im) : ‖wkbY s α u r‖ ≤ 2 * ‖wkbMinusCoeff s α u v r‖ := by
  rw [wkbY_eq_coeff_sum s α u v r, two_mul]
  refine (norm_add_le _ _).trans ?_
  simp [Complex.norm_exp, (norm_wkbPlusCoeff_lt_norm_wkbMinusCoeff s hα hr hj).le]

/-- Multiplication by `i r b / U`, with `b = √q`, sends `Y` to `i r q` and
`i P` to the negative shifted logarithmic derivative. -/
private lemma wkb_cayley_quotient (r s b U V : ℂ) (hr : r ≠ 0) (hb : b ≠ 0) (hu : U ≠ 0) :
    (b * U + I * ((V - s / (4 * r) * U) / b)) / (b * U - I * ((V - s / (4 * r) * U) / b)) =
      -((r * V / U - s / 4 - I * (r * b ^ 2)) / (r * V / U - s / 4 + I * (r * b ^ 2))) := by
  let f := I * (r * b / U)
  have hf : f ≠ 0 := mul_ne_zero Complex.I_ne_zero (div_ne_zero (mul_ne_zero hr hb) hu)
  have hY : f * (b * U) = I * (r * b ^ 2) := by
    dsimp only [f]
    field_simp
  have hP : f * (I * ((V - s / (4 * r) * U) / b)) = -(r * V / U - s / 4) := by
    dsimp only [f]
    rw [mul_mul_mul_comm I _ I, Complex.I_mul_I]
    field_simp
  rw [← mul_div_mul_left _ _ hf, mul_add f, mul_sub f, hY, hP, ← sub_eq_add_neg,
    sub_neg_eq_add, ← neg_sub (r * V / U - s / 4), neg_div, add_comm (I * (r * b ^ 2))]

/-- The phase-corrected exterior reflection equals the ratio of the two WKB
coefficients. Positive current implies both `u r ≠ 0` and `wkbMinusCoeff s α u v r ≠ 0`. -/
theorem powerRatio_eq_wkbPlusCoeff_div_wkbMinusCoeff (s : ℝ) (hα : 0 < α) (hr : 0 < r)
    (hj : 0 < (conj (u r) * v r).im) :
    powerRatio s α u v r = wkbPlusCoeff s α u v r / wkbMinusCoeff s α u v r := by
  have hu : u r ≠ 0 := by
    intro h
    simp [h] at hj
  have hq := amplitude_wkbLocalK_pos (s := s) hα hr
  have hb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have hb₂ : (Real.sqrt (wkbLocalK s α r) : ℂ) ^ 2 = (wkbLocalK s α r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  have hc : (wkbY s α u r + I * wkbP s α u v r) / (wkbY s α u r - I * wkbP s α u v r) =
      -powerExterior s α u v r := by
    unfold wkbY wkbP powerExterior shiftedCayleyExtScalar
    push_cast
    rw [← hb₂]
    exact wkb_cayley_quotient _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hr.ne') hb hu
  rw [powerRatio, wkbPlusCoeff, wkbMinusCoeff, div_div_div_cancel_right₀ two_ne_zero,
    mul_div_mul_comm, hc, ← Complex.exp_sub,
    show -(I * (wkbPhase s α r : ℂ)) - I * (wkbPhase s α r : ℂ) =
      -(2 * I * (wkbPhase s α r : ℂ)) by ring, neg_mul, mul_neg]

end QuantumScattering

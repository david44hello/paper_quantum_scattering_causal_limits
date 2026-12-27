-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.RadialFlux
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Theorem 3.1, Step 2. Free outgoing solution for the Wronskian comparison -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace QuantumScattering

/-- At energy `iγ` with `γ > 0`, the root of `-iγ` with negative real part. -/
def freeSlope (γ : ℝ) : ℂ :=
  (Real.sqrt γ : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 + Complex.I))

theorem freeSlope_im (γ : ℝ) : (freeSlope γ).im = Real.sqrt γ / Real.sqrt 2 := by
  rw [freeSlope, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  simp [div_eq_mul_inv]

theorem freeSlope_sq {γ : ℝ} (hγ : 0 ≤ γ) : freeSlope γ ^ 2 = -((γ : ℂ) * Complex.I) := by
  rw [freeSlope, mul_pow, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hγ,
    ← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, add_sq, Complex.I_sq]
  ring

/-- The decaying free solution matching `w` at `R`, together with its derivative. -/
theorem free_outgoing {γ : ℝ} (hγ : 0 < γ) (R : ℝ) (w : ℂ) :
    ∃ f g : ℝ → ℂ, (∀ r > 0, HasDerivAt f (g r) r) ∧
      (∀ r > 0, HasDerivAt g ((-((γ : ℂ) * Complex.I)) * f r) r) ∧
      Tendsto f atTop (𝓝 0) ∧ Tendsto g atTop (𝓝 0) ∧
      f R = w ∧ g R = freeSlope γ * w := by
  let phase : ℝ → ℂ := fun r => ((r - R : ℝ) : ℂ) * freeSlope γ
  let f : ℝ → ℂ := fun r => w * Complex.exp (phase r)
  have hf (r : ℝ) : HasDerivAt f (freeSlope γ * f r) r := by
    have hd := ((hasDerivAt_id' r).sub_const R).ofReal_comp.mul_const (freeSlope γ)
    refine (hd.cexp.const_mul w).congr_deriv ?_
    rw [Complex.ofReal_one, one_mul, ← mul_assoc, mul_comm _ (freeSlope γ)]
  have hneg : (freeSlope γ).re < 0 := by
    rw [freeSlope, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hγ)
      (mul_neg_of_pos_of_neg (by positivity) (by simp))
  have hexp : Tendsto (fun r => Complex.exp (phase r)) atTop (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    simp only [phase, Complex.re_ofReal_mul, sub_eq_add_neg]
    exact (tendsto_atTop_add_const_right atTop (-R) tendsto_id).atTop_mul_const_of_neg hneg
  have hlim : Tendsto f atTop (𝓝 0) := by simpa only [mul_zero] using hexp.const_mul w
  have hR : f R = w := by simp [f, phase]
  refine ⟨f, fun r => freeSlope γ * f r, fun r _ => hf r, ?_, hlim, ?_, hR, ?_⟩
  · intro r _
    refine ((hf r).const_mul (freeSlope γ)).congr_deriv ?_
    rw [← mul_assoc, ← sq, freeSlope_sq hγ.le]
  · simpa only [mul_zero] using hlim.const_mul (freeSlope γ)
  · exact congrArg (freeSlope γ * ·) hR

end QuantumScattering

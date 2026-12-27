-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.RadialFlux
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Theorem 3.1, Step 2 — comparison with a free solution at imaginary energy -/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set

namespace QuantumScattering

/-- For a bounded real potential, the sum of the two radial currents controls the
Wronskian of a decaying solution and a decaying free solution at energy `iγ`. -/
theorem jost_compare {R B γ : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hγ : 0 < γ)
    (V : ℝ → ℝ) (hV : ∀ r ≥ R, |V r| ≤ B) (u v f g : ℝ → ℂ)
    (hu : ∀ r > 0, HasDerivAt u (v r) r)
    (hv : ∀ r > 0, HasDerivAt v (((V r : ℂ) - (γ : ℂ) * Complex.I) * u r) r)
    (hf : ∀ r > 0, HasDerivAt f (g r) r)
    (hg : ∀ r > 0, HasDerivAt g ((-((γ : ℂ) * Complex.I)) * f r) r)
    (tu : Tendsto u atTop (𝓝 0)) (tv : Tendsto v atTop (𝓝 0))
    (tf : Tendsto f atTop (𝓝 0)) (tg : Tendsto g atTop (𝓝 0)) :
    ‖v R * f R - u R * g R‖ ≤ B / (2 * γ) * (radialCurrent u v R + radialCurrent f g R) := by
  let W (r : ℝ) := v r * f r - u r * g r
  let C (r : ℝ) := radialCurrent u v r + radialCurrent f g r
  let S (r : ℝ) := ‖u r‖ ^ 2 + ‖f r‖ ^ 2
  let D (r : ℝ) := B / (2 * γ) * (C R - C r)
  have hW (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun t => W t - W R) ((V r : ℂ) * u r * f r) r := by
    refine ((((hv r hr).mul (hf r hr)).sub ((hu r hr).mul (hg r hr))).sub_const
      (W R)).congr_deriv ?_
    ring
  have hD (r : ℝ) (hr : 0 < r) : HasDerivAt D (B / 2 * S r) r := by
    have hfree : HasDerivAt g ((((0 : ℝ) : ℂ) - (γ : ℂ) * Complex.I) * f r) r := by
      simpa only [Complex.ofReal_zero, zero_sub] using hg r hr
    have hC : HasDerivAt C (-γ * S r) r := by
      simpa only [S, mul_add, Complex.im_ofReal_mul, Complex.I_im, mul_one] using!
        (hasDerivAt_radialCurrent (hu r hr) (hv r hr)).add
          (hasDerivAt_radialCurrent (hf r hr) hfree)
    refine ((hC.const_sub (C R)).const_mul (B / (2 * γ))).congr_deriv ?_
    rw [neg_mul, neg_neg, ← mul_assoc, div_mul_eq_div_div, div_mul_cancel₀ _ hγ.ne']
  have hbound (r : ℝ) (hr : R ≤ r) : ‖(V r : ℂ) * u r * f r‖ ≤ B / 2 * S r := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ B * ‖u r‖ * ‖f r‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hV r hr) (norm_nonneg _))
          (norm_nonneg _)
      _ = B / 2 * (2 * ‖u r‖ * ‖f r‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (two_mul_le_add_sq _ _) (div_nonneg hB zero_le_two)
  have tW : Tendsto W atTop (𝓝 0) := by
    simpa only [zero_mul, sub_zero] using (tv.mul tf).sub (tu.mul tg)
  have tC : Tendsto C atTop (𝓝 0) := by
    simpa only [mul_zero, Complex.zero_im, add_zero] using!
      ((Complex.continuous_im.tendsto _).comp (tu.conj.mul tv)).add
        ((Complex.continuous_im.tendsto _).comp (tf.conj.mul tg))
  have tL : Tendsto (fun r => ‖W r - W R‖) atTop (𝓝 ‖W R‖) := by
    simpa only [zero_sub, norm_neg] using (tW.sub_const (W R)).norm
  have tD : Tendsto D atTop (𝓝 (B / (2 * γ) * C R)) := by
    simpa only [sub_zero] using (tC.const_sub (C R)).const_mul (B / (2 * γ))
  refine le_of_tendsto_of_tendsto tL tD ?_
  filter_upwards [eventually_ge_atTop R] with r hr
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := R) (b := r)
    (f := fun t => W t - W R) (f' := fun t => (V t : ℂ) * u t * f t)
    (B := D) (B' := fun t => B / 2 * S t)
    (fun t ht => (hW t (hR.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hW t (hR.trans_le ht.1)).hasDerivWithinAt)
    (by simp [D])
    (fun t ht => (hD t (hR.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hD t (hR.trans_le ht.1)).hasDerivWithinAt)
    (fun t ht => hbound t ht.1) (right_mem_Icc.mpr hr)

end QuantumScattering

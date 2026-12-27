-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.WeakRobin

/-! # Bounded resolvent factors of the passive Schur form

At a fixed energy of imaginary part `γ > 0`, the bounded form represented by
`C` controls both resolvent factors even when the coupling `B` is unbounded.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Complex (I)
namespace QuantumScattering

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

omit [CompleteSpace Q] in
private lemma schur_contraction_iff (D : Q →L[ℂ] Q) {γ : ℝ} (hγ : 0 < γ) :
    ‖(1 : Q →L[ℂ] Q) + (Complex.ofReal (2 * γ) * I) • D‖ ≤ 1 ↔
      ∀ f, γ * ‖D f‖ ^ 2 ≤ (⟪f, D f⟫_ℂ).im := by
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  apply forall_congr'
  intro f
  have hsq : ‖f + (Complex.ofReal (2 * γ) * I) • D f‖ ^ 2 =
      ‖f‖ ^ 2 + 4 * γ * (γ * ‖D f‖ ^ 2 - (⟪f, D f⟫_ℂ).im) := by
    rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right, norm_smul,
      norm_mul, Complex.norm_I, Complex.norm_of_nonneg (show 0 ≤ 2 * γ by positivity),
      Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  change ‖f + (Complex.ofReal (2 * γ) * I) • D f‖ ≤ 1 * ‖f‖ ↔ _
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq,
    add_le_iff_nonpos_right, ← mul_zero (4 * γ), mul_le_mul_iff_right₀ (by positivity),
    sub_nonpos]

/-- Taking the adjoint of the contraction `1 + 2iγ D` gives the same estimate
for `D.adjoint` with the original imaginary part on the right. -/
theorem schur_adjoint_bound (D : Q →L[ℂ] Q) {γ : ℝ} (hγ : 0 < γ)
    (hD : ∀ f, γ * ‖D f‖ ^ 2 ≤ (⟪f, D f⟫_ℂ).im) (f : Q) :
    γ * ‖D.adjoint f‖ ^ 2 ≤ (⟪f, D f⟫_ℂ).im := by
  have h := (schur_contraction_iff D hγ).mpr hD
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint, map_add,
    ContinuousLinearMap.adjoint_one, map_smulₛₗ, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_smul, ← smul_neg] at h
  have hf := (schur_contraction_iff (-D.adjoint) hγ).mp h f
  change γ * ‖-D.adjoint f‖ ^ 2 ≤ (⟪f, -D.adjoint f⟫_ℂ).im at hf
  rw [norm_neg, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (D f) f, Complex.neg_im, Complex.conj_im, neg_neg] at hf
  exact hf

/-- Both factors of the Schur form are bounded by `√(‖C‖ / γ)` on the form
space. Only the algebraic linearity of the coupling is required. -/
theorem schur_resolvent_factors (D : Q →L[ℂ] Q) {γ : ℝ} (hγ : 0 < γ)
    (hD : ∀ f, γ * ‖D f‖ ^ 2 ≤ (⟪f, D f⟫_ℂ).im)
    (B : V →ₗ[ℂ] Q) (C : V →L[ℂ] V)
    (hC : ∀ x y, ⟪x, C y⟫_ℂ = ⟪B x, D (B y)⟫_ℂ) :
    ∃ X Y : V →L[ℂ] Q, (∀ x, X x = D (B x)) ∧ (∀ x, Y x = D.adjoint (B x)) := by
  have bound (x : V) (q : Q) (hq : γ * ‖q‖ ^ 2 ≤ (⟪B x, D (B x)⟫_ℂ).im) :
      ‖q‖ ≤ Real.sqrt (‖C‖ / γ) * ‖x‖ := by
    rw [← hC x x] at hq
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm _ γ]
    calc
      γ * ‖q‖ ^ 2 ≤ (⟪x, C x⟫_ℂ).im := hq
      _ ≤ ‖⟪x, C x⟫_ℂ‖ := Complex.im_le_norm _
      _ ≤ ‖x‖ * ‖C x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖C‖ * ‖x‖) := mul_le_mul_of_nonneg_left (C.le_opNorm x) (norm_nonneg _)
      _ = ‖C‖ * ‖x‖ ^ 2 := by ring
  exact ⟨(D.toLinearMap.comp B).mkContinuous (Real.sqrt (‖C‖ / γ))
      (fun x => bound x _ (hD (B x))),
    (D.adjoint.toLinearMap.comp B).mkContinuous (Real.sqrt (‖C‖ / γ))
      (fun x => bound x _ (schur_adjoint_bound D hγ hD (B x))),
    fun _ => rfl, fun _ => rfl⟩

end QuantumScattering

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.SchurAnalytic

/-! # Schur forms with a densely defined coupling -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace QuantumScattering

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- Nonnegativity of the imaginary part on a dense domain implies it on all of V. -/
lemma dense_schur_pos (S : Submodule ℂ V) (hd : Dense (S : Set V))
    (C : V →L[ℂ] V) (h : ∀ x : S, 0 ≤ (⟪(x : V), C (x : V)⟫_ℂ).im) :
    ∀ x : V, 0 ≤ (⟪x, C x⟫_ℂ).im := by
  intro x
  refine hd.induction (fun y hy => h ⟨y, hy⟩) ?_ x
  exact isClosed_le continuous_const (Complex.continuous_im.comp (continuous_id.inner C.continuous))

private lemma dense_schur_ext (S : Submodule ℂ V) (hd : Dense (S : Set V))
    {A A' : V →L[ℂ] V}
    (h : ∀ x y : S, ⟪(x : V), A (y : V)⟫_ℂ = ⟪(x : V), A' (y : V)⟫_ℂ) :
    A = A' := by
  refine ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span) ?_
  exact fun y hy => hd.eq_of_inner_right ℂ fun x hx => h ⟨x, hx⟩ ⟨y, hy⟩

variable [CompleteSpace V] [CompleteSpace Q]

/-- The bounded Schur form is holomorphic in operator norm when the coupling is
defined on a dense submodule and both resolvent factors extend to bounded maps on V. -/
theorem dense_schur_form_analytic (S : Submodule ℂ V) (hd : Dense (S : Set V))
    (B : S →ₗ[ℂ] Q) (C : ℂ → V →L[ℂ] V) (D : ℂ → Q →L[ℂ] Q)
    (hC : ∀ z : ℂ, 0 < z.im → ∀ x y : S,
      ⟪(x : V), C z (y : V)⟫_ℂ = ⟪B x, D z (B y)⟫_ℂ)
    (hres : ∀ z w : ℂ, 0 < z.im → 0 < w.im → D z - D w = (z - w) • (D z * D w))
    (hhol : DifferentiableOn ℂ D {z : ℂ | 0 < z.im})
    (hXY : ∀ w : ℂ, 0 < w.im → ∃ X Y : V →L[ℂ] Q,
      (∀ x : S, X (x : V) = D w (B x)) ∧ (∀ x : S, Y (x : V) = (D w).adjoint (B x))) :
    DifferentiableOn ℂ C {z : ℂ | 0 < z.im} := by
  intro w hw
  obtain ⟨X, Y, hX, hY⟩ := hXY w hw
  have hΔ : DifferentiableOn ℂ (fun z => z - w) {z : ℂ | 0 < z.im} :=
    differentiableOn_id.sub_const w
  have hcomp := (differentiableOn_const Y.adjoint).clm_comp
    (hhol.clm_comp (differentiableOn_const X))
  have hf := (differentiableOn_const (C w)).add
    (hΔ.smul ((differentiableOn_const (Y.adjoint.comp X)).add (hΔ.smul hcomp)))
  refine hf.congr (f₁ := C) ?_ w hw
  intro z hz
  -- Apply the resolvent identity in both orders to put D w on both sides of D z.
  have hrev : D z - D w = (z - w) • (D w * D z) := by
    rw [← neg_sub (D w) (D z), hres w z hw hz, ← neg_smul, neg_sub]
  refine dense_schur_ext S hd fun x y => ?_
  have h₁ : D z (B y) = D w (B y) + (z - w) • D z (D w (B y)) :=
    DFunLike.congr_fun (sub_eq_iff_eq_add'.mp (hres z w hz hw)) (B y)
  have h₂ : D z (D w (B y)) = D w (D w (B y)) + (z - w) • D w (D z (D w (B y))) :=
    DFunLike.congr_fun (sub_eq_iff_eq_add'.mp hrev) (D w (B y))
  change ⟪(x : V), C z (y : V)⟫_ℂ = ⟪(x : V), C w (y : V) +
    (z - w) • (Y.adjoint (X y) + (z - w) • Y.adjoint (D z (X y)))⟫_ℂ
  rw [hC z hz, h₁, h₂]
  simp only [inner_add_right, inner_smul_right, hC w hw, ContinuousLinearMap.adjoint_inner_right,
    hX, hY, ContinuousLinearMap.adjoint_inner_left]

end QuantumScattering

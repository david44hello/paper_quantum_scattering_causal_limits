-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.WeakRobin

/-! # Holomorphy of the closed-channel Schur form -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace QuantumScattering

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

-- Apply the resolvent identity in both orders to put the fixed resolvent T
-- on both sides of the varying resolvent S in the remainder.
omit [CompleteSpace Q] in
private lemma schur_resolvent_expansion {z w : ℂ} {S T : Q →L[ℂ] Q}
    (hst : S - T = (z - w) • (S * T)) (hts : T - S = (w - z) • (T * S)) (q : Q) :
    S q = T q + (z - w) • T (T q) + (z - w) ^ 2 • T (S (T q)) := by
  have hrev : S - T = (z - w) • (T * S) := by
    rw [← neg_sub T S, hts, ← neg_smul, neg_sub]
  have h₁ : S q = T q + (z - w) • S (T q) :=
    DFunLike.congr_fun (sub_eq_iff_eq_add'.mp hst) q
  have h₂ : S (T q) = T (T q) + (z - w) • T (S (T q)) :=
    DFunLike.congr_fun (sub_eq_iff_eq_add'.mp hrev) (T q)
  conv_lhs => rw [h₁, h₂, smul_add, smul_smul]
  rw [sq, add_assoc]

/-- The Schur form is holomorphic in operator norm. The coupling B may be
unbounded, provided its compositions with the resolvent and its adjoint are bounded. -/
theorem schur_form_analytic (B : V →ₗ[ℂ] Q) (C : ℂ → V →L[ℂ] V) (D : ℂ → Q →L[ℂ] Q)
    (hC : ∀ z : ℂ, 0 < z.im → ∀ x y, ⟪x, C z y⟫_ℂ = ⟪B x, D z (B y)⟫_ℂ)
    (hres : ∀ z w : ℂ, 0 < z.im → 0 < w.im → D z - D w = (z - w) • (D z * D w))
    (hhol : DifferentiableOn ℂ D {z : ℂ | 0 < z.im})
    (hXY : ∀ w : ℂ, 0 < w.im → ∃ X Y : V →L[ℂ] Q,
      (∀ x, X x = D w (B x)) ∧ (∀ x, Y x = (D w).adjoint (B x))) :
    DifferentiableOn ℂ C {z : ℂ | 0 < z.im} := by
  intro w hw
  obtain ⟨X, Y, hX, hY⟩ := hXY w hw
  have hΔ : DifferentiableOn ℂ (fun z => z - w) {z : ℂ | 0 < z.im} :=
    differentiableOn_id.sub_const w
  have hcomp := (differentiableOn_const Y.adjoint).clm_comp
    (hhol.clm_comp (differentiableOn_const X))
  have hf := ((differentiableOn_const (C w)).add
    (hΔ.smul_const (Y.adjoint.comp X))).add ((hΔ.pow 2).smul hcomp)
  refine hf.congr (f₁ := C) ?_ w hw
  intro z hz
  ext y
  refine ext_inner_left ℂ fun x => ?_
  change ⟪x, C z y⟫_ℂ = ⟪x, C w y + (z - w) • Y.adjoint (X y) +
    (z - w) ^ 2 • Y.adjoint (D z (X y))⟫_ℂ
  rw [hC z hz, schur_resolvent_expansion (hres z w hz hw) (hres w z hw hz) (B y)]
  simp only [inner_add_right, inner_smul_right, hC w hw, ContinuousLinearMap.adjoint_inner_right,
    hX, hY, ContinuousLinearMap.adjoint_inner_left]

end QuantumScattering

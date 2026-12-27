-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.SchurBounds

/-! # Bounded Schur resolvent factors on a dense domain -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace QuantumScattering

/-- If the Schur form on a dense submodule is represented by `C` on `V`, both
resolvent factors extend continuously to `V`. The coupling `B` need only be
linear on its domain, and `C` need not preserve that domain. -/
theorem dense_schur_resolvent_factors
    {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (S : Submodule ℂ V) (hd : Dense (S : Set V))
    (D : Q →L[ℂ] Q) {γ : ℝ} (hγ : 0 < γ)
    (hD : ∀ f, γ * ‖D f‖ ^ 2 ≤ (⟪f, D f⟫_ℂ).im)
    (B : S →ₗ[ℂ] Q) (C : V →L[ℂ] V)
    (hC : ∀ x y : S, ⟪(x : V), C (y : V)⟫_ℂ = ⟪B x, D (B y)⟫_ℂ) :
    ∃ X Y : V →L[ℂ] Q, (∀ x : S, X (x : V) = D (B x)) ∧
      (∀ x : S, Y (x : V) = D.adjoint (B x)) := by
  have factor (T : Q →L[ℂ] Q) (hT : ∀ f, γ * ‖T f‖ ^ 2 ≤ (⟪f, D f⟫_ℂ).im) :
      ∃ X : V →L[ℂ] Q, ∀ x : S, X (x : V) = T (B x) := by
    have bound (x : S) : ‖T (B x)‖ ≤ Real.sqrt (‖C‖ / γ) * ‖(x : V)‖ := by
      have hx := hT (B x)
      rw [← hC x x] at hx
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
        div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm _ γ]
      calc
        γ * ‖T (B x)‖ ^ 2 ≤ (⟪(x : V), C x⟫_ℂ).im := hx
        _ ≤ ‖⟪(x : V), C x⟫_ℂ‖ := Complex.im_le_norm _
        _ ≤ ‖(x : V)‖ * ‖C x‖ := norm_inner_le_norm _ _
        _ ≤ ‖(x : V)‖ * (‖C‖ * ‖(x : V)‖) :=
          mul_le_mul_of_nonneg_left (C.le_opNorm x) (norm_nonneg _)
        _ = ‖C‖ * ‖(x : V)‖ ^ 2 := by ring
    let F : S →L[ℂ] Q := (T.toLinearMap.comp B).mkContinuous (Real.sqrt (‖C‖ / γ)) bound
    have hden : DenseRange S.subtypeL := hd.denseRange_subtypeVal
    exact ⟨F.extend S.subtypeL, F.extend_eq hden isUniformEmbedding_subtypeVal.isUniformInducing⟩
  obtain ⟨X, hX⟩ := factor D hD
  obtain ⟨Y, hY⟩ := factor D.adjoint (schur_adjoint_bound D hγ hD)
  exact ⟨X, Y, hX, hY⟩

end QuantumScattering

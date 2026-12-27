-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.WeakScalar
public import QuantumScattering.ClosedResolvent
public import QuantumScattering.DenseSchurBounds
public import QuantumScattering.DenseSchurAnalytic

/-!
# An interior with closed channels

V is the energy space for the entrance channel, Q the closed-channel space.
The form representation uses the Riesz map on V. K₀ and M represent the
entrance energy and mass. The potentially unbounded closed-channel Hamiltonian
is specified by its graph. The coupling B is linear on a dense core of V. We assume a
bounded form C for the Schur term and the relative form estimate at each
energy, without assuming a bounded coupling, a bounded Dirichlet-to-Neumann
operator, or analytic dependence of C.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace QuantumScattering

structure CoupledCore (V Q : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  K₀ : V →L[ℂ] V
  M : V →L[ℂ] V
  domain : Submodule ℂ V
  dense : Dense (domain : Set V)
  B : domain →ₗ[ℂ] Q
  G : Submodule ℂ (Q × Q)
  C : ℂ → V →L[ℂ] V
  mass : ∀ x, (⟪x, M x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪x, M x⟫_ℂ).re
  entrance : ∀ x, (⟪x, K₀ x⟫_ℂ).im ≤ 0
  closed : ∀ x y, (x, y) ∈ G → (⟪x, y⟫_ℂ).im ≤ 0
  maximal : ∀ z : ℂ, 0 < z.im → ∀ f : Q, ∃ x, (x, f + z • x) ∈ G
  schur : ∀ z : ℂ, 0 < z.im → ∀ (x y : domain) (q : Q), (q, B y + z • q) ∈ G →
    ⟪(x : V), C z (y : V)⟫_ℂ = ⟪B x, q⟫_ℂ
  lower : ∀ z : ℂ, 0 < z.im → ∃ δ g : ℝ, 0 < δ ∧
    ∀ x, δ * ‖x‖ ^ 2 ≤ (⟪x, (K₀ - C z) x⟫_ℂ).re + g * (⟪x, M x⟫_ℂ).re

namespace CoupledCore
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (P : CoupledCore V Q)

/-- The analyticity and passivity of the Schur term follow from the graph
and the relative form hypotheses, including for infinite-dimensional Q. -/
theorem schur_law :
    DifferentiableOn ℂ P.C {z : ℂ | 0 < z.im} ∧
    ∀ z : ℂ, 0 < z.im → ∀ x, 0 ≤ (⟪x, P.C z x⟫_ℂ).im := by
  obtain ⟨D, hD, hi, hres, hh⟩ := closed_resolvent P.G P.closed P.maximal
  have hC (z : ℂ) (hz : 0 < z.im) (x y : P.domain) :
      ⟪(x : V), P.C z (y : V)⟫_ℂ = ⟪P.B x, D z (P.B y)⟫_ℂ :=
    P.schur z hz x y _ (hD z hz _)
  refine ⟨dense_schur_form_analytic P.domain P.dense P.B P.C D hC hres hh ?_, ?_⟩
  · exact fun w hw => dense_schur_resolvent_factors P.domain P.dense (D w) hw (hi w hw) P.B (P.C w) (hC w hw)
  intro z hz
  apply dense_schur_pos P.domain P.dense
  intro x
  rw [hC z hz]
  exact (mul_nonneg hz.le (sq_nonneg _)).trans (hi z hz _)

/-- Elimination of the closed channel yields the passive form used in both
the weak Robin and the scalar Dirichlet problems. -/
def effective : PassiveForm V where
  K z := P.K₀ - P.C z
  M := P.M
  mass := P.mass
  analytic := (differentiableOn_const _).sub P.schur_law.1
  passive := by
    intro z hz x
    change (⟪x, P.K₀ x - P.C z x⟫_ℂ).im ≤ 0
    rw [inner_sub_right, Complex.sub_im]
    exact sub_nonpos.mpr ((P.entrance x).trans (P.schur_law.2 z hz x))
  lower := P.lower

end CoupledCore
end QuantumScattering

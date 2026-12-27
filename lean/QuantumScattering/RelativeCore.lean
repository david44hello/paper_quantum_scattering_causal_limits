-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.CoupledCore

/-!
# Relative form bounds for the passive interior of Theorem 3.1

The squared energy norm is controlled by the kinetic and mass forms. At each energy
in the upper half-plane, a total relative bound below one leaves a positive
kinetic coefficient after elimination of the closed channel.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace QuantumScattering

namespace RelativeCore
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- At a fixed energy, add the separate perturbation and Schur bounds. -/
theorem relative_of_separate {T U M C : V →L[ℂ] V} {aU bU aC bC : ℝ}
    (haU : 0 ≤ aU) (haC : 0 ≤ aC) (ha : aU + aC < 1)
    (hU : ∀ x, |(⟪x, U x⟫_ℂ).re| ≤ aU * (⟪x, T x⟫_ℂ).re + bU * (⟪x, M x⟫_ℂ).re)
    (hC : ∀ x, |(⟪x, C x⟫_ℂ).re| ≤ aC * (⟪x, T x⟫_ℂ).re + bC * (⟪x, M x⟫_ℂ).re) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ x, |(⟪x, U x⟫_ℂ).re| + |(⟪x, C x⟫_ℂ).re| ≤
      a * (⟪x, T x⟫_ℂ).re + b * (⟪x, M x⟫_ℂ).re := by
  refine ⟨aU + aC, bU + bC, add_nonneg haU haC, ha, fun x => ?_⟩
  rw [add_mul, add_mul, add_add_add_comm]
  exact add_le_add (hU x) (hC x)

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (P : RelativeCore V Q)

/-- The kinetic form contributes no imaginary part. -/
theorem entrance (x : V) : (⟪x, (P.T + P.U) x⟫_ℂ).im ≤ 0 := by
  change (⟪x, P.T x + P.U x⟫_ℂ).im ≤ 0
  rw [inner_add_right, Complex.add_im, (P.kinetic x).1, zero_add]
  exact P.dissipative x

/-- The mass shift `b + (1 - a)` gives the coefficient `1 - a` on the squared energy norm. -/
theorem lower (z : ℂ) (hz : 0 < z.im) :
    ∃ δ g : ℝ, 0 < δ ∧ ∀ x, δ * ‖x‖ ^ 2 ≤
      (⟪x, (P.T + P.U - P.C z) x⟫_ℂ).re + g * (⟪x, P.M x⟫_ℂ).re := by
  obtain ⟨a, b, _, ha, hbound⟩ := P.relative z hz
  have hδ : 0 < 1 - a := sub_pos.mpr ha
  refine ⟨1 - a, b + (1 - a), hδ, fun x => ?_⟩
  change _ ≤ (⟪x, P.T x + P.U x - P.C z x⟫_ℂ).re + _
  rw [inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re]
  apply (mul_le_mul_of_nonneg_left (P.energy x) hδ.le).trans
  linarith only [hbound x, neg_le_abs (⟪x, P.U x⟫_ℂ).re, le_abs_self (⟪x, P.C z x⟫_ℂ).re]

/-- Use the relative form estimate to supply the lower bound in `CoupledCore`. -/
def core : CoupledCore V Q where
  K₀ := P.T + P.U
  M := P.M
  domain := P.domain
  dense := P.dense
  B := P.B
  G := P.G
  C := P.C
  mass := P.mass
  entrance := P.entrance
  closed := P.closed
  maximal := P.maximal
  schur := P.schur
  lower := P.lower

end RelativeCore
end QuantumScattering

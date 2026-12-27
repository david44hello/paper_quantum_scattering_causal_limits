-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.CoupledCore

/-!
# Physical normalization of the weak radial graph in Theorem 3.1

Here `u` is the bulk field, `t u` its physical trace and `v` its outward
normal derivative. The radial field is the product of the radius and the
bulk field. Its trace is `R • t u` and its radial derivative is `t u + R • v`.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace QuantumScattering

variable {V Y Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

namespace PassiveForm
variable [CompleteSpace V] [CompleteSpace Y] (P : PassiveForm V) (t : V →L[ℂ] Y)

/-- The Green pairing for the bulk form multiplied by `R` is precisely the
adjoint equation in the radial graph, for the *same* interior field `u`.
The boundary shift cancels the undifferentiated trace in the product rule. -/
theorem radial_green_iff (R : ℝ) (z : ℂ) (u : V) (v : Y) :
    (∀ w : V, ⟪w, P.A z u⟫_ℂ = (R : ℂ) ^ 3 * ⟪t w, v⟫_ℂ) ↔
      P.A z u = -((R : ℂ) • t).adjoint
        ((R : ℂ) • t u + -(R : ℂ) • (t u + (R : ℂ) • v)) := by
  have pair (w : V) :
      ⟪w, -((R : ℂ) • t).adjoint
        ((R : ℂ) • t u + -(R : ℂ) • (t u + (R : ℂ) • v))⟫_ℂ =
          (R : ℂ) ^ 3 * ⟪t w, v⟫_ℂ := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    change -⟪(R : ℂ) • t w, _⟫_ℂ = _
    simp only [inner_smul_left, Complex.conj_ofReal, inner_add_right, inner_smul_right]
    ring
  constructor
  · exact fun h => ext_inner_left ℂ fun w => (h w).trans (pair w).symm
  · intro h w
    rw [h, pair]

/-- The Dirichlet trace and negative radius times the radial derivative
belong to the weak graph with the surface factor absorbed into the trace. -/
theorem radial_graph_of_green (R : ℝ) (z : ℂ) (u : V) (v : Y)
    (hgreen : ∀ w : V, ⟪w, P.A z u⟫_ℂ = (R : ℂ) ^ 3 * ⟪t w, v⟫_ℂ) :
    P.Graph ((R : ℂ) • t) z ((R : ℂ) • t u) (-(R : ℂ) • (t u + (R : ℂ) • v)) :=
  ⟨u, rfl, (P.radial_green_iff t R z u v).mp hgreen⟩

end PassiveForm

namespace CoupledCore
variable (P : CoupledCore V Q) {R : ℝ}

/-- Multiply the bulk form by the positive radius. Each occurrence of the
coupling in the Schur pairing contributes a square root of the radius.
The closed-channel graph and its range condition stay unchanged. -/
def radialScale (hR : 0 < R) : CoupledCore V Q where
  K₀ := (R : ℂ) • P.K₀
  M := (R : ℂ) • P.M
  domain := P.domain
  dense := P.dense
  B := (Real.sqrt R : ℂ) • P.B
  G := P.G
  C z := (R : ℂ) • P.C z
  mass := by
    intro x
    change (⟪x, (R : ℂ) • P.M x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪x, (R : ℂ) • P.M x⟫_ℂ).re
    rw [inner_smul_right, Complex.im_ofReal_mul, Complex.re_ofReal_mul, (P.mass x).1, mul_zero]
    exact ⟨rfl, mul_nonneg hR.le (P.mass x).2⟩
  entrance := by
    intro x
    change (⟪x, (R : ℂ) • P.K₀ x⟫_ℂ).im ≤ 0
    rw [inner_smul_right, Complex.im_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hR.le (P.entrance x)
  closed := P.closed
  maximal := P.maximal
  schur := by
    intro z hz x y q hq
    change ⟪(x : V), (R : ℂ) • P.C z (y : V)⟫_ℂ = ⟪(Real.sqrt R : ℂ) • P.B x, q⟫_ℂ
    have h := P.schur z hz ((Real.sqrt R : ℂ) • x) ((Real.sqrt R : ℂ) • y) q
      (by rw [map_smul]; exact hq)
    simpa only [Submodule.coe_smul_of_tower, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hR.le] using h
  lower := by
    intro z hz
    obtain ⟨δ, g, hδ, hlow⟩ := P.lower z hz
    refine ⟨R * δ, g, mul_pos hR hδ, fun x => ?_⟩
    change _ ≤ (⟪x, (R : ℂ) • P.K₀ x - (R : ℂ) • P.C z x⟫_ℂ).re +
      g * (⟪x, (R : ℂ) • P.M x⟫_ℂ).re
    rw [← smul_sub, inner_smul_right, inner_smul_right, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, mul_left_comm g R, ← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlow x) hR.le

variable [CompleteSpace V] [CompleteSpace Q]

/-- Scaling commutes with elimination of the closed channel and the mass shift. -/
theorem radialScale_pair (hR : 0 < R) (z : ℂ) (w u : V) :
    ⟪w, (P.radialScale hR).effective.A z u⟫_ℂ = (R : ℂ) * ⟪w, P.effective.A z u⟫_ℂ := by
  change ⟪w, (R : ℂ) • P.K₀ u - (R : ℂ) • P.C z u - z • (R : ℂ) • P.M u⟫_ℂ = _
  rw [smul_comm z (R : ℂ), ← smul_sub, ← smul_sub, inner_smul_right]
  rfl

variable (t : V →L[ℂ] Y)

/-- The ordinary Green identity on the sphere has surface factor `R²`.
The scaled form supplies the third power, reversibly for positive radius. -/
theorem radialScale_green_iff (hR : 0 < R) (z : ℂ) (u : V) (v : Y) :
    (∀ w : V, ⟪w, P.effective.A z u⟫_ℂ = (R : ℂ) ^ 2 * ⟪t w, v⟫_ℂ) ↔
      ∀ w : V, ⟪w, (P.radialScale hR).effective.A z u⟫_ℂ = (R : ℂ) ^ 3 * ⟪t w, v⟫_ℂ := by
  refine forall_congr' fun w => ?_
  rw [P.radialScale_pair, pow_succ' (R : ℂ) 2, mul_assoc,
    mul_right_inj' (Complex.ofReal_ne_zero.mpr hR.ne')]

variable [CompleteSpace Y]

/-- Recover the unscaled physical pairing from the radial adjoint equation
and conversely, keeping the interior field fixed. -/
theorem radial_green_iff (hR : 0 < R) (z : ℂ) (u : V) (v : Y) :
    (∀ w : V, ⟪w, P.effective.A z u⟫_ℂ = (R : ℂ) ^ 2 * ⟪t w, v⟫_ℂ) ↔
      (P.radialScale hR).effective.A z u = -((R : ℂ) • t).adjoint
        ((R : ℂ) • t u + -(R : ℂ) • (t u + (R : ℂ) • v)) :=
  (P.radialScale_green_iff t hR z u v).trans
    ((P.radialScale hR).effective.radial_green_iff t R z u v)

/-- Apply the weak radial graph directly to an unscaled bulk Green pairing. -/
theorem radial_graph_of_green (hR : 0 < R) (z : ℂ) (u : V) (v : Y)
    (hgreen : ∀ w : V, ⟪w, P.effective.A z u⟫_ℂ = (R : ℂ) ^ 2 * ⟪t w, v⟫_ℂ) :
    (P.radialScale hR).effective.Graph ((R : ℂ) • t) z
      ((R : ℂ) • t u) (-(R : ℂ) • (t u + (R : ℂ) • v)) :=
  ⟨u, rfl, (P.radial_green_iff t hR z u v).mp hgreen⟩

end CoupledCore
end QuantumScattering

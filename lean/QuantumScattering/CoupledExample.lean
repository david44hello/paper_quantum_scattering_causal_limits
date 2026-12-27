-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.CoupledCore

/-! # A scalar absorbing core coupled to a single closed channel

With identity coupling and zero closed-channel Hamiltonian, the Schur term
is multiplication by `-1/z`. The identity trace lets us compute the radial
Dirichlet value and test the shifted reflection in Theorem 3.1.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Complex (I)
namespace QuantumScattering
namespace CoupledCore

private lemma zero_graph_iff {z : ℂ} (hz : 0 < z.im) (f q : ℂ) :
    (q, f + z • q) ∈ (0 : ℂ →ₗ[ℂ] ℂ).graph ↔ q = -z⁻¹ * f := by
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  change f + z * q = 0 ↔ q = -z⁻¹ * f
  rw [neg_mul, ← mul_neg, eq_inv_mul_iff_mul_eq₀ hz', add_comm, add_eq_zero_iff_eq_neg]

/-- The absorbing entrance form has unit mass. The closed channel is coupled
by the identity and contributes its entire resolvent to the Schur form. -/
def scalarAbsorber : CoupledCore ℂ ℂ where
  K₀ := (-I) • (1 : ℂ →L[ℂ] ℂ)
  M := 1
  domain := ⊤
  dense := by simp
  B := (⊤ : Submodule ℂ ℂ).subtype
  G := (0 : ℂ →ₗ[ℂ] ℂ).graph
  C z := (-z⁻¹) • (1 : ℂ →L[ℂ] ℂ)
  mass := (PassiveForm.absorber ℂ).mass
  entrance := (PassiveForm.absorber ℂ).passive I (by simp)
  closed := by
    intro x y h
    change y = 0 at h
    simp [h]
  maximal := by
    intro z hz f
    exact ⟨-z⁻¹ * f, (zero_graph_iff hz f _).mpr rfl⟩
  schur := by
    intro z hz x y q hq
    change ⟪(x : ℂ), -z⁻¹ * (y : ℂ)⟫_ℂ = ⟪(x : ℂ), q⟫_ℂ
    rw [(zero_graph_iff hz (y : ℂ) q).mp hq]
  lower := by
    intro z _
    refine ⟨1, 1 - (z⁻¹).re, zero_lt_one, fun x => ?_⟩
    change 1 * ‖x‖ ^ 2 ≤ (⟪x, (-I) • x - (-z⁻¹) • x⟫_ℂ).re +
      (1 - (z⁻¹).re) * (⟪x, x⟫_ℂ).re
    have hi : (⟪x, x⟫_ℂ).im = 0 := (PassiveForm.absorber ℂ).mass x |>.1
    have hr : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [← sub_smul, inner_smul_right, Complex.mul_re, hi, hr, Complex.sub_re,
      Complex.neg_re, Complex.neg_re, Complex.I_re]
    exact le_of_eq (by ring)

/-- Both coupling and absorption act nontrivially on the unit input. -/
theorem scalarAbsorber_nondegenerate :
    scalarAbsorber.B ⟨1, Submodule.mem_top⟩ = 1 ∧ scalarAbsorber.M 1 = 1 ∧
    scalarAbsorber.K₀ 1 = -I ∧ scalarAbsorber.C I 1 = I := by
  refine ⟨rfl, rfl, mul_one _, ?_⟩
  change -I⁻¹ * 1 = I
  rw [show I⁻¹ = -I from RCLike.inv_I (K := ℂ), neg_neg, mul_one]

/-- In dimension one the unit vector spans the entire boundary space. -/
theorem scalarAbsorber_invariant (s c : ℝ) :
    scalarAbsorber.effective.Invariant 1 (1 : ℂ) s c := by
  intro z _
  simp [PassiveForm.mode, RCLike.inner_apply, smul_eq_mul]

/-- Solving the radial graph equation accounts for the real shift by `-1`. -/
theorem scalarAbsorber_graph_iff (z φ ψ : ℂ) :
    scalarAbsorber.effective.Graph 1 z φ ψ ↔ ψ = (-1 + I + z - z⁻¹) * φ := by
  simp only [PassiveForm.Graph, ContinuousLinearMap.adjoint_one, one_apply_eq_self,
    exists_eq_left]
  change (-I) * φ - (-z⁻¹) * φ - z * φ = -(φ + ψ) ↔ _
  rw [← neg_eq_iff_eq_neg, ← sub_eq_iff_eq_add', eq_comm]
  ring_nf

/-- The scalar recovered from reflection is independent of the Cayley parameters. -/
theorem scalarAbsorber_dirichlet (s : ℝ) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    scalarAbsorber.effective.dirichlet 1 (1 : ℂ) s c z = -1 + I + z - z⁻¹ := by
  have h := scalarAbsorber.effective.dirichlet_law 1 (norm_one : ‖(1 : ℂ)‖ = 1)
    ⟨1, rfl⟩ hc (scalarAbsorber_invariant s c)
  simpa only [smul_eq_mul, mul_one] using
    (scalarAbsorber_graph_iff z 1 _).mp (h.2 z hz).1

theorem scalarAbsorber_dirichlet_I :
    scalarAbsorber.effective.dirichlet 1 (1 : ℂ) 4 1 I = -1 + 3 * I := by
  rw [scalarAbsorber_dirichlet 4 zero_lt_one (by simp),
    show I⁻¹ = -I from RCLike.inv_I (K := ℂ)]
  ring

/-- At `z = i` the shift cancels the real part and the Cayley ratio is `2i / 4i`. -/
theorem scalarAbsorber_mode_I :
    scalarAbsorber.effective.mode 1 (1 : ℂ) 4 1 I = 1 / 2 := by
  have h := scalarAbsorber.effective.dirichlet_law 1 (norm_one : ‖(1 : ℂ)‖ = 1)
    ⟨1, rfl⟩ zero_lt_one (scalarAbsorber_invariant 4 1)
  rw [(h.2 I (by simp)).2.2, scalarAbsorber_dirichlet_I]
  push_cast
  have hI : I ≠ 0 := Complex.I_ne_zero
  ring_nf
  field_simp

theorem scalarAbsorber_reflect_I :
    scalarAbsorber.effective.reflect 1 4 1 I = (1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  apply ContinuousLinearMap.ext_ring
  rw [scalarAbsorber_invariant 4 1 I (by simp), scalarAbsorber_mode_I]
  rfl

end CoupledCore
end QuantumScattering

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.WeakRobin

/-! # The scalar interior reflection and its weak DtN realization -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Topology
open Complex (I)
namespace QuantumScattering
namespace PassiveForm

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
variable (P : PassiveForm V) (t : V →L[ℂ] Y)

theorem mode_bound {e : Y} (he : ‖e‖ = 1) (s : ℝ) {c : ℝ} (hc : 0 < c)
    (z : ℂ) (hz : 0 < z.im) : ‖P.mode t e s c z‖ ≤ 1 := by
  apply (norm_inner_le_norm _ _).trans
  rw [he, one_mul]
  exact ((P.reflect t s c z).le_opNorm e).trans
    (by rw [he, mul_one]; exact P.reflect_contractive t s hc hz)

theorem mode_analytic (e : Y) (s : ℝ) {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (P.mode t e s c) {z : ℂ | 0 < z.im} := by
  let entry := (innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ Y e)
  exact entry.differentiable.comp_differentiableOn (P.reflect_analytic t s hc)

/-- At an eigenmode the amplitude agrees with the shifted scalar Cayley formula.
No analyticity or sign assumption on F is needed. -/
theorem mode_of_graph {e : Y} (he : ‖e‖ = 1) (s : ℝ) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : 0 < z.im) {F : ℂ} (hg : P.Graph t z e (F • e)) :
    0 ≤ F.im ∧ P.mode t e s c z =
      (F + ((s / 4 : ℝ) : ℂ) - I * c) / (F + ((s / 4 : ℝ) : ℂ) + I * c) := by
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have hF := P.graph_passive t hz hg
  rw [inner_smul_right, hee, mul_one] at hF
  have hd : F + ((s / 4 : ℝ) : ℂ) + I * c ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  have hr := P.reflect_of_graph t s hc hz hg
  rw [← add_smul, ← add_smul, ← sub_smul, map_smul] at hr
  have hmode := congrArg (fun y => ⟪e, y⟫_ℂ) hr
  simp only [inner_smul_right, hee, mul_one] at hmode
  exact ⟨hF, (eq_div_iff hd).mpr ((mul_comm _ _).trans hmode)⟩

/-- Contractivity and analytic dependence of the phase-renormalized interior. -/
theorem phased_mode {e : Y} (he : ‖e‖ = 1) (s : ℝ) {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    let H := fun z => Complex.exp (2 * I * (θ : ℂ)) * P.mode t e s c z
    DifferentiableOn ℂ H {z : ℂ | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ 1 := by
  intro H
  refine ⟨(P.mode_analytic t e s hc).const_mul _, fun z hz => ?_⟩
  simpa [H, norm_mul, Complex.norm_exp, Complex.mul_re] using P.mode_bound t he s hc z hz

/-- A concrete absorbing form, with nonzero mass, on any energy Hilbert space. -/
def absorber (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : PassiveForm V where
  K := fun _ => -I • (1 : V →L[ℂ] V)
  M := 1
  mass := by
    intro x
    change (⟪x, x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪x, x⟫_ℂ).re
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖x‖ : ℂ) ^ 2).im = 0 ∧ 0 ≤ ((‖x‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, sq_nonneg _⟩
  analytic := differentiableOn_const _
  passive := by
    intro z hz x
    change (⟪x, (-I) • x⟫_ℂ).im ≤ 0
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (-I * (‖x‖ : ℂ) ^ 2).im ≤ 0
    rw [← Complex.ofReal_pow, Complex.mul_im]
    rw [Complex.ofReal_re, Complex.ofReal_im]
    simp
  lower := by
    intro z hz
    refine ⟨1, 1, zero_lt_one, fun x => ?_⟩
    change 1 * ‖x‖ ^ 2 ≤ (⟪x, (-I) • x⟫_ℂ).re + 1 * (⟪x, x⟫_ℂ).re
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    change 1 * ‖x‖ ^ 2 ≤ (-I * (‖x‖ : ℂ) ^ 2).re + 1 * ((‖x‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re]
    simp

/-- With the identity trace, z=i and s=4 the input 1 reflects to 1/3.
This tests both the real shift and the sign of absorption. -/
theorem absorber_example :
    (absorber ℂ).mode (1 : ℂ →L[ℂ] ℂ) (1 : ℂ) 4 1 I = 1 / 3 := by
  have hg : (absorber ℂ).Graph 1 I 1 ((-1 + 2 * I) • (1 : ℂ)) := by
    refine ⟨1, rfl, ?_⟩
    rw [ContinuousLinearMap.adjoint_one]
    change (-I) * 1 - I * 1 = -(1 + (-1 + 2 * I) * 1)
    ring
  rw [((absorber ℂ).mode_of_graph 1 (norm_one : ‖(1 : ℂ)‖ = 1) 4 zero_lt_one
    (by simp : 0 < I.im) hg).2]
  push_cast
  have hI : I ≠ 0 := Complex.I_ne_zero
  ring_nf
  field_simp

end PassiveForm
end QuantumScattering

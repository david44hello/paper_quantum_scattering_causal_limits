-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.WeakRobin

/-!
# Resolvent of a dissipative closed channel

The graph formulation allows an unbounded interior Hamiltonian. For positive
imaginary part of z, the range hypothesis gives a solution to (H - z)x = f.
Dissipativity gives uniqueness and a norm bound, and the resolvent identity
gives holomorphy in operator norm.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace Topology
open Filter
namespace QuantumScattering

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

section Graph
variable {G : Submodule ℂ (Q × Q)}
  (hdiss : ∀ x y : Q, (x, y) ∈ G → (⟪x, y⟫_ℂ).im ≤ 0)
include hdiss

private lemma closed_resolvent_im {z : ℂ} {f x : Q} (hx : (x, f + z • x) ∈ G) :
    z.im * ‖x‖ ^ 2 ≤ (⟪f, x⟫_ℂ).im := by
  have h := hdiss _ _ hx
  rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  change (⟪x, f⟫_ℂ + z * (‖x‖ : ℂ) ^ 2).im ≤ 0 at h
  rw [← Complex.ofReal_pow, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add] at h
  rw [← inner_conj_symm f x, Complex.conj_im]
  linarith only [h]

private lemma closed_resolvent_bound {z : ℂ} (hz : 0 < z.im) {f x : Q}
    (hx : (x, f + z • x) ∈ G) : ‖x‖ ≤ z.im⁻¹ * ‖f‖ := by
  rw [le_inv_mul_iff₀ hz]
  by_cases hx0 : x = 0
  · simp [hx0]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx0)
  rw [mul_assoc, ← sq]
  exact (closed_resolvent_im hdiss hx).trans
    ((Complex.im_le_norm _).trans (norm_inner_le_norm f x))

private lemma closed_resolvent_unique {z : ℂ} (hz : 0 < z.im) {f x y : Q}
    (hx : (x, f + z • x) ∈ G) (hy : (y, f + z • y) ∈ G) : x = y := by
  have h : (x - y, (0 : Q) + z • (x - y)) ∈ G := by
    rw [show (0 : Q) + z • (x - y) = f + z • x - (f + z • y) by
      rw [zero_add, smul_sub, add_sub_add_left_eq_sub]]
    exact G.sub_mem hx hy
  simpa [sub_eq_zero] using closed_resolvent_bound hdiss hz h

private lemma closed_resolvent_at {z : ℂ} (hz : 0 < z.im)
    (hrange : ∀ f : Q, ∃ x, (x, f + z • x) ∈ G) :
    ∃ T : Q →L[ℂ] Q, ∀ f, (T f, f + z • T f) ∈ G := by
  choose d hd using hrange
  let L : Q →ₗ[ℂ] Q :=
    { toFun := d
      map_add' := by
        intro f g
        apply closed_resolvent_unique hdiss hz (hd _)
        rw [smul_add, add_add_add_comm f g]
        exact G.add_mem (hd f) (hd g)
      map_smul' := by
        intro c f
        change d (c • f) = c • d f
        apply closed_resolvent_unique hdiss hz (hd _)
        rw [smul_comm z c, ← smul_add]
        exact G.smul_mem c (hd f) }
  exact ⟨L.mkContinuous z.im⁻¹ (fun f => closed_resolvent_bound hdiss hz (hd f)), hd⟩

end Graph

variable [CompleteSpace Q]

private lemma closed_resolvent_analytic (D : ℂ → Q →L[ℂ] Q)
    (hid : ∀ z w : ℂ, 0 < z.im → 0 < w.im → D z - D w = (z - w) • (D z * D w)) :
    DifferentiableOn ℂ D {z : ℂ | 0 < z.im} := by
  intro w hw
  let A := fun z : ℂ => 1 - (z - w) • D w
  have hA : DifferentiableAt ℂ A w :=
    (differentiableAt_const _).sub
      ((differentiableAt_id.sub (differentiableAt_const w)).smul (differentiableAt_const (D w)))
  have hu : IsUnit (A w) := by simp [A]
  have hUnits : ∀ᶠ z in 𝓝 w, IsUnit (A z) :=
    hA.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hu)
  have hInv : DifferentiableAt ℂ (fun z => Ring.inverse (A z)) w := by
    obtain ⟨u, hu'⟩ := hu
    have hd := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).differentiableAt
    rw [hu'] at hd
    exact hd.comp w hA
  refine ((hInv.mul_const (D w)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hUnits, (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw]
    with z hzU hz
  -- Swapping w and z in the resolvent identity gives D w = A z * D z.
  symm
  apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hzU).mpr
  dsimp only [A]
  rw [sub_mul, one_mul, smul_mul_assoc, ← neg_sub w z, neg_smul, sub_neg_eq_add, add_comm]
  exact sub_eq_iff_eq_add.mp (hid w z hw hz)

/-- The upper half-plane resolvent of a maximal dissipative graph, with its
passivity estimate, resolvent identity and operator-norm holomorphy. -/
theorem closed_resolvent (G : Submodule ℂ (Q × Q))
    (hdiss : ∀ x y : Q, (x, y) ∈ G → (⟪x, y⟫_ℂ).im ≤ 0)
    (hrange : ∀ z : ℂ, 0 < z.im → ∀ f : Q, ∃ x, (x, f + z • x) ∈ G) :
    ∃ D : ℂ → Q →L[ℂ] Q,
      (∀ z : ℂ, 0 < z.im → ∀ f, (D z f, f + z • D z f) ∈ G) ∧
      (∀ z : ℂ, 0 < z.im → ∀ f, z.im * ‖D z f‖ ^ 2 ≤ (⟪f, D z f⟫_ℂ).im) ∧
      (∀ z w : ℂ, 0 < z.im → 0 < w.im → D z - D w = (z - w) • (D z * D w)) ∧
      DifferentiableOn ℂ D {z : ℂ | 0 < z.im} := by
  choose! D hD using fun (z : ℂ) (hz : 0 < z.im) =>
    closed_resolvent_at hdiss hz (hrange z hz)
  have hid : ∀ z w : ℂ, 0 < z.im → 0 < w.im → D z - D w = (z - w) • (D z * D w) := by
    intro z w hz hw
    ext f
    change D z f - D w f = (z - w) • D z (D w f)
    rw [← map_smul]
    apply closed_resolvent_unique hdiss hz _ (hD z hz _)
    rw [show (z - w) • D w f + z • (D z f - D w f) =
        f + z • D z f - (f + w • D w f) by module]
    exact G.sub_mem (hD z hz f) (hD w hw f)
  exact ⟨D, hD, fun z hz f => closed_resolvent_im hdiss (hD z hz f), hid,
    closed_resolvent_analytic D hid⟩

end QuantumScattering

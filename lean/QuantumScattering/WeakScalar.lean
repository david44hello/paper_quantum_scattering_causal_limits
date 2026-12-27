-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.WeakMode

/-!
# Scalar Dirichlet solution on an invariant angular channel

The weak Robin solution gives the full boundary operator. For a channel it
preserves, a nonzero trace lift rules out a fixed vector with eigenvalue 1 in
the open half-plane. Inverting the scalar Cayley transform now produces the
Dirichlet value and proves both its sign and its holomorphy.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Complex (I)
namespace QuantumScattering
namespace PassiveForm

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
variable (P : PassiveForm V) (t : V →L[ℂ] Y)

omit [CompleteSpace V] in
lemma A_strict {z : ℂ} (hz : 0 < z.im) (x : V) (h : ⟪x, P.A z x⟫_ℂ = 0) : x = 0 := by
  have hi := P.A_im hz x
  rw [h, Complex.zero_im, neg_mul] at hi
  have hm : (⟪x, P.M x⟫_ℂ).re = 0 := by
    have := nonpos_of_mul_nonpos_right (neg_nonneg.mp hi) hz
    exact le_antisymm this (P.mass x).2
  have hM : ⟪x, P.M x⟫_ℂ = 0 := Complex.ext hm (P.mass x).1
  rw [P.A_pair, hM, mul_zero, sub_zero] at h
  obtain ⟨δ, g, hδ, hg⟩ := P.lower z hz
  specialize hg x
  rw [h, hm, Complex.zero_re, mul_zero, add_zero] at hg
  by_contra hx
  exact (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hx))).not_ge hg

/-- No nonzero trace in the range of t can be fixed by the Cayley transform. -/
theorem reflect_ne {e : Y} (he : ‖e‖ = 1) (ht : ∃ x, t x = e)
    (s : ℝ) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    P.reflect t s c z e ≠ e := by
  intro hfix
  obtain ⟨φ, ψ, ⟨u, hu, hA⟩, hi, ho⟩ := P.reflect_graph t s hc hz e
  have hφ : φ = 0 := by
    have hh := congrArg (fun v => e - v) hfix
    rw [ho, hi] at hh
    have h : (2 * I * (c : ℂ)) • φ = 0 := by
      rw [sub_self] at hh
      convert hh using 1
      module
    exact (smul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hc.ne'))
  rw [hφ] at hu
  simp only [hφ, smul_zero, add_zero] at hi
  rw [hφ, zero_add, ← hi] at hA
  have hu0 := P.A_strict hz u (by
    rw [hA, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, hu, inner_zero_left, neg_zero])
  obtain ⟨x, hx⟩ := ht
  have hzero : t.adjoint e = 0 := by simpa [hu0] using hA.symm
  have hinner := ContinuousLinearMap.adjoint_inner_right t x e
  rw [hx, hzero, inner_zero_right, inner_self_eq_norm_sq_to_K, he] at hinner
  simp at hinner

theorem dirichlet_law {e : Y} (he : ‖e‖ = 1) (ht : ∃ x, t x = e)
    {s c : ℝ} (hc : 0 < c) (hd : P.Invariant t e s c) :
    let F := P.dirichlet t e s c
    DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
    ∀ z : ℂ, 0 < z.im → P.Graph t z e (F z • e) ∧ 0 ≤ (F z).im ∧
      P.mode t e s c z = (F z + ((s / 4 : ℝ) : ℂ) - I * c) /
        (F z + ((s / 4 : ℝ) : ℂ) + I * c) := by
  intro F
  have hneq (z : ℂ) (hz : 0 < z.im) : 1 - P.mode t e s c z ≠ 0 := by
    intro h
    apply P.reflect_ne t he ht s hc hz
    rw [hd z hz, ← sub_eq_zero.mp h, one_smul]
  constructor
  · exact (((differentiableOn_const _).div ((P.mode_analytic t e s hc).const_sub 1)
      hneq).sub_const _).sub_const _
  intro z hz
  obtain ⟨φ, ψ, ⟨u, hu, hA⟩, hi, ho⟩ := P.reflect_graph t s hc hz e
  let a : ℂ := (2 * I * c) / (1 - P.mode t e s c z)
  have hφ : a • φ = e := by
    apply smul_right_injective Y (hneq z hz)
    dsimp only
    rw [smul_smul, show (1 - P.mode t e s c z) * a = 2 * I * c from
      mul_div_cancel₀ _ (hneq z hz), sub_smul, one_smul, ← hd z hz, ho, hi]
    module
  have hψ : a • ψ = F z • e := by
    have h := congrArg (a • ·) hi
    simp only [smul_add, smul_comm a ((s / 4 : ℝ) : ℂ), smul_comm a (I * (c : ℂ)), hφ] at h
    change _ = (a - ((s / 4 : ℝ) : ℂ) - I * c) • e
    rw [sub_smul, sub_smul, h]
    abel
  have hgraph : P.Graph t z e (F z • e) := by
    refine ⟨a • u, by rw [map_smul, hu, hφ], ?_⟩
    rw [map_smul, hA, smul_neg, ← map_smul, smul_add, hφ, hψ]
  exact ⟨hgraph, P.mode_of_graph t he s hc hz hgraph⟩

end PassiveForm
end QuantumScattering

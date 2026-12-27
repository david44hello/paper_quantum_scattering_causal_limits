-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.OperatorGalerkin

/-!
# Passive boundary data in the energy space

Let V be the interior form space and Y the boundary Hilbert space, with trace t.
The operator A(z) represents the weak form R(H_eff(z) - z) by Riesz duality.
The graph equation A(z)u = -t* (φ + ψ), t u = φ, gives the radial DtN value
ψ = -R ∂ᵣ(r u) at the boundary, including the real shift from the factor r.
The form and trace include the change of surface measure. No boundedness of
the DtN map on Y is required.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Complex (I)
namespace QuantumScattering

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

namespace PassiveForm
variable (P : PassiveForm V) (t : V →L[ℂ] Y)

omit [CompleteSpace V] in
lemma A_pair (z : ℂ) (x : V) :
    ⟪x, P.A z x⟫_ℂ = ⟪x, P.K z x⟫_ℂ - z * ⟪x, P.M x⟫_ℂ := by
  change ⟪x, P.K z x - z • P.M x⟫_ℂ = _
  rw [inner_sub_right, inner_smul_right]

omit [CompleteSpace V] in
lemma A_im {z : ℂ} (hz : 0 < z.im) (x : V) :
    (⟪x, P.A z x⟫_ℂ).im ≤ -z.im * (⟪x, P.M x⟫_ℂ).re := by
  rw [P.A_pair, Complex.sub_im, Complex.mul_im, (P.mass x).1]
  linarith [P.passive z hz x]

theorem graph_passive {z : ℂ} (hz : 0 < z.im) {φ ψ : Y} (h : P.Graph t z φ ψ) :
    0 ≤ (⟪φ, ψ⟫_ℂ).im := by
  obtain ⟨x, rfl, hx⟩ := h
  have h' := (P.A_im hz x).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le)
    (P.mass x).2)
  rw [hx, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, inner_add_right,
    inner_self_eq_norm_sq_to_K] at h'
  change (-( (‖t x‖ : ℂ)^2 + ⟪t x, ψ⟫_ℂ)).im ≤ 0 at h'
  rw [← Complex.ofReal_pow, Complex.neg_im, Complex.add_im, Complex.ofReal_im] at h'
  linarith

lemma robin_apply (b c : ℝ) (z : ℂ) (x : V) :
    P.robin t b c z x = P.A z x - ((b : ℂ) + I * c) • t.adjoint (t x) := rfl

private lemma robin_pair (b c : ℝ) (z : ℂ) (x : V) :
    ⟪x, P.robin t b c z x⟫_ℂ = ⟪x, P.K z x⟫_ℂ - z * ⟪x, P.M x⟫_ℂ -
      ((b : ℂ) + I * c) * ((‖t x‖ ^ 2 : ℝ) : ℂ) := by
  rw [P.robin_apply, inner_sub_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, P.A_pair]
  push_cast
  rfl

/-- Rotate the form far enough to absorb both the bulk and trace shifts. -/
lemma robin_unit (b : ℝ) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (P.robin t b c z) := by
  obtain ⟨δ, g, hδ, hlow⟩ := P.lower z hz
  let m := max 0 (max ((g + z.re) / z.im) (b / c))
  have hm : 0 ≤ m := le_max_left _ _
  have hbulk : g + z.re ≤ m * z.im :=
    (div_le_iff₀ hz).mp ((le_max_left _ _).trans (le_max_right _ _))
  have htrace : b ≤ m * c :=
    (div_le_iff₀ hc).mp ((le_max_right _ _).trans (le_max_right _ _))
  let a := 1 + I * (m : ℂ)
  have hcoer : ∀ x, δ * ‖x‖ ^ 2 ≤ (⟪x, (a • P.robin t b c z : V →L[ℂ] V) x⟫_ℂ).re := by
    intro x
    change _ ≤ (⟪x, a • P.robin t b c z x⟫_ℂ).re
    rw [inner_smul_right, P.robin_pair]
    simp only [a, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, (P.mass x).1]
    linarith only [hlow x, mul_le_mul_of_nonneg_left (P.passive z hz x) hm,
      mul_le_mul_of_nonneg_right hbulk (P.mass x).2,
      mul_le_mul_of_nonneg_right htrace (sq_nonneg ‖t x‖)]
  obtain ⟨e, he, _⟩ := complex_lax_milgram _ hδ hcoer
  refine isUnit_iff_exists.mpr ⟨a • (e.symm : V →L[ℂ] V), ?_, ?_⟩
  · ext x
    change P.robin t b c z (a • e.symm x) = x
    rw [map_smul]
    change (a • P.robin t b c z : V →L[ℂ] V) (e.symm x) = x
    rw [← he]
    exact e.apply_symm_apply x
  · ext x
    change a • e.symm (P.robin t b c z x) = x
    rw [← map_smul]
    change e.symm ((a • P.robin t b c z : V →L[ℂ] V) x) = x
    rw [← he]
    exact e.symm_apply_apply x

/-- A Robin solution is exactly the pair of incoming and outgoing Cayley data.
The two equations also specify the inverse of the shifted DtN graph. -/
theorem reflect_graph (s : ℝ) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) (y : Y) :
    ∃ φ ψ, P.Graph t z φ ψ ∧
      y = ψ + ((s / 4 : ℝ) : ℂ) • φ + (I * c) • φ ∧
      P.reflect t s c z y = ψ + ((s / 4 : ℝ) : ℂ) • φ - (I * c) • φ := by
  let B := P.robin t (s / 4 - 1) c z
  let x := Ring.inverse B (t.adjoint y)
  have hBx : B x = t.adjoint y := by
    change (B * Ring.inverse B) (t.adjoint y) = _
    rw [Ring.mul_inverse_cancel _ (P.robin_unit t _ hc hz)]
    rfl
  let φ := t (-x)
  let ψ := y - ((s / 4 : ℝ) : ℂ) • φ - (I * c) • φ
  refine ⟨φ, ψ, ⟨-x, rfl, ?_⟩, ?_, ?_⟩
  · rw [map_neg, neg_inj]
    have h : P.A z x = t.adjoint y +
        ((((s / 4 - 1 : ℝ)) : ℂ) + I * c) • t.adjoint (t x) := sub_eq_iff_eq_add.mp hBx
    rw [h]
    simp only [ψ, φ, map_neg, map_sub, map_add, map_smul, Complex.ofReal_sub, Complex.ofReal_one]
    module
  · dsimp only [ψ]
    abel
  · change y + (2 * I * (c : ℂ)) • t x = _
    simp only [ψ, φ, map_neg]
    module

/-- Every pair on the graph is transformed by the same bounded reflection. -/
theorem reflect_of_graph (s : ℝ) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im)
    {φ ψ : Y} (h : P.Graph t z φ ψ) :
    P.reflect t s c z (ψ + ((s / 4 : ℝ) : ℂ) • φ + (I * c) • φ) =
      ψ + ((s / 4 : ℝ) : ℂ) • φ - (I * c) • φ := by
  obtain ⟨x, rfl, hx⟩ := h
  let B := P.robin t (s / 4 - 1) c z
  let y := ψ + ((s / 4 : ℝ) : ℂ) • t x + (I * c) • t x
  have hy : t.adjoint y = B (-x) := by
    rw [map_neg, P.robin_apply, hx]
    simp only [y, map_add, map_smul, Complex.ofReal_sub, Complex.ofReal_one]
    module
  have hinv : Ring.inverse B (t.adjoint y) = -x := by
    rw [hy]
    change (Ring.inverse B * B) (-x) = _
    rw [Ring.inverse_mul_cancel _ (P.robin_unit t _ hc hz)]
    rfl
  change y + (2 * I * (c : ℂ)) • t (Ring.inverse B (t.adjoint y)) = _
  rw [hinv, map_neg]
  dsimp only [y]
  module

theorem reflect_contractive (s : ℝ) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    ‖P.reflect t s c z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  obtain ⟨φ, ψ, h, hi, ho⟩ := P.reflect_graph t s hc hz y
  rw [one_mul, ho, hi]
  have hr : 0 ≤ (⟪(I * c) • φ, ψ + ((s / 4 : ℝ) : ℂ) • φ⟫_ℂ).re := by
    rw [inner_smul_left, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change 0 ≤ (conj (I * (c : ℂ)) *
      (⟪φ, ψ⟫_ℂ + ((s / 4 : ℝ) : ℂ) * (‖φ‖ : ℂ) ^ 2)).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simpa only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, neg_zero, zero_mul, mul_zero, zero_add, add_zero,
      zero_sub, neg_mul, one_mul, neg_neg] using mul_nonneg hc.le (P.graph_passive t hz h)
  generalize ψ + ((s / 4 : ℝ) : ℂ) • φ = a at hr ⊢
  generalize (I * (c : ℂ)) • φ = b at hr ⊢
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq (𝕜 := ℂ),
    norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, ← inner_conj_symm, Complex.conj_re]
  linarith only [hr]

theorem reflect_analytic (s : ℝ) {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (P.reflect t s c) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hK := P.analytic.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
  have hB : DifferentiableAt ℂ (P.robin t (s / 4 - 1) c) z := by
    unfold robin A
    exact (hK.sub (differentiableAt_id.smul (differentiableAt_const P.M))).sub
      (differentiableAt_const _)
  have hInv : DifferentiableAt ℂ (fun w => Ring.inverse (P.robin t (s / 4 - 1) c w)) z := by
    obtain ⟨u, hu⟩ := P.robin_unit t (s / 4 - 1) hc hz
    have hd := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).differentiableAt
    rw [hu] at hd
    exact hd.comp z hB
  have hsol := (differentiableAt_const t).clm_comp
    (hInv.clm_comp (differentiableAt_const t.adjoint))
  have hfinal := (differentiableAt_const (1 : Y →L[ℂ] Y)).add (hsol.const_smul (2 * I * (c : ℂ)))
  exact hfinal.differentiableWithinAt

end PassiveForm
end QuantumScattering

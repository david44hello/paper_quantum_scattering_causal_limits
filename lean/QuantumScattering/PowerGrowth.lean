-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.PowerLawCaratheodory

/-! # Theorem 3.1, Step 2. Growth and local bounds for the exterior Cayley factor -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace QuantumScattering

/-- Rationalizing the upper bound removes the small denominator `1 - r`. -/
private theorem powerLaw_exterior_bound_eq (L : ℂ) (hL : 0 < L.im) (s : ℝ) {c₀ : ℝ}
    (hc₀ : 0 < c₀) :
    (1 + ‖shiftedCayleyExtScalar L s c₀‖) / (1 - ‖shiftedCayleyExtScalar L s c₀‖) =
      (‖L - (s / 4 : ℝ) + Complex.I * (c₀ : ℂ)‖ +
        ‖L - (s / 4 : ℝ) - Complex.I * (c₀ : ℂ)‖) ^ 2 / (4 * c₀ * L.im) := by
  let den := L - (s / 4 : ℝ) + Complex.I * (c₀ : ℂ)
  let num := L - (s / 4 : ℝ) - Complex.I * (c₀ : ℂ)
  have hd : 0 < ‖den‖ :=
    norm_pos_iff.mpr (powerLaw_exterior_strict_contraction L hL s hc₀).1
  have hsum : ‖den‖ + ‖num‖ ≠ 0 := (add_pos_of_pos_of_nonneg hd (norm_nonneg _)).ne'
  have hdiff : ‖den‖ ^ 2 - ‖num‖ ^ 2 = 4 * c₀ * L.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [den, num, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  change (1 + ‖num / den‖) / (1 - ‖num / den‖) = (‖den‖ + ‖num‖) ^ 2 / _
  rw [norm_div, one_add_div hd.ne', one_sub_div hd.ne', div_div_div_cancel_right₀ hd.ne',
    ← hdiff, sq_sub_sq, sq, mul_div_mul_left _ _ hsum]

/-- Theorem 3.1, Step 2. The high-energy limit of `L(iγ) / √γ` gives the sublinear
growth hypothesis of `powerLaw_causal_poisson_sum_rule` for the exterior reflection. -/
theorem powerLaw_exterior_bound_sublinear {L : ℂ → ℂ} (s : ℝ) {c₀ R : ℝ}
    (hc₀ : 0 < c₀) (hR : 0 < R)
    (hL : ∀ z : ℂ, 0 < z.im → 0 < (L z).im)
    (hasymp : Tendsto (fun γ : ℝ => L ((γ : ℂ) * Complex.I) / (Real.sqrt γ : ℂ))
      atTop (𝓝 (((R / Real.sqrt 2 : ℝ) : ℂ) * (-1 + Complex.I)))) :
    Tendsto (fun γ : ℝ =>
      let r := ‖shiftedCayleyExtScalar (L ((γ : ℂ) * Complex.I)) s c₀‖
      (1 + r) / (1 - r) / γ) atTop (𝓝 0) := by
  -- The imaginary part grows like a positive constant times √γ.
  have him : Tendsto (fun γ : ℝ => (L ((γ : ℂ) * Complex.I)).im / Real.sqrt γ)
      atTop (𝓝 (R / Real.sqrt 2)) := by
    simpa [Function.comp_def, Complex.div_ofReal_im, Complex.mul_im] using
      (Complex.continuous_im.tendsto _).comp hasymp
  have himTop : Tendsto (fun γ : ℝ => (L ((γ : ℂ) * Complex.I)).im) atTop atTop := by
    refine (him.pos_mul_atTop (by positivity) Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hγ).ne'
  -- Divide both terms of the rationalized numerator by √γ before taking norms.
  have hinv : Tendsto (fun γ : ℝ => (Real.sqrt γ : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).ofReal
  have hconst (w : ℂ) : Tendsto (fun γ : ℝ => w / (Real.sqrt γ : ℂ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul w
  have hshift := hasymp.sub (hconst (s / 4 : ℝ))
  have hc := hconst (Complex.I * (c₀ : ℂ))
  have hnum := ((hshift.add hc).norm.add (hshift.sub hc).norm).pow 2
  simp only [← sub_div, ← add_div] at hnum
  refine (hnum.div_atTop (himTop.const_mul_atTop (show 0 < 4 * c₀ by positivity))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hpos := hL ((γ : ℂ) * Complex.I) (by simpa using hγ)
  dsimp only
  rw [powerLaw_exterior_bound_eq _ hpos s hc₀, norm_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← add_div, div_pow, Real.sq_sqrt hγ.le,
    div_right_comm]

/-- Uniform bound on the closed rectangle `[a,b] × [0,1]`, including the positive axis. -/
theorem powerLaw_exterior_bound_Icc {L : ℂ → ℂ} (s : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcont : ContinuousOn L {z : ℂ | 0 < z.re ∧ 0 ≤ z.im})
    (hpos : ∀ z : ℂ, 0 < z.re ∧ 0 ≤ z.im → 0 < (L z).im) :
    ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ E ∈ Icc a b, ∀ γ ∈ Icc (0 : ℝ) 1,
        let r := ‖shiftedCayleyExtScalar (L ((E : ℂ) + (γ : ℂ) * Complex.I)) s c₀‖
        (1 + r) / (1 - r) ≤ M := by
  intro a b ha _
  let D := {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}
  let r := fun z => ‖shiftedCayleyExtScalar (L z) s c₀‖
  have hstrict (z : ℂ) (hz : z ∈ D) :=
    powerLaw_exterior_strict_contraction (L z) (hpos z hz) s hc₀
  have hr : ContinuousOn r D := by
    have hf : ContinuousOn (fun z => L z - ((s / 4 : ℝ) : ℂ)) D :=
      hcont.sub continuousOn_const
    exact ((hf.sub continuousOn_const).div (hf.add continuousOn_const)
      (fun z hz => (hstrict z hz).1)).norm
  have hbound : ContinuousOn (fun z => (1 + r z) / (1 - r z)) D :=
    (continuousOn_const.add hr).div (continuousOn_const.sub hr)
      (fun z hz => (sub_pos.mpr (hstrict z hz).2).ne')
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hmap : MapsTo φ (Icc a b ×ˢ Icc (0 : ℝ) 1) D := by
    intro p hp
    simpa [φ, D] using And.intro (ha.trans_le hp.1.1) hp.2.1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (hbound.comp hφ.continuousOn hmap)
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro E hE γ hγ
  exact (hM ⟨(E, γ), ⟨hE, hγ⟩, rfl⟩).trans (le_max_right _ _)

/-- The exterior upper bound in the form of the `hloc_bdd` hypothesis of
`herglotz_upperHalfPlane_posAxis_ac`. -/
theorem powerLaw_exterior_bound_loc_bdd {L : ℂ → ℂ} (s : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcont : ContinuousOn L {z : ℂ | 0 < z.re ∧ 0 ≤ z.im})
    (hpos : ∀ z : ℂ, 0 < z.re ∧ 0 ≤ z.im → 0 < (L z).im) :
    ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ E ∈ Icc a b, ∀ γ ∈ Ioc (0 : ℝ) 1,
        let r := ‖shiftedCayleyExtScalar (L ((E : ℂ) + (γ : ℂ) * Complex.I)) s c₀‖
        (1 + r) / (1 - r) ≤ M := by
  intro a b ha hab
  obtain ⟨M, hM, hb⟩ := powerLaw_exterior_bound_Icc s hc₀ hcont hpos a b ha hab
  exact ⟨M, hM, fun E hE γ hγ => hb E hE γ (Ioc_subset_Icc_self hγ)⟩

end QuantumScattering

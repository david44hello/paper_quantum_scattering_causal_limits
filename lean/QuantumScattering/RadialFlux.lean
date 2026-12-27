-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 3.1, Steps 1 and 5 — radial current and strict contraction

For a real potential, the differential form of Green's identity controls the
current at every positive radius. A positive lower bound on the current then
passes to the limiting coefficients through the flux identity.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Topology
open Filter Set

namespace QuantumScattering

variable {u v : ℝ → ℂ} {E : ℂ}

/-- Differential Green identity at a radius where the effective potential has real value `V`. -/
theorem hasDerivAt_radialCurrent {r V : ℝ} (hu : HasDerivAt u (v r) r)
    (hv : HasDerivAt v (((V : ℂ) - E) * u r) r) :
    HasDerivAt (radialCurrent u v) (-E.im * ‖u r‖ ^ 2) r := by
  have hconj : HasDerivAt (fun x => conj (u x)) (conj (v r)) r :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r hu
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hconj.mul hv)).congr_deriv ?_
  change (conj (v r) * v r + conj (u r) * (((V : ℂ) - E) * u r)).im = _
  have hsq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_left_comm (conj (u r)), hsq, hsq, Complex.add_im, Complex.ofReal_im,
    zero_add, Complex.im_mul_ofReal, Complex.sub_im, Complex.ofReal_im, zero_sub]

/-- The imaginary part of the exterior logarithmic derivative in terms of the current. -/
theorem radial_logDeriv_im_eq (u v : ℝ → ℂ) (r : ℝ) :
    ((r : ℂ) * v r / u r).im = r * radialCurrent u v r / ‖u r‖ ^ 2 := by
  rw [mul_div_assoc, Complex.im_ofReal_mul, div_eq_mul_inv, Complex.inv_def,
    ← mul_assoc, mul_comm (v r), Complex.im_mul_ofReal, Complex.normSq_eq_norm_sq,
    ← mul_assoc, ← div_eq_mul_inv]
  rfl

/-- For nonnegative imaginary energy, the differential identity makes the current antitone. -/
theorem radialCurrent_antitoneOn {γ : ℝ} (hγ : 0 ≤ γ)
    (hd : ∀ r > 0, HasDerivAt (radialCurrent u v) (-γ * ‖u r‖ ^ 2) r) :
    AntitoneOn (radialCurrent u v) (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (f' := fun r => -γ * ‖u r‖ ^ 2)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) ?_
  exact fun r _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (sq_nonneg _)

private theorem radialCurrent_limit_le {k r : ℝ}
    (ha : AntitoneOn (radialCurrent u v) (Ioi 0))
    (hlim : Tendsto (radialCurrent u v) atTop (𝓝 k)) (hr : 0 < r) :
    k ≤ radialCurrent u v r :=
  le_of_tendsto hlim <| (eventually_ge_atTop r).mono fun _ hx => ha hr (hr.trans_le hx) hx

/-- At positive imaginary energy a zero current would force every later point
to be a minimum. At a later nonzero value of `u` the derivative is strictly negative. -/
private theorem radialCurrent_pos_of_zero_limit {γ : ℝ} (hγ : 0 < γ)
    (hd : ∀ r > 0, HasDerivAt (radialCurrent u v) (-γ * ‖u r‖ ^ 2) r)
    (ha : AntitoneOn (radialCurrent u v) (Ioi 0))
    (hlim : Tendsto (radialCurrent u v) atTop (𝓝 0))
    (htail : ∀ r : ℝ, ∃ x > r, u x ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < radialCurrent u v r := by
  obtain ⟨x, hx, hux⟩ := htail r
  have hx0 := hr.trans hx
  apply lt_of_not_ge
  intro hle
  have hmin : IsLocalMin (radialCurrent u v) x := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy
    exact (ha hr hx0 hx.le).trans (hle.trans (radialCurrent_limit_le ha hlim hy))
  have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (sq_pos_of_pos (norm_pos_iff.mpr hux))
  exact hneg.ne (hmin.hasDerivAt_eq_zero (hd x hx0))

/-- Theorem 3.1. The outgoing conditions in the upper half-plane and on the real
axis both give a positive current, a nonvanishing solution and a positive imaginary
logarithmic derivative. The current at radius one bounds the current below on `(0,1]`. -/
theorem powerLaw_radial_flux {ℓ : ℕ} {α s : ℝ}
    (hu : ∀ r > 0, HasDerivAt u (v r) r)
    (hv : ∀ r > 0, HasDerivAt v
      (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - α / r ^ s : ℝ) : ℂ) - E) * u r) r)
    (hout : (0 < E.im ∧ Tendsto (radialCurrent u v) atTop (𝓝 0) ∧
        ∀ r : ℝ, ∃ x > r, u x ≠ 0) ∨
      (E.im = 0 ∧ ∃ k : ℝ, 0 < k ∧ Tendsto (radialCurrent u v) atTop (𝓝 k))) :
    AntitoneOn (radialCurrent u v) (Ioi 0) ∧
    (∀ r > 0, 0 < radialCurrent u v r ∧ u r ≠ 0 ∧ 0 < ((r : ℂ) * v r / u r).im) ∧
    (0 < radialCurrent u v 1 ∧ ∀ r ∈ Ioc 0 1, radialCurrent u v 1 ≤ radialCurrent u v r) := by
  have hd : ∀ r > 0, HasDerivAt (radialCurrent u v) (-E.im * ‖u r‖ ^ 2) r :=
    fun r hr => hasDerivAt_radialCurrent (hu r hr) (hv r hr)
  have hE : 0 ≤ E.im := hout.elim (fun h => h.1.le) (fun h => h.1.ge)
  have ha := radialCurrent_antitoneOn hE hd
  have hpos : ∀ r > 0, 0 < radialCurrent u v r := by
    intro r hr
    rcases hout with ⟨hγ, hlim, htail⟩ | ⟨_, k, hk, hlim⟩
    · exact radialCurrent_pos_of_zero_limit hγ hd ha hlim htail hr
    · exact hk.trans_le (radialCurrent_limit_le ha hlim hr)
  refine ⟨ha, ?_, hpos 1 one_pos, fun r hr => ha hr.1 one_pos hr.2⟩
  intro r hr
  have hJ := hpos r hr
  have hne : u r ≠ 0 := by
    intro hz
    simp [radialCurrent, hz] at hJ
  refine ⟨hJ, hne, ?_⟩
  rw [radial_logDeriv_im_eq]
  exact div_pos (mul_pos hr hJ) (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- A positive difference of squared moduli excludes a zero denominator. -/
theorem coeff_ratio_lt_one_of_flux_pos {cm cp : ℂ} (h : 0 < ‖cm‖ ^ 2 - ‖cp‖ ^ 2) :
    cm ≠ 0 ∧ ‖cp / cm‖ < 1 := by
  have hlt := (sq_lt_sq₀ (norm_nonneg cp) (norm_nonneg cm)).mp (sub_pos.mp h)
  have hm := (norm_nonneg cp).trans_lt hlt
  exact ⟨norm_pos_iff.mp hm, by rwa [norm_div, div_lt_one hm]⟩

/-- Step 5. The flux identity and a uniform positive current near zero preserve
a strict gap at the limit, hence the phase-factored reflection is strictly contractive. -/
theorem coeff_ratio_limit_of_flux {J : ℝ → ℝ} {cm cp : ℝ → ℂ} {cm₀ cp₀ : ℂ} {b : ℝ}
    (hb : 0 < b) (hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), b ≤ J r)
    (hflux : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖cm r‖ ^ 2 - ‖cp r‖ ^ 2 = J r)
    (hm : Tendsto cm (𝓝[>] 0) (𝓝 cm₀)) (hp : Tendsto cp (𝓝[>] 0) (𝓝 cp₀)) :
    b ≤ ‖cm₀‖ ^ 2 - ‖cp₀‖ ^ 2 ∧ cm₀ ≠ 0 ∧
    Tendsto (fun r => -(cp r / cm r)) (𝓝[>] 0) (𝓝 (-(cp₀ / cm₀))) ∧
    ‖-(cp₀ / cm₀)‖ < 1 := by
  have hgap : b ≤ ‖cm₀‖ ^ 2 - ‖cp₀‖ ^ 2 := by
    refine ge_of_tendsto ((hm.norm.pow 2).sub (hp.norm.pow 2)) ?_
    filter_upwards [hbound, hflux] with r hr heq
    exact hr.trans_eq heq.symm
  obtain ⟨hne, hlt⟩ := coeff_ratio_lt_one_of_flux_pos (hb.trans_le hgap)
  exact ⟨hgap, hne, (hp.div hm hne).neg, by rwa [norm_neg]⟩

/-- The last conclusion of `powerLaw_radial_flux` controls the coefficient ratio
`cp / cm` in the Riccati equation, both on `(0,1]` and in the limit. -/
theorem radial_coeff_ratio_strict_contraction {cm cp : ℝ → ℂ} {cm₀ cp₀ : ℂ}
    (hJ : 0 < radialCurrent u v 1 ∧ ∀ r ∈ Ioc 0 1, radialCurrent u v 1 ≤ radialCurrent u v r)
    (hflux : ∀ r ∈ Ioc 0 1, ‖cm r‖ ^ 2 - ‖cp r‖ ^ 2 = radialCurrent u v r)
    (hm : Tendsto cm (𝓝[>] 0) (𝓝 cm₀)) (hp : Tendsto cp (𝓝[>] 0) (𝓝 cp₀)) :
    (∀ r ∈ Ioc 0 1, cm r ≠ 0 ∧ ‖cp r / cm r‖ < 1) ∧ cm₀ ≠ 0 ∧ ‖cp₀ / cm₀‖ < 1 := by
  constructor
  · intro r hr
    apply coeff_ratio_lt_one_of_flux_pos
    rw [hflux r hr]
    exact hJ.1.trans_le (hJ.2 r hr)
  · have hmem := Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
    obtain ⟨_, hne, _, hlt⟩ := coeff_ratio_limit_of_flux (J := radialCurrent u v) hJ.1
      (eventually_of_mem hmem hJ.2) (eventually_of_mem hmem hflux) hm hp
    exact ⟨hne, by simpa only [norm_neg] using hlt⟩

end QuantumScattering

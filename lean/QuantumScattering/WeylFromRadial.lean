-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.PowerLawCaratheodory
public import QuantumScattering.WeylLimitCircle

/-!
# Theorem 3.1, Step 5. From the radial equation to the Weyl Riccati equation

We differentiate the shifted exterior Cayley transform and remove the WKB phase.
The minus sign in `powerRatio` gives the convention `ρ̃ = c₊ / c₋` used by `riccatiRHS`.
-/

@[expose] public section

noncomputable section

namespace QuantumScattering

open Complex (I)

/-- The phase-corrected ratio `ρ̃` in the Riccati equation of Step 5. -/
def powerRatio (s α : ℝ) (u v : ℝ → ℂ) (r : ℝ) : ℂ :=
  -Complex.exp (-(2 * I * (wkbPhase s α r : ℂ))) * powerExterior s α u v r

private lemma wkbLocalK_pos {s α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    0 < wkbLocalK s α r :=
  div_pos (Real.sqrt_pos.mpr hα) (Real.rpow_pos_of_pos hr _)

/-- Removing the real WKB phase preserves the reflection modulus. -/
theorem norm_powerRatio (s α : ℝ) (u v : ℝ → ℂ) (r : ℝ) :
    ‖powerRatio s α u v r‖ = ‖powerExterior s α u v r‖ := by
  simp [powerRatio, Complex.norm_exp]

/-- Strict contractivity supplies the norm bound used with the Riccati equation. -/
theorem norm_powerRatio_lt_one (s : ℝ) {α r : ℝ} {u v : ℝ → ℂ}
    (hα : 0 < α) (hr : 0 < r) (him : 0 < ((r : ℂ) * v r / u r).im) :
    ‖powerRatio s α u v r‖ < 1 := by
  rw [norm_powerRatio]
  exact (powerLaw_exterior_strict_contraction _ him s
    (mul_pos hr (wkbLocalK_pos (s := s) hα hr))).2

private lemma wkbLocalK_sq {s α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    wkbLocalK s α r ^ 2 = α / r ^ s := by
  rw [wkbLocalK, div_pow, Real.sq_sqrt hα.le, ← Real.rpow_two, ← Real.rpow_mul hr.le,
    div_mul_cancel₀ s two_ne_zero]

/-- Differentiating the imaginary shift uses the logarithmic slope `1 - s / 2`. -/
private lemma hasDerivAt_wkbScale {s α r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t * wkbLocalK s α t) ((1 - s / 2) * wkbLocalK s α r) r := by
  have hp := Real.hasDerivAt_rpow_const (p := s / 2) (Or.inl hr.ne')
  have hn := (Real.rpow_pos_of_pos hr (s / 2)).ne'
  have hk := (hasDerivAt_const r (Real.sqrt α)).div hp hn
  refine ((hasDerivAt_id' r).mul hk).congr_deriv ?_
  dsimp only [Pi.div_apply]
  rw [Real.rpow_sub_one hr.ne', wkbLocalK]
  field_simp
  ring

/-- For `u' = v` and `v' = V u`, the scaled logarithmic derivative satisfies
`L' = (L - L²) / r + r V`. -/
private lemma hasDerivAt_radialLogDeriv {u v : ℝ → ℂ} {r : ℝ} {V : ℂ} (hr : 0 < r)
    (hu : HasDerivAt u (v r) r) (hv : HasDerivAt v (V * u r) r) (hne : u r ≠ 0) :
    let L := fun t : ℝ => (t : ℂ) * v t / u t
    HasDerivAt L ((L r - L r ^ 2) / (r : ℂ) + (r : ℂ) * V) r := by
  intro L
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := by
    simpa using (hasDerivAt_id' r).ofReal_comp
  have hrc := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ((ht.mul hv).div hu hne).congr_deriv ?_
  dsimp only [L, Pi.mul_apply]
  field_simp
  ring

/-- The quotient rule for the Cayley transform, written in terms of the determinant
`y z' - z y'` so the two terms in the derivative can be identified separately. -/
private lemma hasDerivAt_cayley {r : ℝ} {z y : ℝ → ℂ} {z' y' d a : ℂ}
    (hz : HasDerivAt z z' r) (hy : HasDerivAt y y' r) (hden : z r + y r ≠ 0)
    (hdet : y r * z' - z r * y' = -d * (z r ^ 2 - y r ^ 2) - 2 * a * y r ^ 2) :
    let R := fun t => (z t - y t) / (z t + y t)
    HasDerivAt R (-(2 * d) * R r - a * (1 - R r) ^ 2) r := by
  intro R
  refine ((hz.sub hy).div (hz.add hy) hden).congr_deriv ?_
  dsimp only [R, Pi.add_apply, Pi.sub_apply]
  field_simp
  linear_combination 2 * hdet

/-- With `z = L - s/4` and `y = i r q`, the term linear in `z` cancels in
`y z' - z y'`. The remaining shift in the centrifugal coefficient is `s(s-4)/16`. -/
private lemma radial_cayley_det (L s B E r q : ℂ) (hr : r ≠ 0) (hq : q ≠ 0) :
    I * (r * q) * ((L - L ^ 2) / r + r * (B / r ^ 2 - q ^ 2 - E)) -
        (L - s / 4) * (I * ((1 - s / 2) * q)) =
      -(I * q) * ((L - s / 4) ^ 2 - (I * (r * q)) ^ 2) -
        2 * (I / 2 * ((B - s * (s - 4) / 16) / r ^ 2 - E) * q⁻¹) * (I * (r * q)) ^ 2 := by
  rw [mul_pow I, Complex.I_sq]
  field_simp
  ring

/-- Before the phase is removed, the exterior reflection has a transport term
`-2 i q R` and a quadratic term proportional to `(1 - R)²`. -/
theorem hasDerivAt_powerExterior {s α r : ℝ} {ℓ : ℕ} {E : ℂ} {u v : ℝ → ℂ}
    (hα : 0 < α) (hr : 0 < r) (hu : HasDerivAt u (v r) r)
    (hv : HasDerivAt v
      (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - α / r ^ s : ℝ) : ℂ) - E) * u r) r)
    (hne : u r ≠ 0) (him : 0 < ((r : ℂ) * v r / u r).im) :
    let q : ℂ := wkbLocalK s α r
    let A := (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2 : ℝ) : ℂ) - E)
    let R := powerExterior s α u v r
    HasDerivAt (powerExterior s α u v) (-(2 * (I * q)) * R - I / 2 * A * q⁻¹ * (1 - R) ^ 2) r := by
  intro q A R
  have hq := wkbLocalK_pos (s := s) hα hr
  have hden := (powerLaw_exterior_strict_contraction _ him s (mul_pos hr hq)).1
  have hz := (hasDerivAt_radialLogDeriv hr hu hv hne).sub_const ((s / 4 : ℝ) : ℂ)
  have hy := (hasDerivAt_wkbScale (s := s) (α := α) hr).ofReal_comp.const_mul I
  refine hasDerivAt_cayley (d := I * q) (a := I / 2 * A * q⁻¹) hz hy hden ?_
  dsimp only [q, A]
  rw [← wkbLocalK_sq hα hr]
  push_cast
  exact radial_cayley_det _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hr.ne')
    (Complex.ofReal_ne_zero.mpr hq.ne')

/-- Removing the phase cancels the transport term and gives the three terms in
the Riccati polynomial. -/
private lemma phase_cancellation (p d a R : ℂ) :
    -(Complex.exp (-p) * (2 * d)) * R +
        -Complex.exp (-p) * (-(2 * d) * R - a * (1 - R) ^ 2) =
      a * (Complex.exp (-p) + 2 * (-Complex.exp (-p) * R) +
        (-Complex.exp (-p) * R) ^ 2 * Complex.exp p) := by
  have h : Complex.exp (-p) * Complex.exp p = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination -(a * Complex.exp (-p) * R ^ 2) * h

/-- **Theorem 3.1, Step 5.** The radial Schrödinger system implies the Riccati
equation for `powerRatio` at every positive radius. Restriction to `(0, r₁]` gives
the derivative hypothesis of `weyl_limit_circle_accelerated_modulus_rate`. -/
theorem hasDerivAt_powerRatio {s α : ℝ} (hs : 2 < s) (hα : 0 < α)
    (ℓ : ℕ) (E : ℂ) (u v : ℝ → ℂ)
    (hu : ∀ r > 0, HasDerivAt u (v r) r)
    (hv : ∀ r > 0, HasDerivAt v
      (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - α / r ^ s : ℝ) : ℂ) - E) * u r) r)
    (hne : ∀ r > 0, u r ≠ 0)
    (him : ∀ r : ℝ, 0 < r → 0 < ((r : ℂ) * v r / u r).im) :
    ∀ r > 0, HasDerivAt (powerRatio s α u v)
      (riccatiRHS s α ℓ E (powerRatio s α u v) r) r := by
  intro r hr
  have hR := hasDerivAt_powerExterior hα hr (hu r hr) (hv r hr) (hne r hr) (him r hr)
  have hp : HasDerivAt (fun t => -(2 * I * (wkbPhase s α t : ℂ)))
      (2 * (I * (wkbLocalK s α r : ℂ))) r := by
    refine (((hasDerivAt_wkbPhase (α := α) hs hr).ofReal_comp.const_mul (2 * I)).neg).congr_deriv ?_
    rw [Complex.ofReal_neg]
    ring
  refine (hp.cexp.neg.mul hR).congr_deriv ?_
  have hinv : (Real.sqrt α)⁻¹ * r ^ (s / 2) = (wkbLocalK s α r)⁻¹ := by
    rw [wkbLocalK, inv_div, mul_comm, ← div_eq_mul_inv]
  unfold riccatiRHS powerRatio
  rw [hinv, Complex.ofReal_inv]
  exact phase_cancellation _ _ _ _

end QuantumScattering

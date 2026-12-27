-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.RadialFlux
public import QuantumScattering.WeylFromRadial

/-!
# Theorem 3.1 — outgoing data for the power-law exterior

One family of solutions supplies the data at every positive radius. The radial
flux identity gives nonvanishing and positivity before we form the exterior
logarithmic derivative and apply the shifted Cayley transform.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Topology
open Filter Set
open Complex (I)

namespace QuantumScattering

namespace PowerJost

variable {s α R : ℝ} {ℓ : ℕ} (J : PowerJost s α ℓ)

/-- The radial current bounds hold for each admissible energy, including the
uniform positive lower bound needed to pass to the limiting coefficients. -/
theorem flux (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) :
    AntitoneOn (radialCurrent (J.u z) (J.v z)) (Ioi 0) ∧
    (∀ r > 0, 0 < radialCurrent (J.u z) (J.v z) r ∧ J.u z r ≠ 0 ∧ 0 < (J.L r z).im) ∧
    (0 < radialCurrent (J.u z) (J.v z) 1 ∧ ∀ r ∈ Ioc 0 1,
      radialCurrent (J.u z) (J.v z) 1 ≤ radialCurrent (J.u z) (J.v z) r) :=
  powerLaw_radial_flux (J.hu z hz) (J.hv z hz) (J.outgoing z hz)

theorem u_ne_zero (hR : 0 < R) (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) :
    J.u z R ≠ 0 :=
  ((J.flux z hz).2.1 R hR).2.1

theorem L_pos (hR : 0 < R) (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) :
    0 < (J.L R z).im :=
  ((J.flux z hz).2.1 R hR).2.2

theorem L_hol (hR : 0 < R) : DifferentiableOn ℂ (J.L R) {z : ℂ | 0 < z.im} :=
  ((J.v_hol R hR).const_mul (R : ℂ)).div (J.u_hol R hR)
    (fun z hz => J.u_ne_zero hR z (Or.inl hz))

theorem L_cont (hR : 0 < R) : ContinuousOn (J.L R) {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} :=
  ((J.v_cont R hR).const_mul (R : ℂ)).div (J.u_cont R hR)
    (fun z hz => J.u_ne_zero hR z (Or.inr hz))

/-- High-energy limit in the normalization of `powerLaw_exterior_bound_sublinear`. -/
theorem L_high (hR : 0 < R) :
    Tendsto (fun γ : ℝ => J.L R ((γ : ℂ) * I) / (Real.sqrt γ : ℂ))
      atTop (𝓝 (((R / Real.sqrt 2 : ℝ) : ℂ) * (-1 + I))) := by
  have h := (J.high R hR).const_mul (R : ℂ)
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_div_assoc, mul_one] at h
  simpa only [L, mul_div_assoc] using h

/-- Nonzero Cayley denominator and strict exterior contraction at the same energy. -/
theorem exterior_spec (hα : 0 < α) (hR : 0 < R) (z : ℂ)
    (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) :
    J.L R z - (s / 4 : ℝ) + I * (↑(R * wkbLocalK s α R) : ℂ) ≠ 0 ∧
      ‖powerExterior s α (J.u z) (J.v z) R‖ < 1 :=
  powerLaw_exterior_strict_contraction _ (J.L_pos hR z hz) s
    (mul_pos hR (div_pos (Real.sqrt_pos.mpr hα) (Real.rpow_pos_of_pos hR (s / 2))))

theorem exterior_lt_one (hα : 0 < α) (hR : 0 < R) (z : ℂ)
    (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) :
    ‖powerExterior s α (J.u z) (J.v z) R‖ < 1 :=
  (J.exterior_spec hα hR z hz).2

theorem exterior_hol (hα : 0 < α) (hR : 0 < R) :
    DifferentiableOn ℂ (fun z => powerExterior s α (J.u z) (J.v z) R) {z : ℂ | 0 < z.im} := by
  have hf := (J.L_hol hR).sub_const ((s / 4 : ℝ) : ℂ)
  let y := I * (↑(R * wkbLocalK s α R) : ℂ)
  exact (hf.sub_const y).div (hf.add_const y)
    (fun z hz => (J.exterior_spec hα hR z (Or.inl hz)).1)

theorem exterior_cont (hα : 0 < α) (hR : 0 < R) :
    ContinuousOn (fun z => powerExterior s α (J.u z) (J.v z) R)
      {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} := by
  have hf : ContinuousOn (fun z => J.L R z - (s / 4 : ℝ)) {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} :=
    (J.L_cont hR).sub continuousOn_const
  exact (hf.sub continuousOn_const).div (hf.add continuousOn_const)
    (fun z hz => (J.exterior_spec hα hR z (Or.inr hz)).1)

/-! ## Obtaining the outgoing condition from radiation asymptotics -/

theorem norm_planeWave (ℓ : ℕ) (k r : ℝ) : ‖planeWave ℓ k r‖ = 1 := by
  rw [planeWave, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
    Complex.norm_exp_ofReal_mul_I, one_mul]

theorem radialCurrent_tendsto {u v : ℝ → ℂ} {a b : ℂ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (radialCurrent u v) atTop (𝓝 (conj a * b).im) :=
  (Complex.continuous_im.tendsto _).comp (hu.conj.mul hv)

/-- A common unit phase cancels from the current. Removing it first lets us
take limits even when the outgoing wave itself oscillates at infinity. -/
theorem radialCurrent_tendsto_of_wave {u v w : ℝ → ℂ} {k : ℝ} (hw : ∀ r, ‖w r‖ = 1)
    (hu : Tendsto (fun r => u r - w r) atTop (𝓝 0))
    (hv : Tendsto (fun r => v r - I * (k : ℂ) * w r) atTop (𝓝 0)) :
    Tendsto (radialCurrent u v) atTop (𝓝 k) := by
  have hunit (r : ℝ) : w r * conj (w r) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
  have hphase (f : ℝ → ℂ) (a : ℂ) (h : Tendsto (fun r => f r - a * w r) atTop (𝓝 0)) :
      Tendsto (fun r => f r * conj (w r)) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_zero_iff_norm_tendsto_zero.mp h).congr' (Eventually.of_forall ?_)
    intro r
    calc
      ‖f r - a * w r‖ = ‖(f r - a * w r) * conj (w r)‖ := by
        rw [norm_mul, Complex.norm_conj, hw, mul_one]
      _ = ‖f r * conj (w r) - a‖ := by rw [sub_mul, mul_assoc a, hunit, mul_one]
  have heq : radialCurrent (fun r => u r * conj (w r)) (fun r => v r * conj (w r)) =
      radialCurrent u v := by
    funext r
    dsimp only [radialCurrent]
    rw [map_mul, starRingEnd_self_apply, mul_mul_mul_comm, hunit, mul_one]
  have h := radialCurrent_tendsto (hphase u 1 (by simpa only [one_mul] using hu))
    (hphase v (I * (k : ℂ)) hv)
  rwa [heq, map_one, one_mul, Complex.I_mul_im, Complex.ofReal_re] at h

/-- Supply `PowerJost.outgoing` directly from decay in the upper half-plane
and unit plane-wave asymptotics on the positive real axis. -/
theorem outgoing_of_radiation {u v : ℂ → ℝ → ℂ}
    (hdecay : ∀ z : ℂ, 0 < z.im →
      Tendsto (u z) atTop (𝓝 0) ∧ Tendsto (v z) atTop (𝓝 0) ∧
      ∀ r : ℝ, ∃ x > r, u z x ≠ 0)
    (hwave : ∀ z : ℂ, 0 < z.re → z.im = 0 →
      let k := Real.sqrt z.re
      Tendsto (fun r => u z r - planeWave ℓ k r) atTop (𝓝 0) ∧
      Tendsto (fun r => v z r - I * (k : ℂ) * planeWave ℓ k r) atTop (𝓝 0)) :
    ∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
      (0 < z.im ∧ Tendsto (radialCurrent (u z) (v z)) atTop (𝓝 0) ∧
        ∀ r : ℝ, ∃ x > r, u z x ≠ 0) ∨
      (z.im = 0 ∧ ∃ k : ℝ, 0 < k ∧ Tendsto (radialCurrent (u z) (v z)) atTop (𝓝 k)) := by
  intro z hz
  by_cases h : 0 < z.im
  · obtain ⟨hu, hv, htail⟩ := hdecay z h
    exact Or.inl ⟨h, by simpa using radialCurrent_tendsto hu hv, htail⟩
  obtain ⟨hre, him⟩ := hz.resolve_left h
  have hzero := le_antisymm (le_of_not_gt h) him
  obtain ⟨hu, hv⟩ := hwave z hre hzero
  exact Or.inr ⟨hzero, Real.sqrt z.re, Real.sqrt_pos.mpr hre,
    radialCurrent_tendsto_of_wave (norm_planeWave ℓ (Real.sqrt z.re)) hu hv⟩

end PowerJost

end QuantumScattering

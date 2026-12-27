-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.WeylLimitCircle
import Mathlib.Analysis.Calculus.LHopital

/-!
# Theorem 3.1(4) — Leading Weyl modulus drift for `s > 6`

As in `weyl_limit_circle_accelerated_modulus_rate`, subtract an oscillatory
correction to the squared modulus. Keeping the signed middle term in its
derivative gives the coefficient by the right-hand form of l'Hôpital's rule.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Topology
open Filter Set

namespace QuantumScattering

private theorem drift_rpow_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ => r ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

-- A unit phase can oscillate arbitrarily if the remaining power is positive.
private theorem drift_wave_zero {p q : ℝ} (hpq : q < p)
    {a m : ℝ → ℂ} {a₀ : ℂ} (ha : Tendsto a (𝓝[>] 0) (𝓝 a₀)) (hm : ∀ r, ‖m r‖ = 1) :
    Tendsto (fun r => r ^ p * (a r * m r).re / r ^ q) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun r : ℝ => r ^ (p - q) * ‖a r‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (drift_rpow_zero (sub_pos.mpr hpq)).mul ha.norm
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrp : 0 < r := hr
  rw [Real.rpow_sub hrp, mul_div_right_comm, norm_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [norm_mul, hm] using Complex.abs_re_le_norm (a r * m r)

private theorem drift_waves_zero {p q : ℝ} (hpq : q < p)
    {a b m n : ℝ → ℂ} {a₀ b₀ : ℂ}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 a₀)) (hb : Tendsto b (𝓝[>] 0) (𝓝 b₀))
    (hm : ∀ r, ‖m r‖ = 1) (hn : ∀ r, ‖n r‖ = 1) :
    Tendsto (fun r => r ^ p * (a r * m r - b r * n r).re / r ^ q) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Complex.sub_re, mul_sub, sub_div, sub_zero] using
    (drift_wave_zero hpq ha hm).sub (drift_wave_zero hpq hb hn)

private theorem drift_quotient {p L : ℝ} {f d : ℝ → ℝ} (hp : 0 < p + 1)
    (hd : ∀ᶠ r in 𝓝[>] 0, HasDerivAt f (d r) r)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (ht : Tendsto (fun r => d r / r ^ p) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => f r / r ^ (p + 1)) (𝓝[>] 0) (𝓝 (L / (p + 1))) := by
  refine HasDerivAt.lhopital_zero_nhdsGT (g' := fun r => (p + 1) * r ^ p)
    hd ?_ ?_ hf (drift_rpow_zero hp) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl (show 0 < r from hr).ne')
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero hp.ne' (Real.rpow_pos_of_pos hr _).ne'
  · refine (ht.div_const (p + 1)).congr' (Eventually.of_forall fun r => ?_)
    rw [← div_mul_eq_div_div, mul_comm]

-- Differentiating the phase restores precisely the Riccati coefficient.
private theorem drift_phase_coeff {s α r : ℝ} (hα : 0 < α) (hr : 0 < r) (A : ℝ) (E : ℂ) :
    ((r ^ (s - 2) : ℝ) : ℂ) * (((A : ℂ) - E * (r : ℂ) ^ 2) / (4 * (α : ℂ))) *
        (2 * Complex.I * (wkbLocalK s α r : ℂ)) =
      (Complex.I / 2) * (((A / r ^ 2 : ℝ) : ℂ) - E) *
        (((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ) := by
  have hpow : r ^ (s - 2) = (r ^ (s / 2)) ^ 2 / r ^ 2 := by
    rw [Real.rpow_sub hr, Real.rpow_two, ← Real.rpow_two (r ^ (s / 2)),
      ← Real.rpow_mul hr.le, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hsqrt : (Real.sqrt α : ℂ) ^ 2 = (α : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hα.le]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsqrt' : (Real.sqrt α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  have hrp : ((r ^ (s / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  rw [hpow, wkbLocalK]
  push_cast
  rw [← hsqrt]
  field_simp
  ring

private theorem drift_norm_sq_deriv {r : ℝ} {ρ : ℝ → ℂ} {v : ℂ} (h : HasDerivAt ρ v r) :
    HasDerivAt (fun t => ‖ρ t‖ ^ 2) (2 * (conj (ρ r) * v).re) r := by
  have hc : HasDerivAt (fun t => conj (ρ t)) (conj v) r :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt r h
  have heq : (fun t => ‖ρ t‖ ^ 2) = fun t => (ρ t * conj (ρ t)).re := by
    funext t
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [heq]
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h.mul hc)).congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

-- The smallest extra power after division is s/2 - 3, positive for s > 6.
private theorem drift_from_correction {s c L : ℝ} (hs : 6 < s)
    {u w v : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 L))
    (hw : ∀ {p q : ℝ}, q < p → Tendsto (fun r => r ^ p * w r / r ^ q) (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun r => r ^ (s - 2) * v r / r ^ (s / 2)) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ r in 𝓝[>] 0, HasDerivAt (fun t => u t - 2 * (t ^ (s - 2) * w t))
      (c * r ^ (s / 2) * u r -
        2 * ((s - 2) * (r ^ (s - 3) * w r) + r ^ (s - 2) * v r)) r) :
    Tendsto (fun r => (u r - L) / r ^ (s / 2 + 1)) (𝓝[>] 0) (𝓝 (c * L / (s / 2 + 1))) := by
  let F := fun r => u r - 2 * (r ^ (s - 2) * w r) - L
  let D := fun r => c * r ^ (s / 2) * u r -
    2 * ((s - 2) * (r ^ (s - 3) * w r) + r ^ (s - 2) * v r)
  have hF : ∀ᶠ r in 𝓝[>] 0, HasDerivAt F (D r) r := hd.mono fun _ h => h.sub_const L
  have hb := hw (show s / 2 + 1 < s - 2 by linarith)
  have hb₀ : Tendsto (fun r => r ^ (s - 2) * w r) (𝓝[>] 0) (𝓝 0) := by
    simpa using hw (show 0 < s - 2 by linarith)
  have hF₀ : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa [F] using (hu.sub (hb₀.const_mul 2)).sub_const L
  have hD : Tendsto (fun r => D r / r ^ (s / 2)) (𝓝[>] 0) (𝓝 (c * L)) := by
    have hw' := hw (show s / 2 < s - 3 by linarith)
    have h := (hu.const_mul c).sub (((hw'.const_mul (s - 2)).add hv).const_mul 2)
    simp only [mul_zero, add_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hne := (Real.rpow_pos_of_pos (show 0 < r from hr) (s / 2)).ne'
    dsimp only [D]
    field_simp
  have h := (drift_quotient (by linarith : 0 < s / 2 + 1) hF hF₀ hD).add (hb.const_mul 2)
  rw [mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  dsimp only [F]
  ring

/-- Signed drift of the squared modulus in Theorem 3.1(4). This form also
holds when the limiting reflection coefficient vanishes. -/
theorem weyl_limit_circle_squared_modulus_drift
    {s α r₁ : ℝ} (hs : 6 < s) (hα : 0 < α) (hr₁ : 0 < r₁)
    (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ)
    (hρ_le : ∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1)
    (hρ_ode : ∀ r ∈ Ioc 0 r₁, HasDerivAt ρ (riccatiRHS s α ℓ E ρ r) r)
    {ρ_lim : ℂ} (hρ_tend : Tendsto ρ (𝓝[>] 0) (𝓝 ρ_lim)) :
    Tendsto (fun r => (‖ρ r‖ ^ 2 - ‖ρ_lim‖ ^ 2) / r ^ (s / 2 + 1)) (𝓝[>] 0)
      (𝓝 (2 * E.im * (Real.sqrt α)⁻¹ * ‖ρ_lim‖ ^ 2 / (s / 2 + 1))) := by
  let A : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16
  let d := riccatiRHS s α ℓ E ρ
  have hd : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨_, hbound⟩ := norm_riccatiRHS_le (s := s) hα hr₁ ℓ E ρ hρ_le
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.mono (Ioc_mem_nhdsGT hr₁) hbound) ?_
    simpa only [mul_zero] using (drift_rpow_zero (show 0 < s / 2 - 2 by linarith)).const_mul
      (2 * (|A| + ‖E‖ * r₁ ^ 2) / Real.sqrt α)
  -- Factor r^(s-2) out of the correction in the accelerated rate proof.
  -- The amplitudes a, b and their derivatives then have finite limits.
  let C := fun r : ℝ => ((A : ℂ) - E * (r : ℂ) ^ 2) / (4 * (α : ℂ))
  let C' := fun r : ℝ => -(E * (2 * (r : ℂ))) / (4 * (α : ℂ))
  let a := fun r => C r * conj (ρ r)
  let b := fun r => a r * ρ r ^ 2
  let a' := fun r => C' r * conj (ρ r) + C r * conj (d r)
  let b' := fun r => a' r * ρ r ^ 2 + a r * (2 * ρ r * d r)
  let m := fun r => Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ)))
  let n := fun r => Complex.exp (2 * Complex.I * (wkbPhase s α r : ℂ))
  let S := fun r => a r * m r - b r * n r
  let T := fun r => a' r * m r - b' r * n r
  have hm : ∀ r, ‖m r‖ = 1 := fun r => by simp [m, Complex.norm_exp]
  have hn : ∀ r, ‖n r‖ = 1 := fun r => by simp [n, Complex.norm_exp]
  have hC : Tendsto C (𝓝[>] 0) (𝓝 (C 0)) :=
    (show Continuous C by unfold C; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hC' : Tendsto C' (𝓝[>] 0) (𝓝 (C' 0)) :=
    (show Continuous C' by unfold C'; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ha := hC.mul hρ_tend.conj
  have hb := ha.mul (hρ_tend.pow 2)
  have ha' := (hC'.mul hρ_tend.conj).add (hC.mul hd.conj)
  have hb' := (ha'.mul (hρ_tend.pow 2)).add (ha.mul ((hρ_tend.const_mul 2).mul hd))
  refine drift_from_correction (w := fun r => (S r).re) (v := fun r => (T r).re)
    (c := 2 * E.im * (Real.sqrt α)⁻¹) hs (hρ_tend.norm.pow 2)
    (fun hpq => drift_waves_zero hpq ha hb hm hn)
    (drift_waves_zero (by linarith : s / 2 < s - 2) ha' hb' hm hn) ?_
  filter_upwards [Ioc_mem_nhdsGT hr₁] with r hr
  have hrp : 0 < r := hr.1
  have hρd : HasDerivAt ρ (d r) r := hρ_ode r hr
  have hconj : HasDerivAt (fun t => conj (ρ t)) (conj (d r)) r :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt r hρd
  have hCd : HasDerivAt C (C' r) r := by
    have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := by
      simpa using (hasDerivAt_id' r).ofReal_comp
    simpa [C, C'] using (((hx.fun_pow 2).const_mul E).const_sub (A : ℂ)).div_const (4 * (α : ℂ))
  have had : HasDerivAt a (a' r) r := hCd.mul hconj
  have hbd : HasDerivAt b (b' r) r := by
    have hsq : HasDerivAt (fun t => ρ t ^ 2) (2 * ρ r * d r) r := by
      simpa using hρd.fun_pow 2
    exact had.mul hsq
  let ω := 2 * Complex.I * (wkbLocalK s α r : ℂ)
  have hφ : HasDerivAt (fun t => 2 * Complex.I * (wkbPhase s α t : ℂ)) (-ω) r := by
    have h := hasDerivAt_wkbPhase (α := α) (by linarith : 2 < s) hrp
    simpa [ω] using h.ofReal_comp.const_mul (2 * Complex.I)
  have hmd : HasDerivAt m (ω * m r) r := by simpa [m, mul_comm] using hφ.neg.cexp
  have hnd : HasDerivAt n (-ω * n r) r := by simpa [n, mul_comm] using hφ.cexp
  have hSd : HasDerivAt S (T r + ω * (a r * m r + b r * n r)) r := by
    refine ((had.mul hmd).sub (hbd.mul hnd)).congr_deriv ?_
    dsimp only [T]
    ring
  have hSdRe : HasDerivAt (fun t => (S t).re) (T r + ω * (a r * m r + b r * n r)).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hSd
  have hp : HasDerivAt (fun t : ℝ => t ^ (s - 2)) ((s - 2) * r ^ (s - 3)) r := by
    simpa only [show s - 2 - 1 = s - 3 by ring] using
      Real.hasDerivAt_rpow_const (p := s - 2) (Or.inl hrp.ne')
  refine ((drift_norm_sq_deriv hρd).sub ((hp.mul hSdRe).const_mul 2)).congr_deriv ?_
  -- The phase derivative cancels both oscillatory terms of the ODE.
  let coef := (Complex.I / 2) * (((A / r ^ 2 : ℝ) : ℂ) - E) *
    (((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ)
  have hcoef : ((r ^ (s - 2) : ℝ) : ℂ) * C r * ω = coef := drift_phase_coeff hα hrp A E
  have hsplit : conj (ρ r) * d r = conj (ρ r) * (coef * (2 * ρ r)) +
      ((r ^ (s - 2) : ℝ) : ℂ) * (ω * (a r * m r + b r * n r)) := by
    have hR : d r = coef * (m r + 2 * ρ r + ρ r ^ 2 * n r) := rfl
    rw [hR, ← hcoef]
    dsimp only [b, a]
    ring
  have hmid : 2 * (conj (ρ r) * (coef * (2 * ρ r))).re =
      2 * E.im * ((Real.sqrt α)⁻¹ * r ^ (s / 2)) * ‖ρ r‖ ^ 2 :=
    riccati_normSq_nonoscillatory_cancellation s α ℓ E (ρ r) r
  rw [hsplit, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, mul_add, hmid]
  ring

/-- Theorem 3.1(4), leading drift for a nonzero limit. In the paper's units
the factor from the energy and length scales is `1 / Real.sqrt α`. -/
theorem weyl_limit_circle_leading_drift
    {s α r₁ : ℝ} (hs : 6 < s) (hα : 0 < α) (hr₁ : 0 < r₁)
    (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ)
    (hρ_le : ∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1)
    (hρ_ode : ∀ r ∈ Ioc 0 r₁, HasDerivAt ρ (riccatiRHS s α ℓ E ρ r) r)
    {ρ_lim : ℂ} (hρ_tend : Tendsto ρ (𝓝[>] 0) (𝓝 ρ_lim)) (hne : ‖ρ_lim‖ ≠ 0) :
    Tendsto (fun r => (‖ρ r‖ - ‖ρ_lim‖) / r ^ (s / 2 + 1)) (𝓝[>] 0)
      (𝓝 (‖ρ_lim‖ * 2 / (s + 2) * E.im / Real.sqrt α)) := by
  have hpos : 0 < ‖ρ_lim‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
  have hsq := weyl_limit_circle_squared_modulus_drift hs hα hr₁ ℓ E ρ hρ_le hρ_ode hρ_tend
  have ht := hsq.div (hρ_tend.norm.add_const ‖ρ_lim‖) (by positivity)
  have hc : 2 * E.im * (Real.sqrt α)⁻¹ * ‖ρ_lim‖ ^ 2 / (s / 2 + 1) /
      (‖ρ_lim‖ + ‖ρ_lim‖) = ‖ρ_lim‖ * 2 / (s + 2) * E.im / Real.sqrt α := by
    have hs' : 0 < s := by linarith
    field_simp
    ring
  rw [hc] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  have hsum : ‖ρ r‖ + ‖ρ_lim‖ ≠ 0 := by positivity
  rw [Pi.div_apply, div_eq_iff hsum]
  ring

end QuantumScattering

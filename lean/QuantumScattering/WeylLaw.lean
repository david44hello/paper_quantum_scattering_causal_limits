-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.PowerJost
public import QuantumScattering.WeylAmplitude
public import QuantumScattering.WeylDrift
public import QuantumScattering.WeylHolomorphic
public import QuantumScattering.WeylRates

/-! # Theorem 3.1(4). From one outgoing solution to the limiting reflection -/

@[expose] public section
noncomputable section
open scoped Topology ComplexConjugate
open Filter Set
open Complex (I)
namespace QuantumScattering
namespace PowerJost

variable {s α : ℝ} {ℓ : ℕ} (J : PowerJost s α ℓ)

private theorem phased_eq (r : ℝ) (z : ℂ) :
    J.phased r z = -powerRatio s α (J.u z) (J.v z) r := by
  simp only [phased, powerRatio, neg_mul, neg_neg]

theorem limit_law (hs : 2 < s) (hα : 0 < α) (z : ℂ) (hz : energy z) :
    J.LimitLaw z := by
  let ρ := powerRatio s α (J.u z) (J.v z)
  have hflux := J.flux z hz
  have hj (r : ℝ) (hr : 0 < r) : 0 < (conj (J.u z r) * J.v z r).im :=
    (hflux.2.1 r hr).1
  have bound : ∀ r ∈ Ioc (0 : ℝ) 1, ‖ρ r‖ ≤ 1 :=
    fun r hr => (norm_powerRatio_lt_one s hα hr.1 (J.L_pos hr.1 z hz)).le
  have ode : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt ρ (riccatiRHS s α ℓ z ρ r) r :=
    fun r hr => hasDerivAt_powerRatio hs hα ℓ z _ _ (J.hu z hz) (J.hv z hz)
      (fun _ h => J.u_ne_zero h z hz) (fun _ h => J.L_pos h z hz) r hr.1
  obtain ⟨a, ha, -⟩ := weyl_limit_circle_convergence hs hα zero_lt_one ℓ z ρ bound ode
  have hp : Tendsto (fun r => J.phased r z) (𝓝[>] 0) (𝓝 (-a)) :=
    ha.neg.congr' (Eventually.of_forall fun r => (J.phased_eq r z).symm)
  have hρ : J.limitReflection z = -a := hp.limUnder_eq
  obtain ⟨m, hm, -⟩ := weyl_minus_coeff_convergence hs hα ℓ z _ _ (J.hu z hz) (J.hv z hz)
    (fun r hr => norm_wkbY_le_two_mul_norm_wkbMinusCoeff s hα hr (hj r hr))
    (fun r hr => wkbMinusCoeff_ne_zero s hα hr (hj r hr))
  have hplus : Tendsto (wkbPlusCoeff s α (J.u z) (J.v z)) (𝓝[>] 0) (𝓝 (a * m)) := by
    refine (ha.mul hm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp only [ρ]
    rw [powerRatio_eq_wkbPlusCoeff_div_wkbMinusCoeff s hα hr (hj r hr),
      div_mul_cancel₀ _ (wkbMinusCoeff_ne_zero s hα hr (hj r hr))]
  obtain ⟨hgap, hne, _, hlt⟩ := coeff_ratio_limit_of_flux (J := radialCurrent (J.u z) (J.v z))
    hflux.2.2.1
    (by filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr using hflux.2.2.2 r hr)
    (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (current_eq_wkbCoeff_norm_sq_sub s hα hr (J.u z) (J.v z)).symm) hm hplus
  have hrate := weyl_limit_circle_rates_of_drift hs hα zero_lt_one ℓ z ρ bound ode ha
    (fun hs₆ => weyl_limit_circle_leading_drift hs₆ hα zero_lt_one ℓ z ρ bound ode ha)
  have hratio : -a = -(a * m / m) := by rw [mul_div_cancel_right₀ _ hne]
  unfold LimitLaw
  dsimp only
  rw [hρ, minus, hm.limUnder_eq, plus, hplus.limUnder_eq]
  refine ⟨hp, hm, hplus, hne, hflux.2.2.1.trans_le hgap, hratio, hratio.symm ▸ hlt, ?_⟩
  simpa only [WeylRates, ρ, norm_powerRatio, norm_neg] using hrate

/-- Local uniform convergence and holomorphy do not require differentiating
the rapidly oscillating phases with respect to the radius at zero. -/
theorem limit_holomorphic (hs : 2 < s) (hα : 0 < α) :
    TendstoLocallyUniformlyOn J.phased J.limitReflection (𝓝[>] 0) {z : ℂ | 0 < z.im} ∧
    DifferentiableOn ℂ J.limitReflection {z : ℂ | 0 < z.im} := by
  have hh (r : ℝ) (hr : 0 < r) : DifferentiableOn ℂ (J.phased r) {z : ℂ | 0 < z.im} :=
    (J.exterior_hol hα hr).const_mul _
  have hb (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : 0 < z.im) : ‖J.phased r z‖ ≤ 1 := by
    rw [J.phased_eq, norm_neg, norm_powerRatio]
    exact (J.exterior_lt_one hα hr z (Or.inl hz)).le
  have ht (z : ℂ) (hz : 0 < z.im) :=
    (J.limit_law hs hα z (Or.inl hz)).1
  exact ⟨weyl_limit_circle_locally_uniform _ _ hh hb ht,
    weyl_limit_circle_holomorphic _ _ hh hb ht⟩

end PowerJost
end QuantumScattering

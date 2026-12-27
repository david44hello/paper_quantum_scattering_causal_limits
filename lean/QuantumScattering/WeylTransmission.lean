-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.WeylLaw
public import QuantumScattering.WeylExpansion
public import QuantumScattering.JostUnique

/-!
# Unit short-range loss

For a unit incoming wave plus S times the outgoing wave, impose zero outgoing
short-range amplitude. This characterizes the complete-absorption coefficient
without taking any quotient by a possibly zero reflected wave.
-/

@[expose] public section
noncomputable section
open scoped Topology ComplexConjugate
open Asymptotics Filter
open Complex (I)
namespace QuantumScattering
namespace PowerJost

variable {s α : ℝ} {ℓ : ℕ} (J : PowerJost s α ℓ)

theorem noReturn_iff (hs : 2 < s) (hα : 0 < α) {E : ℝ} (hE : 0 < E) (X : ℂ) :
    J.NoReturn E X ↔ X = -conj (J.plus E) / J.minus E := by
  have hz : energy E := Or.inr ⟨hE, le_rfl⟩
  obtain ⟨_, hm, hp, hne, _⟩ := J.limit_law hs hα E hz
  have ht : Tendsto (wkbMinusCoeff s α (incident X (J.u E)) (incident X (J.v E)))
      (𝓝[>] 0) (𝓝 (conj (J.plus E) + X * J.minus E)) := by
    refine (hp.conj.add (hm.const_mul X)).congr' (Eventually.of_forall fun r => ?_)
    dsimp only [wkbMinusCoeff, wkbPlusCoeff, wkbY, wkbP, incident]
    rw [map_div₀, map_ofNat, map_mul, ← Complex.exp_conj]
    simp only [map_neg, map_sub, map_add, map_div₀, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, neg_neg]
    ring
  rw [eq_div_iff hne, ← add_eq_zero_iff_eq_neg', NoReturn]
  exact ⟨fun h => tendsto_nhds_unique ht h, fun h => h ▸ ht⟩

/-- At every radius the real outgoing wave has the same flux. -/
lemma real_current (h : J.Normalized) {E r : ℝ} (hE : 0 < E) (hr : 0 < r) :
    radialCurrent (J.u E) (J.v E) r = Real.sqrt E := by
  have hz : energy E := Or.inr ⟨hE, le_rfl⟩
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (radialCurrent (J.u E) (J.v E)) 0 x := by
    simpa only [Complex.ofReal_im, neg_zero, zero_mul] using
      hasDerivAt_radialCurrent (J.hu E hz x hx) (J.hv E hz x hx)
  have ht := radialCurrent_tendsto_of_wave (norm_planeWave ℓ (Real.sqrt E)) (h E hE).1 (h E hE).2
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := radialCurrent _ _ r)) ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun a ha => (hd a ha).differentiableAt.differentiableWithinAt)
    (fun a ha => (hd a ha).deriv) hr hx

theorem transmission (hs : 2 < s) (hα : 0 < α) (h : J.Normalized) (E : ℝ) (hE : 0 < E) :
    J.TransmissionLaw E := by
  have hz : energy E := Or.inr ⟨hE, le_rfl⟩
  obtain ⟨_, hm, hp, hn, _, heq, hlt, -⟩ := J.limit_law hs hα E hz
  have hflux : ‖J.minus E‖ ^ 2 - ‖J.plus E‖ ^ 2 = Real.sqrt E := by
    refine tendsto_nhds_unique_of_eventuallyEq ((hm.norm.pow 2).sub (hp.norm.pow 2))
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (current_eq_wkbCoeff_norm_sq_sub s hα hr (J.u E) (J.v E)).symm.trans
      (J.real_current h hE hr)
  refine ⟨⟨_, (J.noReturn_iff hs hα hE _).mpr rfl, fun X => (J.noReturn_iff hs hα hE X).mp⟩,
    fun X hX => ?_, ?_, by nlinarith [norm_nonneg (J.limitReflection E)], sub_le_self _ (sq_nonneg _)⟩
  · rw [(J.noReturn_iff hs hα hE X).mp hX, heq, norm_div, norm_neg, norm_neg, norm_div,
      Complex.norm_conj]
  · rw [heq, norm_neg, norm_div, div_pow, ← hflux, sub_div, div_self (pow_ne_zero 2
      (norm_ne_zero_iff.mpr hn))]

theorem universal (hs : 2 < s) (hα : 0 < α) (hd : J.Decays) (hn : J.Normalized) :
    J.UniversalLaw := by
  obtain ⟨hlu, hh⟩ := J.limit_holomorphic hs hα
  refine ⟨hlu, hh, fun z hz => ?_, fun K hK z hz => J.phase_limUnder_eq K hd hK z hz,
    J.transmission hs hα hn⟩
  have h := J.limit_law hs hα z hz
  exact ⟨h, weyl_expansion s hα _ _ h.2.1 h.2.2.1⟩

end PowerJost
end QuantumScattering

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.WeylTransmission
public import QuantumScattering.PowerFinite

/-!
# Complete absorption as the matching radius tends to zero

The shifted boundary equation at zero interior reflection cancels the
outgoing WKB coefficient of the total wave at the matching radius. This
identifies the limit of the finite-radius scattering amplitude in Theorem 3.1.
-/

@[expose] public section
noncomputable section
open scoped Topology ComplexConjugate
open Filter
open Complex (I)
namespace QuantumScattering
namespace PowerJost

variable {s α : ℝ} {ℓ : ℕ} (J : PowerJost s α ℓ)

-- The zero-reflection boundary trace is -i R √q times the coordinate Y - i P.
private lemma wkbMinusCoeff_zero_of_match (hα : 0 < α) {R : ℝ} (hR : 0 < R)
    (u v : ℝ → ℂ)
    (h : 0 = -(R : ℂ) * v R + (s / 4 : ℝ) * u R - I * scale s α R * u R) :
    wkbMinusCoeff s α u v R = 0 := by
  have hq : 0 < wkbLocalK s α R :=
    div_pos (Real.sqrt_pos.mpr hα) (Real.rpow_pos_of_pos hR _)
  have hr := Complex.ofReal_ne_zero.mpr hR.ne'
  have hb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have hb₂ : (Real.sqrt (wkbLocalK s α R) : ℂ) ^ 2 = (wkbLocalK s α R : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  suffices hy : wkbY s α u R - I * wkbP s α u v R = 0 by
    rw [wkbMinusCoeff, hy, mul_zero, zero_div]
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (mul_ne_zero hr hb))
  rw [mul_zero, ← neg_eq_zero, h, mul_sub, mul_mul_mul_comm I _ I, Complex.I_mul_I]
  unfold wkbY wkbP scale
  push_cast
  rw [← hb₂]
  field_simp
  ring

-- Conjugation exchanges the two WKB waves.
private lemma wkbMinusCoeff_incident (s α : ℝ) (X : ℂ) (u v : ℝ → ℂ) (R : ℝ) :
    wkbMinusCoeff s α (incident X u) (incident X v) R =
      conj (wkbPlusCoeff s α u v R) + X * wkbMinusCoeff s α u v R := by
  dsimp only [wkbMinusCoeff, wkbPlusCoeff, wkbY, wkbP, incident]
  rw [map_div₀, map_ofNat, map_mul, ← Complex.exp_conj]
  simp only [map_neg, map_sub, map_add, map_div₀, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, neg_neg]
  ring

/-- At zero interior reflection the scattering amplitude cancels the outgoing
WKB coefficient at every positive matching radius. -/
theorem scattering_zero_eq (hα : 0 < α) {R : ℝ} (hR : 0 < R) {E : ℝ} (hE : 0 < E) :
    J.scattering R E 0 = -conj (wkbPlusCoeff s α (J.u E) (J.v E) R) /
      wkbMinusCoeff s α (J.u E) (J.v E) R := by
  have hz : energy E := Or.inr ⟨hE, le_rfl⟩
  obtain ⟨hj, hu, hL⟩ := (J.flux E hz).2.1 R hR
  obtain ⟨_, _, _, _, _, _, _, hmatch, -⟩ :=
    powerLaw_matching s (scale_pos s hα hR) hR (J.u E R) (J.v E R) 0 hu hL (by simp)
  have hne := wkbMinusCoeff_ne_zero s hα hR (u := J.u E) (v := J.v E) hj
  rw [eq_div_iff hne, ← add_eq_zero_iff_eq_neg', ← wkbMinusCoeff_incident]
  apply wkbMinusCoeff_zero_of_match hα hR
  exact (zero_mul _).symm.trans hmatch

/-- The finite-radius complete-absorption amplitudes converge to the no-return
amplitude, with loss equal to the limiting exterior transmission. -/
theorem scattering_zero_tendsto (hs : 2 < s) (hα : 0 < α) {E : ℝ} (hE : 0 < E) :
    ∃ S, Tendsto (fun R => J.scattering R E 0) (𝓝[>] 0) (𝓝 S) ∧ J.NoReturn E S ∧
      1 - ‖S‖ ^ 2 = 1 - ‖J.limitReflection E‖ ^ 2 := by
  have hz : energy E := Or.inr ⟨hE, le_rfl⟩
  obtain ⟨_, hm, hp, hne, _, heq, -⟩ := J.limit_law hs hα E hz
  refine ⟨-conj (J.plus E) / J.minus E, ?_, (J.noReturn_iff hs hα hE _).mpr rfl, ?_⟩
  · refine (hp.conj.neg.div hm hne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact (J.scattering_zero_eq hα hR hE).symm
  · rw [heq, norm_div, norm_neg, norm_neg, norm_div, Complex.norm_conj]

end PowerJost
end QuantumScattering

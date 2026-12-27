-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.WeylAmplitude

/-! # Theorem 3.1(4). Expansion in the Liouville–Green basis at the origin -/

@[expose] public section

noncomputable section

namespace QuantumScattering

open scoped Topology
open Asymptotics Filter
open Complex (I)

/-- Both waves have the same amplitude. Replacing a coefficient by its limit
therefore costs only `o(r^(s/4))`, independently of the oscillating phase. -/
private lemma wkb_wave_error (s α : ℝ) {a : ℝ → ℂ} {c : ℂ}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 c)) (w : ℝ → ℂ)
    (hw : ∀ r, ‖w r‖ = (Real.sqrt (wkbLocalK s α r))⁻¹) :
    (fun r => (a r - c) * w r) =o[𝓝[>] 0] fun r : ℝ => r ^ (s / 4) := by
  have hcoeff : (fun r => a r - c) =o[𝓝[>] 0] fun _ => (1 : ℝ) := by
    rw [isLittleO_one_iff]
    simpa only [sub_self] using ha.sub_const c
  have hwave : w =O[𝓝[>] 0] fun r : ℝ => r ^ (s / 4) := by
    refine IsBigO.of_bound (Real.sqrt (Real.sqrt α))⁻¹ ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    apply le_of_eq
    rw [hw, wkbLocalK, Real.sqrt_div (Real.sqrt_nonneg α), inv_div,
      Real.sqrt_eq_rpow (r ^ (s / 2)), ← Real.rpow_mul hr.le,
      show s / 2 * (1 / 2) = s / 4 by ring, inv_mul_eq_div,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  simpa only [one_mul] using hcoeff.mul_isBigO hwave

/-- **Theorem 3.1(4).** The two coefficient limits give the WKB expansion
of the radial solution with remainder `o(r^(s/4))` as `r → 0⁺`. -/
theorem weyl_expansion (s : ℝ) {α : ℝ} (hα : 0 < α) (u v : ℝ → ℂ) {cm cp : ℂ}
    (hm : Tendsto (wkbMinusCoeff s α u v) (𝓝[>] 0) (𝓝 cm))
    (hp : Tendsto (wkbPlusCoeff s α u v) (𝓝[>] 0) (𝓝 cp)) :
    (fun r => u r - (cm * wkbMinusWave s α r + cp * wkbPlusWave s α r))
      =o[𝓝[>] 0] fun r : ℝ => r ^ (s / 4) := by
  have em := wkb_wave_error s α hm (wkbMinusWave s α) (by simp [wkbMinusWave, Complex.norm_exp])
  have ep := wkb_wave_error s α hp (wkbPlusWave s α) (by simp [wkbPlusWave, Complex.norm_exp])
  refine (em.add ep).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hq : 0 < wkbLocalK s α r :=
    div_pos (Real.sqrt_pos.mpr hα) (Real.rpow_pos_of_pos hr _)
  have hb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have hu : wkbMinusCoeff s α u v r * wkbMinusWave s α r +
      wkbPlusCoeff s α u v r * wkbPlusWave s α r = u r := by
    rw [wkbMinusWave, wkbPlusWave, mul_left_comm (wkbMinusCoeff s α u v r),
      mul_left_comm (wkbPlusCoeff s α u v r), ← mul_add, ← wkbY_eq_coeff_sum,
      wkbY, inv_mul_cancel_left₀ hb]
  rw [sub_mul, sub_mul, sub_add_sub_comm, hu]

end QuantumScattering

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.WeylZero

/-!
# Theorem 3.1(4) in the paper's length and energy units

The squared-modulus estimate controls the modulus at nonzero limits.
At zero, the oscillatory correction in `WeylZero` gives the full accelerated rate.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Asymptotics Filter Set

namespace QuantumScattering

/-- A positive, fixed change of length scale preserves each power bound. -/
private lemma weyl_isBigO_rescale {β p : ℝ} {f : ℝ → ℝ} (hβ : 0 < β)
    (h : f =O[𝓝[>] 0] fun r => r ^ p) :
    f =O[𝓝[>] 0] fun r => (r / β) ^ p := by
  refine (h.const_mul_right (inv_ne_zero (Real.rpow_pos_of_pos hβ p).ne')).congr' .rfl ?_
  filter_upwards [Ioc_mem_nhdsGT hβ] with r hr
  rw [Real.div_rpow hr.1.le hβ.le, inv_mul_eq_div]

/-- Convert both bounds and the drift coefficient from powers of r to powers of r/β_s. -/
private lemma weylRates_of_unscaled {s α : ℝ} {E : ℂ} {ρ : ℝ → ℂ} {ρ₀ : ℂ}
    (hs : 2 < s) (hα : 0 < α)
    (hmin : (fun r => ‖ρ r‖ - ‖ρ₀‖) =O[𝓝[>] 0] fun r => r ^ (min (s - 2) (s / 2 + 1)))
    (hacc : (E.im = 0 ∨ s ≤ 6) →
      (fun r => ‖ρ r‖ - ‖ρ₀‖) =O[𝓝[>] 0] fun r => r ^ (s - 2))
    (hdrift : 6 < s →
      Tendsto (fun r => (‖ρ r‖ - ‖ρ₀‖) / r ^ (s / 2 + 1)) (𝓝[>] 0)
        (𝓝 (‖ρ₀‖ * 2 / (s + 2) * E.im / Real.sqrt α))) :
    WeylRates s α E ρ ρ₀ := by
  let β_s : ℝ := α ^ (1 / (s - 2))
  have hβ : 0 < β_s := Real.rpow_pos_of_pos hα _
  refine ⟨weyl_isBigO_rescale hβ hmin, fun h => weyl_isBigO_rescale hβ (hacc h), fun hs₆ => ?_⟩
  have hβs : β_s ^ (s - 2) = α := by
    rw [show β_s = α ^ (s - 2)⁻¹ by simp [β_s], Real.rpow_inv_rpow hα.le (sub_pos.mpr hs).ne']
  have hpower : β_s ^ (s / 2 + 1) = Real.sqrt α * β_s ^ 2 := by
    rw [show s / 2 + 1 = (s - 2) * (1 / 2) + 2 by ring, Real.rpow_add hβ,
      Real.rpow_mul hβ.le, hβs, ← Real.sqrt_eq_rpow, Real.rpow_two]
  have hcoeff : ‖ρ₀‖ * 2 / (s + 2) * E.im / Real.sqrt α * β_s ^ (s / 2 + 1) =
      ‖ρ₀‖ * 2 / (s + 2) * (E.im / (1 / β_s ^ 2)) := by
    rw [hpower, ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hα).ne',
      div_div_eq_mul_div, div_one, mul_assoc]
  have ht := (hdrift hs₆).mul_const (β_s ^ (s / 2 + 1))
  rw [hcoeff] at ht
  refine ht.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hβ] with r hr
  rw [Real.div_rpow hr.1.le hβ.le, div_div_eq_mul_div, div_mul_eq_mul_div]

/-- At a nonzero limit the sum of the two moduli is bounded below by `‖ρ₀‖`.
This converts the squared-modulus estimate to either modulus bound. -/
private lemma weyl_modulus_isBigO_of_sq {ρ : ℝ → ℂ} {ρ₀ : ℂ} {b C p : ℝ}
    (hne : ‖ρ₀‖ ≠ 0) (hb : 0 < b)
    (hsq : ∀ r ∈ Ioc 0 b, |‖ρ r‖ ^ 2 - ‖ρ₀‖ ^ 2| ≤ C * r ^ p) :
    (fun r => ‖ρ r‖ - ‖ρ₀‖) =O[𝓝[>] 0] fun r => r ^ p := by
  have hpos : 0 < ‖ρ₀‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
  refine IsBigO.of_bound (C / ‖ρ₀‖) ?_
  filter_upwards [Ioc_mem_nhdsGT hb] with r hr
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _),
    div_mul_eq_mul_div, le_div_iff₀ hpos]
  refine le_trans ?_ (hsq r hr)
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) hpos.le), mul_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (abs_nonneg _)

/-- Theorem 3.1(4) for a bounded Riccati solution with a prescribed limit.
Only the leading drift at a nonzero limit is needed as a separate input. -/
theorem weyl_limit_circle_rates_of_drift
    {s α r₁ : ℝ} (hs : 2 < s) (hα : 0 < α) (hr₁ : 0 < r₁)
    (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ)
    (hρ_le : ∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1)
    (hρ_ode : ∀ r ∈ Ioc 0 r₁, HasDerivAt ρ (riccatiRHS s α ℓ E ρ r) r)
    {ρ₀ : ℂ} (hρ_tend : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (hdrift : 6 < s → ‖ρ₀‖ ≠ 0 →
      Tendsto (fun r => (‖ρ r‖ - ‖ρ₀‖) / r ^ (s / 2 + 1)) (𝓝[>] 0)
        (𝓝 (‖ρ₀‖ * 2 / (s + 2) * E.im / Real.sqrt α))) :
    WeylRates s α E ρ ρ₀ := by
  by_cases hz : ‖ρ₀‖ = 0
  · obtain rfl := norm_eq_zero.mp hz
    have hacc := weyl_limit_circle_modulus_rate_of_tendsto_zero
      hs hα hr₁ ℓ E ρ hρ_le hρ_ode hρ_tend
    refine weylRates_of_unscaled hs hα ?_ ?_ ?_
    · simp only [norm_zero, sub_zero]
      exact hacc.trans ((IsBigO.rpow_rpow_nhdsGE_zero_of_le (min_le_left _ _)
        (sub_pos.mpr hs).ne').mono (nhdsWithin_mono _ Ioi_subset_Ici_self))
    · intro _
      simpa only [norm_zero, sub_zero] using hacc
    · intro hs₆
      simpa only [norm_zero, sub_zero, zero_mul, zero_div] using
        weyl_limit_circle_modulus_div_rpow_of_tendsto_zero
          hs₆ hα hr₁ ℓ E ρ hρ_le hρ_ode hρ_tend
  · obtain ⟨L, hL, _, C_osc, C_γ, _, _, hsq⟩ :=
      weyl_limit_circle_accelerated_modulus_rate hs hα hr₁ ℓ E ρ hρ_le hρ_ode
    rw [tendsto_nhds_unique hL hρ_tend] at hsq
    have hb : 0 < min r₁ 1 := lt_min hr₁ zero_lt_one
    exact weylRates_of_unscaled hs hα
      (weyl_modulus_isBigO_of_sq (C := C_osc + C_γ * |E.im|) hz hb
        fun r hr => (hsq r hr).2.1)
      (fun h => weyl_modulus_isBigO_of_sq (C := C_osc + C_γ * |E.im|) hz hb
        fun r hr => (hsq r hr).2.2 h)
      (fun hs₆ => hdrift hs₆ hz)

end QuantumScattering

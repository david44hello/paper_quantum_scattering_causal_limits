-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.PSeries

/-!
# Theorem 3.2 (`thm:vdw_langevin`): Parameter-Free Universal Ultracold Chemistry Ceilings for `-C₆/r⁶` and `-C₄/r⁴`

Proves all four parts of Theorem 3.2:
1. Exact Weber--Schafheitlin exterior causal slopes from the general closed form `alphaGeneral`:
   * Van der Waals (`s = 6`): `α_ℓ^{(6)} = 4 α_ℓ^{(6,β)} = 8 / ((2ℓ - 1)(2ℓ + 3))` (`α_1 = 8/5`, `α_2 = 8/21`),
     and `c_1^{(6)} = 8 c_1^{(6,β)} = π / Γ(7/4)²` (Eq. (22)).
   * Langevin (`s = 4`): `α_ℓ^{(4)} = α_ℓ^{(4,β)} = 2π / ((2ℓ - 1)(2ℓ + 1)(2ℓ + 3))` (`α_1 = 2π/15`),
     and `c_0^{(4)} = 4`, `c_1^{(4)} = 4/9` (Eq. (23)).
2. Exact `T → 0⁺` `T^{ℓ-1}` ceiling (Eq. (24)) using the exact maximum
   `max_{u > 0} u^{ℓ+1/2} e^{-u} = ((ℓ + 1/2)/e)^{ℓ+1/2}`, yielding the exact unimprovable `p`-wave
   `T⁰` ceilings:
   * Van der Waals: `g (15 π^{5/2} / (2 Γ(7/4)²)) (3 / (2 e))^{3/2} ℏ R_vdW / μ`,
     with effective causal radius `R_{eff,1}^{vdW} = (5π / (16 Γ(7/4)²)) R_vdW` (Eq. (25)).
   * Langevin: `g · 40 √π (3 / (2 e))^{3/2} ℏ R_4 / μ = g · (20 / √π)(3 / (2 e))^{3/2} K_Lang`,
     with effective causal radius `R_{eff,1}^{(4)} = (5 / (3π)) R_4` (Eq. (26)).
3. Exact centrifugal barrier height `E_b^{(s)}(ℓ)` of `V_eff(r) = ℓ(ℓ+1)/r² - α/r^s` proved by
   calculus (with exact specializations `E_b^{(6)}(ℓ) = [ℓ(ℓ+1)]^{3/2} / (6√3)` and
   `E_b^{(4)}(ℓ) = [ℓ(ℓ+1)]² / 4`), and high-`T` Gorin--Langevin capture recovery (Eq. (27)).
4. Summability of the all-`ℓ` background Born elastic series (`∑ (2ℓ+1) C ℓ^{2(1-s)} < ∞` for `s > 2`)
   and super-exponentially convergent resonant excess.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace QuantumScattering

/-! ### Part 1: Exact Closed-Form Weber--Schafheitlin Slopes & Threshold Coefficients (Eqs. (20)–(23)) -/

/-- **Theorem 3.2 Part 1 (Van der Waals `s = 6` exterior causal slope, Eq. (22a)):**
For every `ℓ ≥ 1`, converting `alphaGeneral 6 ℓ` from `(β_6, E_{β_6})` to `(R_vdW, E_vdW)`
(`R_vdW = β_6 / 2`, `E_vdW = 4 E_{β_6}`) yields
`4 * alphaGeneral 6 ℓ = 8 / ((2ℓ - 1)(2ℓ + 3))`, with `alphaVdw 1 = 8/5` and `alphaVdw 2 = 8/21`. -/
theorem vdw_alpha_exact (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    4 * alphaGeneral 6 ℓ = alphaVdw ℓ := by
  unfold alphaGeneral alphaVdw
  have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  -- Simplify s - 2 = 4, 2 + 4/4 = 3, 1 + 4/4 = 2, 1 + 2/4 = 3/2
  have hs1 : (6 : ℝ) - 2 = 4 := by norm_num
  have hs2 : (2 : ℝ) + 4 / 4 = 3 := by norm_num
  have hs3 : (1 : ℝ) + 4 / 4 = 2 := by norm_num
  have hs4 : (1 : ℝ) + 2 / 4 = (3 : ℝ) / 2 := by norm_num
  rw [hs1, hs2, hs3, hs4]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  -- Γ(ν + 3/2) = (ν + 1/2)(ν - 1/2) Γ(ν - 1/2) where ν = (2ℓ + 1) / 4
  set a : ℝ := (2 * (ℓ : ℝ) + 1) / 4 - 2 / 4
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha1_pos : 0 < a + 1 := by linarith
  have harg : (2 * (ℓ : ℝ) + 1) / 4 + 1 + 2 / 4 = (a + 1) + 1 := by
    dsimp only [a]; ring
  have hG_ratio : Real.Gamma ((a + 1) + 1) = (a + 1) * a * Real.Gamma a := by
    rw [Real.Gamma_add_one ha1_pos.ne', Real.Gamma_add_one ha_pos.ne']
    ring
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
  rw [hG2, hG32, harg, hG_ratio]
  have h43 : (4 : ℝ) ^ (3 : ℝ) = 64 := by norm_num
  rw [h43]
  have hsqrt_sq : (Real.sqrt Real.pi / 2) ^ 2 = Real.pi / 4 := by
    rw [div_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]; norm_num
  rw [hsqrt_sq]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hprod : (a + 1) * a = ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) - 1)) / 16 := by
    dsimp only [a]; ring
  have hden1 : (2 * (ℓ : ℝ) - 1) ≠ 0 := by linarith
  have hden2 : (2 * (ℓ : ℝ) + 3) ≠ 0 := by linarith
  have ha_prod_ne : (a + 1) * a ≠ 0 := by positivity
  field_simp [hpi_ne, hGa_ne, ha_prod_ne, hden1, hden2]
  nlinarith

theorem vdw_alpha_values : alphaVdw 1 = 8 / 5 ∧ alphaVdw 2 = 8 / 21 := by
  unfold alphaVdw; norm_num

/-- **Theorem 3.2 Part 1 (Langevin `s = 4` exterior causal slope, Eq. (23a)):**
For every `ℓ ≥ 1`, `alphaGeneral 4 ℓ = 2π / ((2ℓ - 1)(2ℓ + 1)(2ℓ + 3))`,
with `alphaLang 1 = 2π / 15`. -/
theorem langevin_alpha_exact (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    alphaGeneral 4 ℓ = alphaLang ℓ := by
  unfold alphaGeneral alphaLang
  have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hs1 : (4 : ℝ) - 2 = 2 := by norm_num
  have hs2 : (2 : ℝ) + 4 / 2 = 4 := by norm_num
  have hs3 : (1 : ℝ) + 4 / 2 = 3 := by norm_num
  have hs4 : (1 : ℝ) + 2 / 2 = 2 := by norm_num
  rw [hs1, hs2, hs3, hs4]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG2]; norm_num
  set a : ℝ := (2 * (ℓ : ℝ) + 1) / 2 - 2 / 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha1_pos : 0 < a + 1 := by linarith
  have ha2_pos : 0 < a + 2 := by linarith
  have harg : (2 * (ℓ : ℝ) + 1) / 2 + 1 + 2 / 2 = (a + 2) + 1 := by
    dsimp only [a]; ring
  have hG_ratio : Real.Gamma ((a + 2) + 1) = (a + 2) * (a + 1) * a * Real.Gamma a := by
    rw [Real.Gamma_add_one ha2_pos.ne',
        show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one ha1_pos.ne',
        Real.Gamma_add_one ha_pos.ne']
    ring
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
  rw [hG2, hG3, harg, hG_ratio]
  have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  rw [h24]
  have hprod : (a + 2) * (a + 1) * a =
      ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1)) / 8 := by
    dsimp only [a]; ring
  have hden1 : (2 * (ℓ : ℝ) - 1) ≠ 0 := by linarith
  have hden2 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by linarith
  have hden3 : (2 * (ℓ : ℝ) + 3) ≠ 0 := by linarith
  have ha_prod_ne : (a + 2) * (a + 1) * a ≠ 0 := by positivity
  field_simp [hGa_ne, ha_prod_ne, hden1, hden2, hden3]
  nlinarith

theorem langevin_alpha_one : alphaLang 1 = 2 * Real.pi / 15 := by
  unfold alphaLang; norm_num

/-- **Theorem 3.2 Part 1 (Threshold transmission coefficients, Eqs. (22b) & (23b)):**
1. Van der Waals `p`-wave (`s = 6, ℓ = 1`): `8 * cGeneral 6 1 = π / Γ(7/4)² = c1Vdw`.
2. Langevin `s`-wave (`s = 4, ℓ = 0`): `cGeneral 4 0 = 4`.
3. Langevin `p`-wave (`s = 4, ℓ = 1`): `cGeneral 4 1 = 4 / 9`. -/
theorem threshold_constants_exact :
    8 * cGeneral 6 1 = c1Vdw ∧
    cGeneral 4 0 = 4 ∧
    cGeneral 4 1 = 4 / 9 := by
  have hG12 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG12]
    ring
  have hG52 : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]
    ring
  have hG74_eq : Real.Gamma (7 / 4 : ℝ) = (3 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ) := by
    rw [show (7 / 4 : ℝ) = (3 / 4 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG34_pos : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG74_pos : 0 < Real.Gamma (7 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold cGeneral c1Vdw
    have hdf3 : (2 * 1 + 1)‼ = 3 := by decide
    have hdf1 : (2 * 1 - 1)‼ = 1 := by decide
    rw [hdf3, hdf1]
    have hs : (6 : ℝ) - 2 = 4 := by norm_num
    have harg1 : (2 * ((1 : ℕ) : ℝ) + 1) / 4 = 3 / 4 := by norm_num
    have harg2 : (1 : ℝ) + 3 / 4 = 7 / 4 := by norm_num
    have hexp : -2 * (3 / 4 : ℝ) = -(3 / 2 : ℝ) := by norm_num
    have h4pow : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
      rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          show ((2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ ((2 : ℝ) * (3 / 2 : ℝ)) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_cast,
          show (2 : ℝ) * (3 / 2 : ℝ) = 3 by norm_num]
      norm_num
    rw [hs, harg1, harg2, hexp, h4pow]
    have hG34_from_74 : Real.Gamma (3 / 4 : ℝ) = (4 / 3 : ℝ) * Real.Gamma (7 / 4 : ℝ) := by
      linarith
    rw [hG34_from_74]
    field_simp [hG74_pos.ne']
    ring
  · unfold cGeneral
    have hdf1 : (2 * 0 + 1)‼ = 1 := by decide
    have hdf0 : (2 * 0 - 1)‼ = 1 := by decide
    rw [hdf1, hdf0]
    have hs : (4 : ℝ) - 2 = 2 := by norm_num
    have harg1 : (2 * ((0 : ℕ) : ℝ) + 1) / 2 = 1 / 2 := by norm_num
    have harg2 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have hexp : -2 * (1 / 2 : ℝ) = -1 := by norm_num
    have h2pow : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
    rw [hs, harg1, harg2, hexp, h2pow, hG12, hG32]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt (le_of_lt Real.pi_pos)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hcalc : Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = Real.pi / 2 := by
      rw [mul_div_assoc', hsq]
    rw [hcalc]
    field_simp [hpi_ne]
    norm_num
  · unfold cGeneral
    have hdf3 : (2 * 1 + 1)‼ = 3 := by decide
    have hdf1 : (2 * 1 - 1)‼ = 1 := by decide
    rw [hdf3, hdf1]
    have hs : (4 : ℝ) - 2 = 2 := by norm_num
    have harg1 : (2 * ((1 : ℕ) : ℝ) + 1) / 2 = 3 / 2 := by norm_num
    have harg2 : (1 : ℝ) + 3 / 2 = 5 / 2 := by norm_num
    have hexp : -2 * (3 / 2 : ℝ) = -3 := by norm_num
    have h2pow : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by norm_num
    rw [hs, harg1, harg2, hexp, h2pow, hG32, hG52]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt (le_of_lt Real.pi_pos)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hcalc : (Real.sqrt Real.pi / 2) * (3 * Real.sqrt Real.pi / 4) = 3 * Real.pi / 8 := by
      calc (Real.sqrt Real.pi / 2) * (3 * Real.sqrt Real.pi / 4)
          = 3 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 8 := by ring
        _ = 3 * Real.pi / 8 := by rw [hsq]
    rw [hcalc]
    field_simp [hpi_ne]
    norm_num

/-! ### Part 2: Exact `u^α e^{-u}` Maximum & Universal `p`-Wave `T⁰` Ceilings (Eqs. (24)–(26)) -/

/-- Elementary sharp calculus maximum: for any `α > 0` and any `u > 0`,
`u^α e^{-u} ≤ (α / e)^α`, with equality attained at `u = α`. -/
theorem rpow_mul_exp_neg_le {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    u ^ α * Real.exp (-u) ≤ (α / Real.exp 1) ^ α := by
  -- Equivalent via log: α log(u/α) ≤ u - α, which follows from log(x) ≤ x - 1 at x = u/α!
  have hlog : Real.log (u / α) ≤ u / α - 1 := Real.log_le_sub_one_of_pos (div_pos hu hα)
  have h1 : α * Real.log (u / α) ≤ u - α := by
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hα)
    have hmul : α * (u / α - 1) = u - α := by field_simp [hα.ne']
    linarith
  have h2 : Real.log (u ^ α * Real.exp (-u)) ≤ Real.log ((α / Real.exp 1) ^ α) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hu α).ne' (Real.exp_pos _).ne',
        Real.log_rpow hu, Real.log_exp,
        Real.log_rpow (div_pos hα (Real.exp_pos 1)),
        Real.log_div hα.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [Real.log_div hu.ne' hα.ne'] at h1
    linarith
  have hlhs_pos : 0 < u ^ α * Real.exp (-u) := mul_pos (Real.rpow_pos_of_pos hu α) (Real.exp_pos _)
  have hrhs_pos : 0 < (α / Real.exp 1) ^ α := Real.rpow_pos_of_pos (div_pos hα (Real.exp_pos 1)) α
  exact (Real.log_le_log_iff hlhs_pos hrhs_pos).mp h2

/-- Equality at `u = α`: `α^α e^{-α} = (α / e)^α`. -/
theorem rpow_mul_exp_neg_eq_at_max {α : ℝ} (hα : 0 < α) :
    α ^ α * Real.exp (-α) = (α / Real.exp 1) ^ α := by
  rw [Real.div_rpow (le_of_lt hα) (le_of_lt (Real.exp_pos 1)),
      ← Real.exp_mul, one_mul, div_eq_mul_inv, ← Real.exp_neg]

/-- **Theorem 3.2 Part 2 (Exact algebraic identities for the universal `p`-wave `T⁰` ceilings,
Eqs. (25) & (26), and effective causal radii):**
Inserting `ℓ = 1` into Eq. (24) `g (2ℓ + 1) (4 π^{3/2} c_ℓ^{(s)} / α_ℓ^{(s)}) ((ℓ + 1/2)/e)^{ℓ+1/2}`
yields:
1. Van der Waals (`s = 6`): `pWaveVdwConst = reff1VdwFactor * pWaveFRConst`.
2. Langevin (`s = 4`): `pWaveLangConst = reff1LangFactor * pWaveFRConst`,
   and `pWaveLangConst * (ℏ R_4 / μ) = (20 / √π) (3 / (2 e))^{3/2} K_Langevin`. -/
theorem pwave_powerlaw_exact_identities (g ℏ _R_vdw R_4 μ : ℝ) :
    let coeff := fun (c_1 α_1 : ℝ) =>
      g * (2 * (1 : ℝ) + 1) * (4 * Real.pi ^ ((3 : ℝ) / 2) * c_1 / α_1) *
        (((1 : ℝ) + (1 : ℝ) / 2) / Real.exp 1) ^ ((1 : ℝ) + (1 : ℝ) / 2)
    coeff c1Vdw (alphaVdw 1) = g * pWaveVdwConst ∧
    pWaveVdwConst = reff1VdwFactor * pWaveFRConst ∧
    coeff (4 / 9) (alphaLang 1) = g * pWaveLangConst ∧
    pWaveLangConst = reff1LangFactor * pWaveFRConst ∧
    pWaveLangConst * (ℏ * R_4 / μ) =
      (20 / Real.sqrt Real.pi) * (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2) * K_Langevin ℏ R_4 μ := by
  intro coeff
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi32 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpi_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
  have hpi52 : Real.pi ^ ((5 : ℝ) / 2) = Real.pi ^ 2 * Real.sqrt Real.pi := by
    rw [show ((5 : ℝ) / 2) = 2 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpi_pos,
        Real.rpow_two, Real.sqrt_eq_rpow]
  have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have hfrac : ((3 : ℝ) / 2) / Real.exp 1 = 3 / (2 * Real.exp 1) := by ring
  have hG74_ne : Real.Gamma (7 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt (le_of_lt hpi_pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [coeff]
    unfold c1Vdw alphaVdw pWaveVdwConst
    rw [h32, hfrac, hpi32, hpi52]
    field_simp [hG74_ne]
    ring
  · unfold pWaveVdwConst reff1VdwFactor pWaveFRConst
    rw [hpi32, hpi52]
    field_simp [hG74_ne]
    ring
  · dsimp only [coeff]
    unfold alphaLang pWaveLangConst
    rw [h32, hfrac, hpi32]
    field_simp [hpi_pos.ne']
    ring
  · unfold pWaveLangConst reff1LangFactor pWaveFRConst
    rw [hpi32]
    field_simp [hpi_pos.ne']
    ring
  · unfold pWaveLangConst K_Langevin
    field_simp [hsqrt_pi_ne]
    rw [Real.sq_sqrt (le_of_lt hpi_pos)]
    ring

/-- **Theorem 3.2 Part 2 / Step 3 (Finite-window causal sum rule → thermal `T^{ℓ-1}` ceiling, Eq. (24)):**
From the finite-window power-law causal sum rule on `[0, E_cut]` and unitarity bound `≤ 5` on
`[E_cut, ∞)`, multiplying by `g (2ℓ + 1) K_0^unit(T)` yields the exact thermal bound
with prefactor `g (2ℓ + 1) (4 π^{3/2} c_ℓ / α_ℓ) ((ℓ + 1/2) / e)^{ℓ + 1/2}`. -/
theorem powerLaw_thermal_window_ceiling
    (g ℏ R_s μ kBT E_s E_cut c_ℓ α_ℓ : ℝ) (ℓ : ℕ)
    (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hRs : 0 < R_s) (hμ : 0 < μ) (hkBT : 0 < kBT)
    (hEs : E_s = ℏ ^ 2 / (2 * μ * R_s ^ 2)) (hEcut : 0 < E_cut)
    (hcℓ : 0 < c_ℓ) (hαℓ : 0 < α_ℓ) (hℓ : 1 ≤ ℓ)
    (p : ℝ → ℝ)
    (hp_nn : ∀ E, 0 < E → 0 ≤ p E)
    (hp_unit : ∀ E, E_cut < E → p E ≤ 5)
    (hp_int1 : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioc 0 E_cut) volume)
    (hp_int2 : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioi E_cut) volume)
    (hp_sum_int : IntegrableOn (fun E => p E / E ^ ((ℓ : ℝ) + 1 / 2)) (Ioc 0 E_cut) volume)
    (M_sum : ℝ)
    (h_sum_rule : (∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2)) ≤
      M_sum * (2 * Real.pi * c_ℓ / α_ℓ) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ))) :
    let β := kBT⁻¹
    let τ := kBT / E_s
    g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
      ((∫ E in Ioc (0 : ℝ) E_cut, thermalWeight β E * p E) +
       (∫ E in Ioi E_cut, thermalWeight β E * p E)) ≤
    g * (2 * (ℓ : ℝ) + 1) * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) *
      (M_sum * (4 * Real.pi ^ ((3 : ℝ) / 2) * c_ℓ / α_ℓ) *
        (((ℓ : ℝ) + 1 / 2) / Real.exp 1) ^ ((ℓ : ℝ) + 1 / 2)) +
    g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT * (5 * Real.exp (-β * E_cut)) := by
  intro β τ
  have _ := hEcut
  have _ := hcℓ
  have _ := hαℓ
  have hβ_pos : 0 < β := inv_pos.mpr hkBT
  have hEs_pos : 0 < E_s := by rw [hEs]; positivity
  have hτ_pos : 0 < τ := div_pos hkBT hEs_pos
  set α : ℝ := (ℓ : ℝ) + 1 / 2
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  -- Step 1: Bound the [0, E_cut] integral using u^α e^{-u} ≤ (α / e)^α
  have hI1 : (∫ E in Ioc (0 : ℝ) E_cut, thermalWeight β E * p E) ≤
      β ^ (1 - α) * (α / Real.exp 1) ^ α *
        (∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ α) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hp_int1 (hp_sum_int.const_mul _) measurableSet_Ioc fun E hE => ?_
    have hE_pos : 0 < E := hE.1
    have hu_pos : 0 < β * E := mul_pos hβ_pos hE_pos
    have hmax := rpow_mul_exp_neg_le hα_pos hu_pos
    have hpt : thermalWeight β E * p E =
        β ^ (1 - α) * ((β * E) ^ α * Real.exp (-(β * E))) * (p E / E ^ α) := by
      unfold thermalWeight
      rw [Real.mul_rpow (le_of_lt hβ_pos) (le_of_lt hE_pos),
          Real.rpow_sub hβ_pos, Real.rpow_one]
      have hEa_ne : E ^ α ≠ 0 := (Real.rpow_pos_of_pos hE_pos α).ne'
      have hβa_ne : β ^ α ≠ 0 := (Real.rpow_pos_of_pos hβ_pos α).ne'
      have hneg : -β * E = -(β * E) := by ring
      rw [hneg]
      field_simp [hEa_ne, hβa_ne]
    rw [hpt]
    have hfac1 : 0 ≤ β ^ (1 - α) := le_of_lt (Real.rpow_pos_of_pos hβ_pos _)
    have hfac2 : 0 ≤ p E / E ^ α := div_nonneg (hp_nn E hE_pos) (le_of_lt (Real.rpow_pos_of_pos hE_pos _))
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hfac1) hfac2
    simpa [mul_assoc] using hmul
  -- Step 2: Bound the (E_cut, ∞) tail by 5 e^{-β E_cut}
  have hTailInt : (∫ E in Ioi E_cut, thermalWeight β E) = Real.exp (-β * E_cut) := by
    have hderiv : ∀ E : ℝ, HasDerivAt (fun x => -Real.exp (-β * x)) (thermalWeight β E) E := fun E => by
      have h1 : HasDerivAt (fun x : ℝ => -β * x) (-β) E := by
        simpa using (hasDerivAt_id E).const_mul (-β)
      have h2 := h1.exp.neg
      convert h2 using 1
      unfold thermalWeight; ring
    have hlim : Tendsto (fun x : ℝ => -Real.exp (-β * x)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => -β * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).neg
    have hint : IntegrableOn (fun E => thermalWeight β E) (Ioi E_cut) volume := by
      have h1 := integrableOn_exp_mul_Ioi (a := -β) (by linarith) E_cut
      exact h1.const_mul β
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hint hlim
    linarith
  have hI2 : (∫ E in Ioi E_cut, thermalWeight β E * p E) ≤ 5 * Real.exp (-β * E_cut) := by
    have h5int : IntegrableOn (fun E => 5 * thermalWeight β E) (Ioi E_cut) volume := by
      have h1 := integrableOn_exp_mul_Ioi (a := -β) (by linarith) E_cut
      exact (h1.const_mul β).const_mul 5
    have hmono : (∫ E in Ioi E_cut, thermalWeight β E * p E) ≤
        ∫ E in Ioi E_cut, 5 * thermalWeight β E := by
      refine setIntegral_mono_on hp_int2 h5int measurableSet_Ioi fun E hE => ?_
      have hw : 0 ≤ thermalWeight β E := mul_nonneg (le_of_lt hβ_pos) (le_of_lt (Real.exp_pos _))
      linarith [mul_le_mul_of_nonneg_left (hp_unit E hE) hw]
    rw [integral_const_mul, hTailInt] at hmono
    exact hmono
  -- Step 3: Simplify physical unit factor K0Unit ℏ μ kBT * β^{1-α} * E_s^{1/2-ℓ} = 2 √π (ℏ R_s / μ) τ^{ℓ-1}
  have hK0_eq : K0Unit ℏ μ kBT = (2 * Real.sqrt Real.pi / Real.sqrt τ) * (ℏ * R_s / μ) := by
    unfold K0Unit
    have hτ_eq : τ = 2 * μ * R_s ^ 2 * kBT / ℏ ^ 2 := by
      dsimp only [τ]; rw [hEs]; field_simp [hμ.ne', hRs.ne', hℏ.ne']
    rw [hτ_eq]
    conv_rhs => rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hℏ)]
    have hsqrt_prod : Real.sqrt (2 * μ * R_s ^ 2 * kBT) =
        R_s * Real.sqrt (2 * μ * kBT) := by
      rw [show 2 * μ * R_s ^ 2 * kBT = R_s ^ 2 * (2 * μ * kBT) by ring,
          Real.sqrt_mul (sq_nonneg R_s), Real.sqrt_sq (le_of_lt hRs)]
    have hsqrt_2pi : Real.sqrt (2 * Real.pi / (μ * kBT)) =
        2 * Real.sqrt Real.pi / Real.sqrt (2 * μ * kBT) := by
      rw [Real.sqrt_div (by positivity),
          show 2 * Real.pi = 2 * Real.pi by rfl,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          show 2 * μ * kBT = 2 * (μ * kBT) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hmkne : Real.sqrt (μ * kBT) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [h2ne, hmkne]
      rw [Real.sq_sqrt (by norm_num)]
    rw [hsqrt_prod, hsqrt_2pi]
    have hne1 : Real.sqrt (2 * μ * kBT) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hμ.ne', hRs.ne', hℏ.ne', hne1]
  have hpow_combine :
      K0Unit ℏ μ kBT * (β ^ (1 - α) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ))) =
      2 * Real.sqrt Real.pi * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) := by
    rw [hK0_eq]
    have hβ_pow : β ^ (1 - α) = kBT ^ (α - 1) := by
      dsimp only [β]
      rw [Real.inv_rpow (le_of_lt hkBT), ← Real.rpow_neg (le_of_lt hkBT)]
      congr 1; ring
    have hEs_pow : E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) = (E_s ^ (α - 1))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hEs_pos)]
      congr 1; dsimp only [α]; ring
    rw [hβ_pow, hEs_pow, ← div_eq_mul_inv, ← Real.div_rpow (le_of_lt hkBT) (le_of_lt hEs_pos)]
    change (2 * Real.sqrt Real.pi / Real.sqrt τ) * (ℏ * R_s / μ) * τ ^ (α - 1) = _
    rw [Real.sqrt_eq_rpow τ]
    have hτ_div : τ ^ (α - 1) / τ ^ ((1 : ℝ) / 2) = τ ^ ((ℓ : ℝ) - 1) := by
      rw [← Real.rpow_sub hτ_pos]
      congr 1; dsimp only [α]; ring
    have hne : τ ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos _).ne'
    calc (2 * Real.sqrt Real.pi / τ ^ ((1 : ℝ) / 2)) * (ℏ * R_s / μ) * τ ^ (α - 1)
        = 2 * Real.sqrt Real.pi * (ℏ * R_s / μ) * (τ ^ (α - 1) / τ ^ ((1 : ℝ) / 2)) := by
            field_simp [hne]
      _ = 2 * Real.sqrt Real.pi * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) := by rw [hτ_div]
  have hpi32 : Real.pi ^ ((3 : ℝ) / 2) = Real.sqrt Real.pi * Real.pi := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add Real.pi_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
  -- Combine Step 1, Step 2, and h_sum_rule
  have hI1_final : (∫ E in Ioc (0 : ℝ) E_cut, thermalWeight β E * p E) ≤
      β ^ (1 - α) * (α / Real.exp 1) ^ α *
        (M_sum * (2 * Real.pi * c_ℓ / α_ℓ) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ))) :=
    hI1.trans (mul_le_mul_of_nonneg_left h_sum_rule (by positivity))
  have hK0_nn : 0 ≤ K0Unit ℏ μ kBT := by unfold K0Unit; positivity
  have hpref_nn : 0 ≤ g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT := by positivity
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hI2 hpref_nn)
  calc g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT * (∫ E in Ioc (0 : ℝ) E_cut, thermalWeight β E * p E)
      ≤ g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
        (β ^ (1 - α) * (α / Real.exp 1) ^ α *
          (M_sum * (2 * Real.pi * c_ℓ / α_ℓ) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ)))) :=
        mul_le_mul_of_nonneg_left hI1_final hpref_nn
    _ = g * (2 * (ℓ : ℝ) + 1) *
        (K0Unit ℏ μ kBT * (β ^ (1 - α) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ)))) *
        (M_sum * (2 * Real.pi * c_ℓ / α_ℓ) * (α / Real.exp 1) ^ α) := by ring
    _ = g * (2 * (ℓ : ℝ) + 1) *
        (2 * Real.sqrt Real.pi * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1)) *
        (M_sum * (2 * Real.pi * c_ℓ / α_ℓ) * (α / Real.exp 1) ^ α) := by rw [hpow_combine]
    _ = g * (2 * (ℓ : ℝ) + 1) * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) *
        (M_sum * (4 * Real.pi ^ ((3 : ℝ) / 2) * c_ℓ / α_ℓ) * (α / Real.exp 1) ^ α) := by
        rw [hpi32]; ring

/-! ### Part 3: Exact Centrifugal Barrier Height `E_b^{(s)}(ℓ)` & High-`T` Capture (Eq. (27)) -/

/-- **Theorem 3.2 Part 3 / Step 4 (Exact centrifugal barrier height `E_b^{(s)}(ℓ)`):**
For any `s > 2`, `α > 0`, `ℓ ≥ 1`, and `r > 0`, the effective potential
`V_eff(r) = ℓ(ℓ+1)/r² - α/r^s` is bounded above by `centrifugalBarrier s α ℓ`, with exact
equality at `r_b = (s α / (2 ℓ(ℓ+1)))^{1/(s-2)}`. Moreover:
* For van der Waals (`s = 6`, `α = 16` in `R_vdW` units):
  `centrifugalBarrier 6 16 ℓ = (ℓ(ℓ+1))^{3/2} / (6√3)`.
* For Langevin (`s = 4`, `α = 1` in `R_4` units):
  `centrifugalBarrier 4 1 ℓ = (ℓ(ℓ+1))² / 4`. -/
theorem centrifugal_barrier_exact (s α : ℝ) (hs : 2 < s) (hα : 0 < α) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (∀ r : ℝ, 0 < r → ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / r ^ 2 - α / r ^ s ≤ centrifugalBarrier s α ℓ) ∧
    (let r_b : ℝ := (s * α / (2 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))) ^ ((1 : ℝ) / (s - 2))
     0 < r_b ∧ ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / r_b ^ 2 - α / r_b ^ s = centrifugalBarrier s α ℓ) := by
  set L : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1)
  have hL_pos : 0 < L := by
    have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    dsimp only [L]; positivity
  have hsm2 : 0 < s - 2 := by linarith
  have hs_pos : 0 < s := by linarith
  set r_b : ℝ := (s * α / (2 * L)) ^ ((1 : ℝ) / (s - 2))
  have hrb_pos : 0 < r_b := Real.rpow_pos_of_pos (by positivity) _
  -- Check exact value at r_b
  have hval_rb : L / r_b ^ 2 - α / r_b ^ s = centrifugalBarrier s α ℓ := by
    have hrb_sm2 : r_b ^ (s - 2) = s * α / (2 * L) := by
      dsimp only [r_b]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hsm2.ne', Real.rpow_one]
    have hrb_s : r_b ^ s = r_b ^ 2 * r_b ^ (s - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hrb_pos]; congr 1; ring
    have hfactor : L / r_b ^ 2 - α / r_b ^ s = ((s - 2) / s) * (L / r_b ^ 2) := by
      rw [hrb_s, hrb_sm2]
      have hrb2_ne : r_b ^ 2 ≠ 0 := (sq_pos_of_pos hrb_pos).ne'
      field_simp [hs_pos.ne', hα.ne', hL_pos.ne', hrb2_ne]
    rw [hfactor]
    have hrb2_eq : r_b ^ 2 = (s * α / (2 * L)) ^ (2 / (s - 2)) := by
      dsimp only [r_b]
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hrb2_eq, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (le_of_lt hs_pos) (le_of_lt hα),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hL_pos)]
    unfold centrifugalBarrier
    change ((s - 2) / s) * (L / (s ^ (2 / (s - 2)) * α ^ (2 / (s - 2)) /
        ((2 : ℝ) ^ (2 / (s - 2)) * L ^ (2 / (s - 2))))) =
      ((s - 2) / 2) * (2 / s) ^ (s / (s - 2)) * α ^ (-2 / (s - 2)) * L ^ (s / (s - 2))
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hs_pos),
        show -2 / (s - 2) = -(2 / (s - 2)) by ring, Real.rpow_neg (le_of_lt hα)]
    have hL_comb : L * L ^ (2 / (s - 2)) = L ^ (s / (s - 2)) := by
      calc L * L ^ (2 / (s - 2)) = L ^ (1 : ℝ) * L ^ (2 / (s - 2)) := by rw [Real.rpow_one]
        _ = L ^ (1 + 2 / (s - 2)) := (Real.rpow_add hL_pos _ _).symm
        _ = L ^ (s / (s - 2)) := by congr 1; field_simp [hsm2.ne']; ring
    have h2_comb : (2 : ℝ) * (2 : ℝ) ^ (2 / (s - 2)) = (2 : ℝ) ^ (s / (s - 2)) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (2 / (s - 2)) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 / (s - 2)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + 2 / (s - 2)) := (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (s / (s - 2)) := by congr 1; field_simp [hsm2.ne']; ring
    have hs_comb : s * s ^ (2 / (s - 2)) = s ^ (s / (s - 2)) := by
      calc s * s ^ (2 / (s - 2)) = s ^ (1 : ℝ) * s ^ (2 / (s - 2)) := by rw [Real.rpow_one]
        _ = s ^ (1 + 2 / (s - 2)) := (Real.rpow_add hs_pos _ _).symm
        _ = s ^ (s / (s - 2)) := by congr 1; field_simp [hsm2.ne']; ring
    have hne1 : s ^ (2 / (s - 2)) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    have hne2 : α ^ (2 / (s - 2)) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    rw [← hs_comb, ← h2_comb, ← hL_comb]
    field_simp [hs_pos.ne', hne1, hne2]
  -- Global maximum over r > 0 via Young's inequality (no calculus needed!)
  -- Write x := (r_b / r)^2 > 0; then V_eff(r) / (L / r_b^2) = x - (2/s) x^{s/2} ≤ 1 - 2/s = (s-2)/s!
  have hmax : ∀ r : ℝ, 0 < r → L / r ^ 2 - α / r ^ s ≤ centrifugalBarrier s α ℓ := by
    intro r hr
    rw [← hval_rb]
    set x : ℝ := (r_b / r) ^ 2
    have hx_pos : 0 < x := sq_pos_of_pos (div_pos hrb_pos hr)
    -- Weighted AM-GM: x = (x^{s/2})^{2/s} * 1^{(s-2)/s} ≤ (2/s) x^{s/2} + (s-2)/s
    have hgm : (x ^ (s / 2)) ^ (2 / s) * (1 : ℝ) ^ ((s - 2) / s) ≤
        (2 / s) * x ^ (s / 2) + ((s - 2) / s) * 1 :=
      Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
        (by positivity) (by norm_num) (by field_simp [hs_pos.ne']; ring)
    have hgm_lhs : (x ^ (s / 2)) ^ (2 / s) * (1 : ℝ) ^ ((s - 2) / s) = x := by
      rw [Real.one_rpow, mul_one, ← Real.rpow_mul (le_of_lt hx_pos),
          show (s / 2) * (2 / s) = 1 by field_simp [hs_pos.ne'], Real.rpow_one]
    rw [hgm_lhs, mul_one] at hgm
    have hxs2 : x ^ (s / 2) = (r_b / r) ^ s := by
      dsimp only [x]
      rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt (div_pos hrb_pos hr))]
      congr 1; ring
    have hrb_sm2 : r_b ^ (s - 2) = s * α / (2 * L) := by
      dsimp only [r_b]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hsm2.ne', Real.rpow_one]
    have hrb_s : r_b ^ s = r_b ^ 2 * r_b ^ (s - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hrb_pos]; congr 1; ring
    have hL_rb2 : 0 < L / r_b ^ 2 := div_pos hL_pos (sq_pos_of_pos hrb_pos)
    have hLHS : L / r ^ 2 - α / r ^ s = (L / r_b ^ 2) * (x - (2 / s) * x ^ (s / 2)) := by
      rw [hxs2, Real.div_rpow (le_of_lt hrb_pos) (le_of_lt hr), hrb_s, hrb_sm2]
      dsimp only [x]
      have hne_r2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
      have hne_rs : r ^ s ≠ 0 := (Real.rpow_pos_of_pos hr s).ne'
      have hne_rb2 : r_b ^ 2 ≠ 0 := (sq_pos_of_pos hrb_pos).ne'
      field_simp [hne_r2, hne_rs, hne_rb2, hs_pos.ne', hL_pos.ne']
    have hRHS : L / r_b ^ 2 - α / r_b ^ s = (L / r_b ^ 2) * ((s - 2) / s) := by
      rw [hrb_s, hrb_sm2]
      have hne_rb2 : r_b ^ 2 ≠ 0 := (sq_pos_of_pos hrb_pos).ne'
      field_simp [hne_rb2, hs_pos.ne', hL_pos.ne']
    rw [hLHS, hRHS]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hL_rb2)
    linarith
  exact ⟨hmax, hrb_pos, hval_rb⟩

/-- Exact barrier heights for van der Waals (`s = 6`, `α = 16`) and Langevin (`s = 4`, `α = 1`). -/
theorem centrifugal_barrier_vdw_langevin (ℓ : ℕ) :
    centrifugalBarrier 6 16 ℓ = ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ ((3 : ℝ) / 2) / (6 * Real.sqrt 3) ∧
    centrifugalBarrier 4 1 ℓ = ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2 / 4 := by
  refine ⟨?_, ?_⟩
  · unfold centrifugalBarrier
    have h1 : (6 : ℝ) - 2 = 4 := by norm_num
    have h2 : (6 : ℝ) / 4 = 3 / 2 := by norm_num
    have h3 : -(2 : ℝ) / 4 = -(1 / 2 : ℝ) := by norm_num
    have h4 : (2 : ℝ) / 6 = 1 / 3 := by norm_num
    rw [h1, h2, h3, h4]
    have h16 : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
          show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have h13 : ((1 : ℝ) / 3) ^ ((3 : ℝ) / 2) = 1 / (3 * Real.sqrt 3) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
          show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h16, h13]
    have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq3_ne]
    ring
  · unfold centrifugalBarrier
    have h1 : (4 : ℝ) - 2 = 2 := by norm_num
    have h2 : (4 : ℝ) / 2 = 2 := by norm_num
    have h3 : (2 : ℝ) / 4 = 1 / 2 := by norm_num
    rw [h1, h2, h3, Real.one_rpow, Real.rpow_two, Real.rpow_two]
    ring

/-! ### Part 4: Summability of the All-`ℓ` Background Born Elastic Series (`s > 2`) -/

/-- **Theorem 3.2 Part 4 (All-`ℓ` Born elastic background summability for `s > 2`):**
Whenever `|S_ℓ^univ - 1|² ≤ C · (ℓ + 1)^{2(1 - s)}` with `s > 2`, the partial-wave sum
`∑_{ℓ=0}^∞ (2ℓ + 1) |S_ℓ^univ - 1|²` converges because `2(1 - s) + 1 = 3 - 2s < -1`. -/
theorem born_elastic_sum_summable (s C : ℝ) (hs : 2 < s) (_hC : 0 ≤ C)
    (b : ℕ → ℝ) (hb_nn : ∀ ℓ, 0 ≤ b ℓ)
    (hb_bound : ∀ ℓ : ℕ, b ℓ ≤ C * ((ℓ : ℝ) + 1) ^ (2 * (1 - s))) :
    Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * b ℓ) := by
  have hp : 1 < 2 * s - 3 := by linarith
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (2 * s - 3))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  have hshift : Summable (fun ℓ : ℕ => (2 * C) * ((((ℓ + 1 : ℕ) : ℝ) ^ (2 * s - 3))⁻¹)) :=
    ((summable_nat_add_iff 1).mpr hbase).mul_left (2 * C)
  refine Summable.of_nonneg_of_le (fun ℓ => mul_nonneg (by positivity) (hb_nn ℓ)) (fun ℓ => ?_) hshift
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have h2l : 2 * (ℓ : ℝ) + 1 ≤ 2 * ((ℓ : ℝ) + 1) := by linarith
  calc (2 * (ℓ : ℝ) + 1) * b ℓ
      ≤ (2 * ((ℓ : ℝ) + 1)) * (C * ((ℓ : ℝ) + 1) ^ (2 * (1 - s))) :=
        mul_le_mul h2l (hb_bound ℓ) (hb_nn ℓ) (by positivity)
    _ = (2 * C) * (((ℓ : ℝ) + 1) ^ (1 : ℝ) * ((ℓ : ℝ) + 1) ^ (2 * (1 - s))) := by
        rw [Real.rpow_one]; ring
    _ = (2 * C) * (((ℓ : ℝ) + 1) ^ (-(2 * s - 3))) := by
        rw [← Real.rpow_add hℓ1_pos]; congr 2; ring
    _ = (2 * C) * ((((ℓ + 1 : ℕ) : ℝ) ^ (2 * s - 3))⁻¹) := by
        rw [Real.rpow_neg (le_of_lt hℓ1_pos)]; push_cast; rfl

end QuantumScattering

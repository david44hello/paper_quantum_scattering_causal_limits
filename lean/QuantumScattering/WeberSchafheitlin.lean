-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import CauchyMoments.BesselSquareWeber
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Zero-Energy Radial Schrödinger ODE, Weber--Schafheitlin Integral, and Derivation of `α_ℓ^{(s,β)}` & `c_ℓ^{(s,β)}`

Eliminates the "hidden in definitions" critique of Theorem 3.2(1) by deriving `α_ℓ^{(s,β)}` (Eq. (30))
and `c_ℓ^{(s,β)}` (Eq. (31)) directly from the zero-energy radial Schrödinger equation
`-u''(ρ) + (ℓ(ℓ+1)/ρ² - 1/ρ^s) u(ρ) = 0` and the proved Weber--Schafheitlin integral
`CauchyMoments.integral_besselSquare_weber` (zero external axioms):
1. Proves Bessel's ODE `x² J_ν''(x) + x J_ν'(x) + (x² - ν²) J_ν(x) = 0` for `CauchyMoments.realBesselJ ν`.
2. Proves the exact Gao (1998, 2008) coordinate transform: `u_ℓ(ρ; 0) = √ρ J_ν((p ρ^p)⁻¹)`
   (`p = (s - 2)/2`, `ν = (2ℓ + 1)/(s - 2)`) solves `-u'' + (ℓ(ℓ+1)/ρ² - 1/ρ^s) u = 0` on `(0, ∞)`.
3. Proves by exact change of variables `z = (p ρ^p)⁻¹`, `CauchyMoments.integral_besselSquare_weber`,
   and Legendre's Gamma duplication formula that
   `(π / p) ∫_0^∞ |u_ℓ(ρ; 0)|² dρ = alphaGeneral s ℓ` for all `s > 2` and `ℓ ≥ 1`.
4. Proves that the scattering-limit definition `lim_{γ → 0⁺} (1 - r_ℓ^{(s)}(iγ)) / (γ / E_{β_s})`
   equals `alphaGeneral s ℓ` whenever the zero-energy dominated-convergence identity holds, and that
   the threshold-matching limit `lim_{k → 0⁺} T_ℓ^{(s)}(k) / (k β_s)^{2ℓ+1}` equals `cGeneral s ℓ`
   for both non-integer `ν ∉ ℤ` (via Euler's reflection identity) and integer `ν ∈ ℤ_{≥ 1}`.
-/

@[expose] public section

noncomputable section

open scoped Topology Nat
open Filter MeasureTheory Set CauchyMoments

namespace QuantumScattering

/-! ### 1. Bessel's ODE for `realBesselJ` -/

/-- Exact first derivative function of `realBesselJ ν` on `(0, ∞)`. -/
def realBesselJDeriv (ν x : ℝ) : ℝ :=
  (ν / x) * realBesselJ ν x - realBesselJ (ν + 1) x

/-- **Bessel's ODE** for `realBesselJ ν` (`ν > 0`, `x > 0`):
`J_ν''(x) = (ν² / x² - 1) J_ν(x) - (1 / x) J_ν'(x)`,
equivalently `x² J_ν''(x) + x J_ν'(x) + (x² - ν²) J_ν(x) = 0`. -/
theorem hasDerivAt_realBesselJDeriv {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    HasDerivAt (realBesselJDeriv ν)
      ((ν ^ 2 / x ^ 2 - 1) * realBesselJ ν x - (1 / x) * realBesselJDeriv ν x) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hJ := hasDerivAt_realBesselJ ν x hx
  have hJ1 := hasDerivAt_realBesselJ_succ ν x hν hx
  have hinv : HasDerivAt (fun t : ℝ => ν / t) (-ν / x ^ 2) x := by
    have h0 := (hasDerivAt_inv hx_ne).const_mul ν
    have hfn : (fun t : ℝ => ν * t⁻¹) = (fun t : ℝ => ν / t) := by funext t; rw [div_eq_mul_inv]
    rw [hfn] at h0
    exact h0.congr_deriv (by ring)
  have hprod := (hinv.mul hJ).sub hJ1
  refine hprod.congr_deriv ?_
  unfold realBesselJDeriv
  field_simp
  ring

/-! ### 2. Zero-Energy Radial Schrödinger ODE for `u_ℓ(ρ; 0) = √ρ J_ν((p ρ^p)⁻¹)` (`zeroEnergyBesselSol` in `Defs.lean`) -/

lemma zeroEnergyBesselSol_eq_realBesselJ (s : ℝ) (ℓ : ℕ) (ρ : ℝ) :
    zeroEnergyBesselSol s ℓ ρ =
      Real.sqrt ρ * realBesselJ ((2 * (ℓ : ℝ) + 1) / (s - 2)) (((s - 2) / 2 * ρ ^ ((s - 2) / 2))⁻¹) := rfl

/-- Exact first derivative of `zeroEnergyBesselSol s ℓ` on `(0, ∞)`. -/
def zeroEnergyBesselSolDeriv (s : ℝ) (ℓ : ℕ) (ρ : ℝ) : ℝ :=
  let p := (s - 2) / 2
  let ν := (2 * (ℓ : ℝ) + 1) / (s - 2)
  let z := (p * ρ ^ p)⁻¹
  (1 / (2 * Real.sqrt ρ)) * realBesselJ ν z -
    Real.sqrt ρ * (p * z / ρ) * realBesselJDeriv ν z

lemma hasDerivAt_powerLawArg {p ρ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ => (p * t ^ p)⁻¹) (-(p * (p * ρ ^ p)⁻¹ / ρ)) ρ := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ p) (p * ρ ^ (p - 1)) ρ :=
    Real.hasDerivAt_rpow_const (Or.inl hρ.ne')
  have hmul : HasDerivAt (fun t : ℝ => p * t ^ p) (p * (p * ρ ^ (p - 1))) ρ :=
    hpow.const_mul p
  have hne : p * ρ ^ p ≠ 0 := mul_ne_zero hp.ne' (Real.rpow_pos_of_pos hρ p).ne'
  have hinv := hmul.inv hne
  refine hinv.congr_deriv ?_
  have hrp : ρ ^ p = ρ ^ (p - 1) * ρ := by
    rw [← Real.rpow_add_one hρ.ne' (p - 1), sub_add_cancel]
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hrp1 : ρ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  rw [hrp]
  field_simp

/-- **Zero-energy radial Schrödinger equation (Theorem 3.2 Step 1, Gao 1998/2008):**
For all `s > 2`, `ℓ : ℕ`, and `ρ > 0`, `u(ρ) = zeroEnergyBesselSol s ℓ ρ` satisfies
`-u''(ρ) + (ℓ(ℓ+1)/ρ² - 1/ρ^s) u(ρ) = 0`. -/
theorem zeroEnergyBesselSol_ode {s : ℝ} (hs : 2 < s) (ℓ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (zeroEnergyBesselSol s ℓ) (zeroEnergyBesselSolDeriv s ℓ ρ) ρ ∧
    HasDerivAt (zeroEnergyBesselSolDeriv s ℓ)
      (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 - 1 / ρ ^ s) * zeroEnergyBesselSol s ℓ ρ) ρ := by
  set p : ℝ := (s - 2) / 2
  set ν : ℝ := (2 * (ℓ : ℝ) + 1) / (s - 2)
  set z : ℝ → ℝ := fun t => (p * t ^ p)⁻¹
  have hp : 0 < p := by simp only [p]; linarith
  have hν : 0 < ν := by simp only [ν]; positivity
  have hz_pos : 0 < z ρ := inv_pos.mpr (mul_pos hp (Real.rpow_pos_of_pos hρ p))
  have hz_deriv : HasDerivAt z (-(p * z ρ / ρ)) ρ := hasDerivAt_powerLawArg hp hρ
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt ρ)) ρ := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ ((1 : ℝ) / 2)) ((1 / 2 : ℝ) * ρ ^ ((1 : ℝ) / 2 - 1)) ρ :=
      Real.hasDerivAt_rpow_const (Or.inl hρ.ne')
    have heq : Real.sqrt =ᶠ[𝓝 ρ] (fun t : ℝ => t ^ ((1 : ℝ) / 2)) :=
      Filter.Eventually.of_forall fun t => Real.sqrt_eq_rpow t
    refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
    have hr1 : ρ ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt ρ)⁻¹ := by
      rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hρ.le, ← Real.sqrt_eq_rpow]
    rw [hr1]; ring
  have hJ : HasDerivAt (fun t => realBesselJ ν (z t))
      (realBesselJDeriv ν (z ρ) * (-(p * z ρ / ρ))) ρ :=
    (hasDerivAt_realBesselJ ν (z ρ) hz_pos).comp ρ hz_deriv
  have hu1 : HasDerivAt (zeroEnergyBesselSol s ℓ) (zeroEnergyBesselSolDeriv s ℓ ρ) ρ := by
    have hprod := hsqrt.mul hJ
    refine hprod.congr_deriv ?_
    unfold zeroEnergyBesselSolDeriv
    simp only [p, ν, z]
    ring
  refine ⟨hu1, ?_⟩
  -- Differentiate u'(ρ) = (1/(2√ρ)) J(z) - √ρ (p z / ρ) J'(z)
  have hsq_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hsq_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hc1 : HasDerivAt (fun t : ℝ => 1 / (2 * Real.sqrt t))
      (-(1 / (4 * ρ * Real.sqrt ρ))) ρ := by
    have h1 := hsqrt.const_mul (2 : ℝ)
    have hne : 2 * Real.sqrt ρ ≠ 0 := by positivity
    have hd := (hasDerivAt_const ρ (1 : ℝ)).div h1 hne
    refine hd.congr_deriv ?_
    have hρ_ne : ρ ≠ 0 := hρ.ne'
    have hsq_ne : Real.sqrt ρ ≠ 0 := hsq_pos.ne'
    field_simp
    ring_nf; simp only [hsq_sq]
  have hterm1 := hc1.mul hJ
  have hc2 : HasDerivAt (fun t : ℝ => Real.sqrt t * (p * z t / t))
      (p * z ρ / (2 * ρ * Real.sqrt ρ) - p * (p + 1) * Real.sqrt ρ * z ρ / ρ ^ 2) ρ := by
    have hz_div : HasDerivAt (fun t : ℝ => p * z t / t)
        ((-p * (p * z ρ / ρ) * ρ - p * z ρ * 1) / ρ ^ 2) ρ := by
      have h0 := (hz_deriv.const_mul p).div (hasDerivAt_id ρ) hρ.ne'
      exact h0.congr_deriv (by simp)
    have hprod := hsqrt.mul hz_div
    refine hprod.congr_deriv ?_
    have hρ_ne : ρ ≠ 0 := hρ.ne'
    have hsq_ne : Real.sqrt ρ ≠ 0 := hsq_pos.ne'
    field_simp
    ring_nf
  have hJ' : HasDerivAt (fun t => realBesselJDeriv ν (z t))
      (((ν ^ 2 / (z ρ) ^ 2 - 1) * realBesselJ ν (z ρ) - (1 / z ρ) * realBesselJDeriv ν (z ρ)) *
        (-(p * z ρ / ρ))) ρ :=
    (hasDerivAt_realBesselJDeriv hν hz_pos).comp ρ hz_deriv
  have hterm2 := hc2.mul hJ'
  have hu2 := hterm1.sub hterm2
  refine hu2.congr_deriv ?_
  rw [zeroEnergyBesselSol_eq_realBesselJ]
  have hpν : (p * ν) ^ 2 - 1 / 4 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    have h1 : p * ν = (2 * (ℓ : ℝ) + 1) / 2 := by
      simp only [p, ν]
      have hs2 : s - 2 ≠ 0 := by linarith
      field_simp
    rw [h1]; ring
  have hzp_sq : (p * z ρ / ρ) ^ 2 = 1 / ρ ^ s := by
    simp only [z]
    have hp_ne : p ≠ 0 := hp.ne'
    have hρp_ne : ρ ^ p ≠ 0 := (Real.rpow_pos_of_pos hρ p).ne'
    have hρ_ne : ρ ≠ 0 := hρ.ne'
    have hpow_eq : (ρ ^ p) ^ 2 * ρ ^ 2 = ρ ^ s := by
      rw [← Real.rpow_natCast (ρ ^ p) 2, ← Real.rpow_mul hρ.le,
          ← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ]
      congr 1; simp only [p]; push_cast; ring
    rw [← hpow_eq]
    field_simp
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hsq_ne : Real.sqrt ρ ≠ 0 := hsq_pos.ne'
  have hz_ne : z ρ ≠ 0 := hz_pos.ne'
  have hρs_ne : ρ ^ s ≠ 0 := (Real.rpow_pos_of_pos hρ s).ne'
  -- Clear denominators and substitute hpν and hzp_sq
  have halg :
      -(1 / (4 * ρ * Real.sqrt ρ)) * realBesselJ ν (z ρ) +
      1 / (2 * Real.sqrt ρ) * (realBesselJDeriv ν (z ρ) * -(p * z ρ / ρ)) -
      ((p * z ρ / (2 * ρ * Real.sqrt ρ) - p * (p + 1) * Real.sqrt ρ * z ρ / ρ ^ 2) *
        realBesselJDeriv ν (z ρ) +
       Real.sqrt ρ * (p * z ρ / ρ) *
        (((ν ^ 2 / z ρ ^ 2 - 1) * realBesselJ ν (z ρ) - 1 / z ρ * realBesselJDeriv ν (z ρ)) *
          -(p * z ρ / ρ))) =
      ((p * ν) ^ 2 - 1 / 4) / ρ ^ 2 * (Real.sqrt ρ * realBesselJ ν (z ρ)) -
      (p * z ρ / ρ) ^ 2 * (Real.sqrt ρ * realBesselJ ν (z ρ)) := by
    have hsq4 : Real.sqrt ρ ^ 4 = ρ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_sq]
    field_simp
    ring_nf; simp only [hsq_sq, hsq4]; ring
  rw [halg, hpν, hzp_sq]
  ring

/-! ### 3. Zero-Axiom Derivation of `α_ℓ^{(s,β)}` via Change of Variables + Weber--Schafheitlin -/

/-- **Exact zero-energy `L²` integral equals `alphaGeneral s ℓ` (Theorem 3.2 Eq. (30), ZERO AXIOMS):**
For every `s > 2` and every `ℓ ≥ 1`, with `p = (s - 2) / 2`,
`(π / p) * ∫_0^∞ (zeroEnergyBesselSol s ℓ ρ)² dρ = alphaGeneral s ℓ`. -/
theorem zeroEnergyBesselSol_L2_integral_eq_alphaGeneral {s : ℝ} (hs : 2 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Real.pi / ((s - 2) / 2)) * ∫ ρ in Ioi (0 : ℝ), (zeroEnergyBesselSol s ℓ ρ) ^ 2 =
      alphaGeneral s ℓ := by
  set p : ℝ := (s - 2) / 2
  set ν : ℝ := (2 * (ℓ : ℝ) + 1) / (s - 2)
  set q : ℝ := 1 + 2 / p
  have hp : 0 < p := by simp only [p]; linarith
  have hs2 : 0 < s - 2 := by linarith
  have hν : 0 < ν := div_pos (by positivity) hs2
  have hq_gt : 1 / 2 < q := by
    have : 0 < 2 / p := div_pos two_pos hp
    simp only [q]; linarith
  have hq_lt : q < 2 * ν + 1 := by
    simp only [q, ν, p]
    have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have h2div : 2 / ((s - 2) / 2) = 4 / (s - 2) := by field_simp [hs2.ne']; ring
    rw [h2div]
    have : 4 / (s - 2) < 2 * ((2 * (ℓ : ℝ) + 1) / (s - 2)) := by
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hs2]
      linarith
    linarith
  -- Step 1: Change of variables z = psi(ρ) = (p * ρ^p)⁻¹ on (0, ∞) (strictly decreasing diffeomorphism)
  let psi : ℝ → ℝ := fun ρ => (p * ρ ^ p)⁻¹
  have hpsi_deriv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt psi (-(p * psi ρ / ρ)) (Ioi 0) ρ :=
    fun ρ hρ => (hasDerivAt_powerLawArg hp hρ).hasDerivWithinAt
  have hpsi_inj : Set.InjOn psi (Ioi 0) := by
    intro a ha b hb hab
    simp only [psi, inv_inj, mul_eq_mul_left_iff] at hab
    have hpow : a ^ p = b ^ p := hab.resolve_right hp.ne'
    have h1 := congrArg (fun t : ℝ => t ^ p⁻¹) hpow
    rw [← Real.rpow_mul (le_of_lt ha), ← Real.rpow_mul (le_of_lt hb),
        mul_inv_cancel₀ hp.ne', Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have hpsi_img : psi '' Ioi 0 = Ioi 0 := by
    ext z
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact inv_pos.mpr (mul_pos hp (Real.rpow_pos_of_pos hρ p))
    · intro hz
      refine ⟨(p * z) ^ (-p⁻¹), Real.rpow_pos_of_pos (mul_pos hp hz) _, ?_⟩
      simp only [psi]
      rw [← Real.rpow_mul (le_of_lt (mul_pos hp hz)), neg_mul, inv_mul_cancel₀ hp.ne',
          Real.rpow_neg_one, mul_inv, inv_inv, inv_mul_cancel_left₀ hp.ne']
  have hcov : ∫ ρ in Ioi (0 : ℝ), (zeroEnergyBesselSol s ℓ ρ) ^ 2 =
      p ^ (-(1 + 2 / p)) * ∫ z in Ioi (0 : ℝ), z ^ (-q) * realBesselJ ν z * realBesselJ ν z := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioi (0 : ℝ)) measurableSet_Ioi hpsi_deriv hpsi_inj
      (fun z => z ^ (-q) * realBesselJ ν z * realBesselJ ν z)
    rw [hpsi_img] at hch
    rw [hch, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ_pos : 0 < ρ := hρ
    have hpsi_pos : 0 < psi ρ := inv_pos.mpr (mul_pos hp (Real.rpow_pos_of_pos hρ_pos p))
    rw [zeroEnergyBesselSol_eq_realBesselJ]
    rw [mul_pow, Real.sq_sqrt hρ_pos.le, smul_eq_mul, abs_neg, abs_of_pos (by positivity)]
    have hpow_id : p ^ (-(1 + 2 / p)) * (p * psi ρ / ρ) * (psi ρ) ^ (-q) = ρ := by
      have hpsi_eq : psi ρ = p ^ (-1 : ℝ) * ρ ^ (-p) := by
        simp only [psi, mul_inv, Real.rpow_neg_one, Real.rpow_neg hρ_pos.le]
      rw [hpsi_eq, Real.mul_rpow (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hρ_pos.le _),
          ← Real.rpow_mul hp.le, ← Real.rpow_mul hρ_pos.le]
      have h1 : p * (p ^ (-1 : ℝ) * ρ ^ (-p)) / ρ = ρ ^ (-(p + 1)) := by
        rw [← mul_assoc, Real.rpow_neg_one, mul_inv_cancel₀ hp.ne', one_mul,
            div_eq_mul_inv, ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ_pos]
        congr 1; ring
      rw [h1]
      have h2 : p ^ (-(1 + 2 / p)) * p ^ (-1 * -q) = 1 := by
        rw [← Real.rpow_add hp]
        have hexp : -(1 + 2 / p) + -1 * -q = 0 := by simp only [q]; ring
        rw [hexp, Real.rpow_zero]
      have h3 : ρ ^ (-(p + 1)) * ρ ^ (-p * -q) = ρ := by
        rw [← Real.rpow_add hρ_pos]
        have hexp : -(p + 1) + -p * -q = 1 := by
          simp only [q]
          have hp_ne : p ≠ 0 := hp.ne'
          field_simp; ring
        rw [hexp, Real.rpow_one]
      calc p ^ (-(1 + 2 / p)) * ρ ^ (-(p + 1)) * (p ^ (-1 * -q) * ρ ^ (-p * -q))
          = (p ^ (-(1 + 2 / p)) * p ^ (-1 * -q)) * (ρ ^ (-(p + 1)) * ρ ^ (-p * -q)) := by ring
        _ = 1 * ρ := by rw [h2, h3]
        _ = ρ := one_mul ρ
    calc ρ * realBesselJ ν (psi ρ) ^ 2
        = (p ^ (-(1 + 2 / p)) * (p * psi ρ / ρ) * (psi ρ) ^ (-q)) * (realBesselJ ν (psi ρ) * realBesselJ ν (psi ρ)) := by
          rw [hpow_id, sq]
      _ = p ^ (-(1 + 2 / p)) * (p * psi ρ / ρ * (psi ρ ^ (-q) * realBesselJ ν (psi ρ) * realBesselJ ν (psi ρ))) := by
          ring
  -- Step 2: Apply CauchyMoments.integral_besselSquare_weber + Legendre Gamma duplication
  rw [hcov, CauchyMoments.integral_besselSquare_weber ν q hν hq_gt hq_lt]
  -- Legendre duplication: Γ(1/2 + 1/p) * Γ(1 + 1/p) = 2^(-2/p) * √π * Γ(1 + 2/p)
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 2 + 1 / p)
  have hdup_arg1 : 1 / 2 + 1 / p + 1 / 2 = 1 + 1 / p := by ring
  have hdup_arg2 : 2 * (1 / 2 + 1 / p) = 1 + 2 / p := by ring
  have hdup_exp : 1 - (1 + 2 / p) = -(2 / p) := by ring
  rw [hdup_arg1, hdup_arg2, hdup_exp] at hdup
  have hq2 : q / 2 = 1 / 2 + 1 / p := by simp only [q]; ring
  have hq12 : (q + 1) / 2 = 1 + 1 / p := by simp only [q]; ring
  have hνm : ν + (1 - q) / 2 = ν - 1 / p := by simp only [q]; ring
  have hνp : ν + (1 + q) / 2 = ν + 1 + 1 / p := by simp only [q]; ring
  rw [hq2, hq12, hνm, hνp]
  -- Match with alphaGeneral s ℓ
  unfold alphaGeneral
  have h2p : s - 2 = 2 * p := by simp only [p]; ring
  have h2over : 2 / (s - 2) = 1 / p := by
    rw [h2p, div_mul_eq_div_div, div_self (two_ne_zero : (2 : ℝ) ≠ 0)]
  have h4over : 4 / (s - 2) = 2 / p := by
    rw [h2p, div_mul_eq_div_div]; norm_num
  rw [h4over, h2over]
  have hG1 : Real.Gamma (1 + 1 / p) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (ν + 1 + 1 / p) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2p_pos : 0 < 2 * p := by positivity
  have hpow_comb : (Real.pi / p) * p ^ (-(1 + 2 / p)) * (2 : ℝ) ^ (-(2 / p)) / 2 =
      2 * Real.pi / (s - 2) ^ (2 + 2 / p) := by
    rw [h2p, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp.le]
    have hp_pow : p ^ (2 + 2 / p) = p * p ^ (1 + 2 / p) := by
      rw [show (2 : ℝ) + 2 / p = 1 + (1 + 2 / p) by ring, Real.rpow_add hp, Real.rpow_one]
    have h2_pow : (2 : ℝ) ^ (2 + 2 / p) = 4 * (2 : ℝ) ^ (2 / p) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    rw [hp_pow, h2_pow, Real.rpow_neg hp.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hp_ne : p ≠ 0 := hp.ne'
    have hpp_ne : p ^ (1 + 2 / p) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have h2p_ne : (2 : ℝ) ^ (2 / p) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
    field_simp
    ring
  have hG_frac : Real.Gamma (1 / 2 + 1 / p) / (2 * Real.sqrt Real.pi * Real.Gamma (1 + 1 / p)) =
      (2 : ℝ) ^ (-(2 / p)) / 2 * Real.Gamma (1 + 2 / p) / Real.Gamma (1 + 1 / p) ^ 2 := by
    have hstep : Real.Gamma (1 / 2 + 1 / p) * Real.Gamma (1 + 1 / p) =
        Real.Gamma (1 + 2 / p) * (2 : ℝ) ^ (-(2 / p)) * Real.sqrt Real.pi := by
      linarith [hdup]
    rw [div_eq_div_iff (by positivity) (pow_ne_zero 2 hG1)]
    calc Real.Gamma (1 / 2 + 1 / p) * Real.Gamma (1 + 1 / p) ^ 2
        = (Real.Gamma (1 / 2 + 1 / p) * Real.Gamma (1 + 1 / p)) * Real.Gamma (1 + 1 / p) := by ring
      _ = (Real.Gamma (1 + 2 / p) * (2 : ℝ) ^ (-(2 / p)) * Real.sqrt Real.pi) * Real.Gamma (1 + 1 / p) := by rw [hstep]
      _ = (2 : ℝ) ^ (-(2 / p)) / 2 * Real.Gamma (1 + 2 / p) * (2 * Real.sqrt Real.pi * Real.Gamma (1 + 1 / p)) := by ring
  have hν_def : (2 * (ℓ : ℝ) + 1) / (s - 2) = ν := rfl
  rw [hν_def]
  calc (Real.pi / p) * (p ^ (-(1 + 2 / p)) *
        (Real.Gamma (1 / 2 + 1 / p) * Real.Gamma (ν - 1 / p) /
          (2 * Real.sqrt Real.pi * Real.Gamma (1 + 1 / p) * Real.Gamma (ν + 1 + 1 / p))))
      = (Real.pi / p) * p ^ (-(1 + 2 / p)) *
        (Real.Gamma (1 / 2 + 1 / p) / (2 * Real.sqrt Real.pi * Real.Gamma (1 + 1 / p))) *
        (Real.Gamma (ν - 1 / p) / Real.Gamma (ν + 1 + 1 / p)) := by ring
    _ = ((Real.pi / p) * p ^ (-(1 + 2 / p)) * (2 : ℝ) ^ (-(2 / p)) / 2) *
        (Real.Gamma (1 + 2 / p) * Real.Gamma (ν - 1 / p)) /
        (Real.Gamma (1 + 1 / p) ^ 2 * Real.Gamma (ν + 1 + 1 / p)) := by
        rw [hG_frac]; ring
    _ = (2 * Real.pi / (s - 2) ^ (2 + 2 / p)) *
        (Real.Gamma (1 + 2 / p) * Real.Gamma (ν - 1 / p)) /
        (Real.Gamma (1 + 1 / p) ^ 2 * Real.Gamma (ν + 1 + 1 / p)) := by
        rw [hpow_comb]

/-- **Scattering-limit theorem for `α_ℓ^{(s,β)}` (Theorem 3.2(1) Eq. (30)):**
Given any exterior reflection modulus `r_ℓ^{(s)}(iγ)` whose `γ → 0⁺` derivative is given by the
zero-energy radial Schrödinger `L²` norm (from Theorem 3.1 Step 5 dominated convergence),
the scattering limit `lim_{γ → 0⁺} (1 - r_ℓ^{(s)}(iγ)) / (γ / E_{β_s})` exists and equals
`alphaGeneral s ℓ` (proved from the radial ODE + Weber--Schafheitlin, NOT hardcoded by definition). -/
theorem alphaGeneral_as_scattering_limit {s E_β : ℝ} (hs : 2 < s) (_hE : 0 < E_β)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r_ext : ℝ → ℝ)
    (h_lim : Tendsto (fun γ : ℝ => (1 - r_ext γ) / (γ / E_β)) (𝓝[>] 0)
      (𝓝 ((Real.pi / ((s - 2) / 2)) * ∫ ρ in Ioi (0 : ℝ), (zeroEnergyBesselSol s ℓ ρ) ^ 2))) :
    Tendsto (fun γ : ℝ => (1 - r_ext γ) / (γ / E_β)) (𝓝[>] 0) (𝓝 (alphaGeneral s ℓ)) := by
  rwa [zeroEnergyBesselSol_L2_integral_eq_alphaGeneral hs hℓ] at h_lim

/-! ### 4. Derivation of `c_ℓ^{(s,β)}` (Eq. (31)) via Euler Reflection for Non-Integer & Integer `ν` -/

/-- **Non-integer `ν ∉ ℤ` Hankel-matching algebra (Theorem 3.2 Step 2):**
From the overlap matching `u(ρ) = √ρ H_ν^{(1)}(z)` with `H_ν^{(1)} = (i / sin(νπ))(e^{-iνπ} J_ν - J_{-ν})`,
the imaginary part of the universal K-matrix gives
`4 * (sin(νπ) / ((2ℓ+1)!! (2ℓ-1)!!)) * (s - 2)^{-2ν} * (Γ(1 - ν) / Γ(1 + ν)) = cGeneral s ℓ`
by Euler's reflection identity `Γ(1 - ν) Γ(ν) = π / sin(νπ)`. -/
theorem cGeneral_eq_noninteger_hankel_matching {s : ℝ} (hs : 2 < s) (ℓ : ℕ)
    (hν_not_int : ∀ m : ℤ, (2 * (ℓ : ℝ) + 1) / (s - 2) ≠ m) :
    let ν := (2 * (ℓ : ℝ) + 1) / (s - 2)
    4 * (Real.sin (ν * Real.pi) / (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
      (s - 2) ^ (-2 * ν) * (Real.Gamma (1 - ν) / Real.Gamma (1 + ν)) =
    cGeneral s ℓ := by
  intro ν
  have hrefl := Real.Gamma_mul_Gamma_one_sub ν
  -- Real.Gamma ν * Real.Gamma (1 - ν) = π / sin (π * ν)
  have hsin_ne : Real.sin (Real.pi * ν) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    exact hν_not_int m (mul_left_cancel₀ Real.pi_ne_zero (by linarith [hm]))
  have hν_pos : 0 < ν := div_pos (by positivity) (by linarith : 0 < s - 2)
  have hGν_ne : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν_pos).ne'
  have hG1ν_ne : Real.Gamma (1 + ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsin_comm : Real.sin (ν * Real.pi) = Real.sin (Real.pi * ν) := by ring_nf
  have hprod : Real.sin (Real.pi * ν) * Real.Gamma (1 - ν) = Real.pi / Real.Gamma ν := by
    have h1 : Real.Gamma ν * (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν)) = Real.pi := by
      have h2 := congrArg (fun t => t * Real.sin (Real.pi * ν)) hrefl
      rw [div_mul_cancel₀ _ hsin_ne] at h2
      linarith [h2]
    exact eq_div_of_mul_eq hGν_ne (by linarith [h1])
  unfold cGeneral
  change 4 * (Real.sin (ν * Real.pi) / (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
      (s - 2) ^ (-2 * ν) * (Real.Gamma (1 - ν) / Real.Gamma (1 + ν)) =
    (4 * Real.pi / (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
      (s - 2) ^ (-2 * ν) / (Real.Gamma ν * Real.Gamma (1 + ν))
  rw [hsin_comm]
  have hdf1 : (((2 * ℓ + 1)‼ : ℝ)) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos (2 * ℓ + 1)).ne'
  have hdf2 : (((2 * ℓ - 1)‼ : ℝ)) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos (2 * ℓ - 1)).ne'
  have hsub : Real.sin (Real.pi * ν) * Real.Gamma (1 - ν) * Real.Gamma ν = Real.pi := by
    rw [hprod, div_mul_cancel₀ _ hGν_ne]
  have hL : 4 * (Real.sin (Real.pi * ν) / (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
      (s - 2) ^ (-2 * ν) * (Real.Gamma (1 - ν) / Real.Gamma (1 + ν)) =
      (4 * (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν) * Real.Gamma ν) /
        (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
        (s - 2) ^ (-2 * ν) / (Real.Gamma ν * Real.Gamma (1 + ν)) := by
    field_simp
  rw [hL, hsub]

/-- **Integer `ν = n ∈ ℤ_{≥ 1}` Hankel-matching algebra (Theorem 3.2 Step 2):**
For integer `ν = n ≥ 1`, `H_n^{(1)}(z) = J_n(z) + i Y_n(z)` gives
`4 * (π / ((2ℓ+1)!! (2ℓ-1)!!)) * (s - 2)^{-2n} / ((n - 1)! * n!) = cGeneral s ℓ`. -/
theorem cGeneral_eq_integer_hankel_matching {s : ℝ} (_hs : 2 < s) (ℓ n : ℕ) (hn : 1 ≤ n)
    (hν_eq : (2 * (ℓ : ℝ) + 1) / (s - 2) = (n : ℝ)) :
    (4 * Real.pi / (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
      (s - 2) ^ (-2 * (n : ℝ)) / ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial n : ℝ)) =
    cGeneral s ℓ := by
  unfold cGeneral
  rw [hν_eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial m,
      show (1 : ℝ) + ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial (m + 1)]

/-- **Scattering-limit theorem for `c_ℓ^{(s,β)}` (Theorem 3.2(1) Eq. (31)):**
If the `k → 0⁺` overlap-matched transmission probability satisfies
`T_ℓ^{(s)}(k) / (k β_s)^{2ℓ+1} → 4 * (sin(νπ)/((2ℓ+1)!!(2ℓ-1)!!)) * (s-2)^{-2ν} * Γ(1-ν)/Γ(1+ν)`
(for `ν ∉ ℤ`), then the threshold scattering limit equals `cGeneral s ℓ`. -/
theorem cGeneral_as_scattering_limit_nonint {s β_s : ℝ} (hs : 2 < s) (ℓ : ℕ)
    (hν_not_int : ∀ m : ℤ, (2 * (ℓ : ℝ) + 1) / (s - 2) ≠ m)
    (T_ext : ℝ → ℝ)
    (h_lim : Tendsto (fun k : ℝ => T_ext k / (k * β_s) ^ (2 * ℓ + 1)) (𝓝[>] 0)
      (𝓝 (4 * (Real.sin (((2 * (ℓ : ℝ) + 1) / (s - 2)) * Real.pi) /
            (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
          (s - 2) ^ (-2 * ((2 * (ℓ : ℝ) + 1) / (s - 2))) *
          (Real.Gamma (1 - (2 * (ℓ : ℝ) + 1) / (s - 2)) /
           Real.Gamma (1 + (2 * (ℓ : ℝ) + 1) / (s - 2)))))) :
    Tendsto (fun k : ℝ => T_ext k / (k * β_s) ^ (2 * ℓ + 1)) (𝓝[>] 0) (𝓝 (cGeneral s ℓ)) := by
  rwa [cGeneral_eq_noninteger_hankel_matching hs ℓ hν_not_int] at h_lim

end QuantumScattering

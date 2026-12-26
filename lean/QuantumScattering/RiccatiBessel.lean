-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.FiniteRangeHerglotz
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Exact Riccati--Bessel and Riccati--Hankel Functions, Nicholson's Identity, and Exterior DtN `L_ℓ(E)`

Defines the exact Riccati--Hankel and Riccati--Bessel functions `ĥ_ℓ^{(1)}, ĥ_ℓ^{(2)}, ĵ_ℓ, ŷ_ℓ`
via their finite Rayleigh / Bessel-polynomial representation, and proves directly from Mathlib
(using only Lean's 3 standard axioms):
1. Three-term recurrence `ĥ_{ℓ+2}^{(1)}(z) = ((2ℓ+3)/z) ĥ_{ℓ+1}^{(1)}(z) - ĥ_ℓ^{(1)}(z)` and
   derivative identities `ĥ_ℓ^{(1)'}(z) = ((ℓ+1)/z) ĥ_ℓ^{(1)}(z) - ĥ_{ℓ+1}^{(1)}(z)`.
2. Exact radial spherical Bessel ODE `u''(z) + (1 - ℓ(ℓ+1)/z²) u(z) = 0`.
3. Exact Wronskian `ĥ_ℓ^{(2)} ĥ_ℓ^{(1)'} - ĥ_ℓ^{(2)'} ĥ_ℓ^{(1)} = 2i` (i.e. `ĵ_ℓ ŷ_ℓ' - ĵ_ℓ' ŷ_ℓ = 1`).
4. **Nicholson's identity**: `ĵ_ℓ(x)² + ŷ_ℓ(x)² = ‖ĥ_ℓ^{(1)}(x)‖² = nicholsonPoly ℓ x` for all
   `ℓ : ℕ` and `x ∈ ℝ`, `x ≠ 0` (via the Appell 3rd-order ODE for `ĥ_ℓ^{(1)} ĥ_ℓ^{(2)}`).
5. **Theorem 2.1 Eq. (11)** for the actual Riccati--Hankel function `u(r) = ĥ_ℓ^{(1)}(kr)`:
   nonvanishing `ĥ_ℓ^{(1)}(kR) ≠ 0`, `Im L_ℓ(E) = (2μγR / (ℏ² |ĥ_ℓ^{(1)}(kR)|²)) ∫_R^∞ |ĥ_ℓ^{(1)}(kr)|² dr > 0`,
   boundary value `Im L_ℓ(k² + i0⁺) = P_ℓ(kR)`, high-energy growth `Im L_ℓ(iγ) → ∞`,
   and uniform low-energy lower bound `Im L_ℓ(i/β) ≥ c₀ (k_th R)² / (2ℓ - 1)`.
6. **Exact `k₀ R = 1/2` Riccati--Hankel values** (`L_0(1/2) = i/2`, `L_1(1/2) = -4/5 + i/10`,
   `P_0(1/2) = 1/2`, `P_1(1/2) = 1/10`), connecting Theorem 4.1(3)'s Huygens super-absorber
   directly to the true spherical Hankel functions.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Topology
open Filter MeasureTheory Set Polynomial

namespace QuantumScattering

/-! ### 1. Coefficient Identities, Recurrence, Derivative, and Radial ODE (Definitions in `Defs.lean`) -/

lemma besselPolyCoeff_zero (ℓ : ℕ) : besselPolyCoeff ℓ 0 = 1 := by
  simp only [besselPolyCoeff, Nat.zero_le, ↓reduceIte, add_zero, Nat.sub_zero,
    Nat.factorial_zero, Nat.cast_one, one_mul]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ))

lemma besselPolyCoeff_of_gt {ℓ k : ℕ} (hk : ℓ < k) : besselPolyCoeff ℓ k = 0 := by
  simp [besselPolyCoeff, Nat.not_le.mpr hk]

lemma besselPolyCoeff_pos {ℓ k : ℕ} (hk : k ≤ ℓ) : 0 < besselPolyCoeff ℓ k := by
  simp only [besselPolyCoeff, hk, ↓reduceIte]
  positivity

/-- Coefficient identity for `θ_{ℓ+1}(w) - θ_ℓ(w) = ((ℓ+1)/w) θ_ℓ(w) - θ_ℓ'(w)`:
for every `k ≥ 1`, `c(ℓ+1, k) - c(ℓ, k) = 2 (ℓ + k) c(ℓ, k - 1)`. -/
lemma besselPolyCoeff_step_deriv (ℓ k : ℕ) (hk1 : 1 ≤ k) :
    besselPolyCoeff (ℓ + 1) k - besselPolyCoeff ℓ k =
      2 * ((ℓ : ℝ) + (k : ℝ)) * besselPolyCoeff ℓ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  by_cases hm : m + 1 ≤ ℓ
  · have hm1 : m + 1 ≤ ℓ + 1 := by omega
    have hm0 : m ≤ ℓ := by omega
    simp only [besselPolyCoeff, hm, hm1, hm0, ↓reduceIte]
    have h1 : ℓ + 1 + (m + 1) = (ℓ + m + 1) + 1 := by omega
    have h2 : ℓ + (m + 1) = ℓ + m + 1 := by omega
    have h3 : ℓ + 1 - (m + 1) = ℓ - m := by omega
    have h4 : ℓ - m = (ℓ - (m + 1)) + 1 := by omega
    rw [h1, h2, h3, Nat.factorial_succ (ℓ + m + 1), Nat.factorial_succ m,
        h4, Nat.factorial_succ (ℓ - (m + 1)), ← h4]
    have hcast : ((ℓ - m : ℕ) : ℝ) = (ℓ : ℝ) - (m : ℝ) := Nat.cast_sub hm0
    have hfac_lm : (Nat.factorial (ℓ + m + 1) : ℝ) = ((ℓ : ℝ) + (m : ℝ) + 1) * (Nat.factorial (ℓ + m) : ℝ) := by
      rw [Nat.factorial_succ (ℓ + m)]; push_cast; ring
    have hf1 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hf2 : (Nat.factorial (ℓ - (m + 1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hlm_ne : ((ℓ - (m + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hlm_pos : ((ℓ - m : ℕ) : ℝ) ≠ 0 := by rw [hcast]; linarith [show (m : ℝ) + 1 ≤ (ℓ : ℝ) by exact_mod_cast hm]
    push_cast
    field_simp
    rw [hcast, hfac_lm]; ring
  · by_cases heq : m = ℓ
    · subst heq
      simp only [besselPolyCoeff, le_refl, Nat.not_le.mpr (Nat.lt_succ_self m), ↓reduceIte,
        sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
      have h1 : m + 1 + (m + 1) = (2 * m + 1) + 1 := by omega
      have h2 : m + m = 2 * m := by omega
      rw [h1, h2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), Nat.factorial_succ m]
      have hf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · have hgt1 : ℓ + 1 < m + 1 := by omega
      have hgt2 : ℓ < m + 1 := by omega
      have hgt3 : ℓ < m := by omega
      simp [besselPolyCoeff, Nat.not_le.mpr hgt1, Nat.not_le.mpr hgt2, Nat.not_le.mpr hgt3]

/-- Coefficient recurrence for `θ_{ℓ+2} - θ_ℓ = ((2ℓ+3)/w) θ_{ℓ+1}`:
for every `k ≥ 1`, `c(ℓ+2, k) - c(ℓ, k) = 2 (2ℓ+3) c(ℓ+1, k - 1)`. -/
lemma besselPolyCoeff_recurrence (ℓ k : ℕ) (hk1 : 1 ≤ k) :
    besselPolyCoeff (ℓ + 2) k - besselPolyCoeff ℓ k =
      2 * (2 * (ℓ : ℝ) + 3) * besselPolyCoeff (ℓ + 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  by_cases hm : m + 1 ≤ ℓ
  · have hm1 : m + 1 ≤ ℓ + 2 := by omega
    have hm2 : m ≤ ℓ + 1 := by omega
    simp only [besselPolyCoeff, hm, hm1, hm2, ↓reduceIte]
    have h1 : ℓ + 2 + (m + 1) = (ℓ + m + 1) + 2 := by omega
    have h2 : ℓ + (m + 1) = ℓ + m + 1 := by omega
    have h3 : ℓ + 1 + m = ℓ + m + 1 := by omega
    have h4 : ℓ + 2 - (m + 1) = (ℓ - (m + 1)) + 2 := by omega
    have h5 : ℓ + 1 - m = (ℓ - (m + 1)) + 2 := by omega
    rw [h1, h2, h3, h4, h5,
        Nat.factorial_succ (ℓ + m + 2), Nat.factorial_succ (ℓ + m + 1),
        Nat.factorial_succ (ℓ - (m + 1) + 1), Nat.factorial_succ (ℓ - (m + 1)),
        Nat.factorial_succ m]
    have hcast : ((ℓ - (m + 1) : ℕ) : ℝ) = (ℓ : ℝ) - (m : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) hm; push_cast at this; linarith
    have hf1 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hf2 : (Nat.factorial (ℓ - (m + 1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hd1 : ((ℓ - (m + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : ((ℓ - (m + 1) : ℕ) : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    nlinarith [hcast]
  · by_cases heq1 : m = ℓ
    · subst heq1
      simp only [besselPolyCoeff, show m + 1 ≤ m + 2 by omega, show m ≤ m + 1 by omega,
        Nat.not_le.mpr (Nat.lt_succ_self m), ↓reduceIte, sub_zero]
      have h1 : m + 2 + (m + 1) = (2 * m + 1) + 2 := by omega
      have h2 : m + 1 + m = 2 * m + 1 := by omega
      have h3 : m + 2 - (m + 1) = 1 := by omega
      have h4 : m + 1 - m = 1 := by omega
      rw [h1, h2, h3, h4, Nat.factorial_one,
          Nat.factorial_succ (2 * m + 2), Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m]
      have hf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · by_cases heq2 : m = ℓ + 1
      · subst heq2
        simp only [besselPolyCoeff, le_refl, Nat.not_le.mpr (by omega : ℓ < ℓ + 1 + 1),
          ↓reduceIte, sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
        have h1 : ℓ + 2 + (ℓ + 1 + 1) = (2 * ℓ + 2) + 2 := by omega
        have h2 : ℓ + 1 + (ℓ + 1) = 2 * ℓ + 2 := by omega
        rw [h1, h2, Nat.factorial_succ (2 * ℓ + 3), Nat.factorial_succ (2 * ℓ + 2),
            Nat.factorial_succ (ℓ + 1)]
        have hf : (Nat.factorial (ℓ + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne : ((ℓ : ℝ) + 1 + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      · have hgt1 : ℓ + 2 < m + 1 := by omega
        have hgt2 : ℓ < m + 1 := by omega
        have hgt3 : ℓ + 1 < m := by omega
        simp [besselPolyCoeff, Nat.not_le.mpr hgt1, Nat.not_le.mpr hgt2, Nat.not_le.mpr hgt3]

/-- Exact algebraic recurrence for `besselTheta`:
`θ_{ℓ+2}(w) = ((2ℓ + 3) / w) θ_{ℓ+1}(w) + θ_ℓ(w)`. -/
theorem besselTheta_recurrence (ℓ : ℕ) {w : ℂ} (hw : w ≠ 0) :
    besselTheta (ℓ + 2) w = ((2 * (ℓ : ℂ) + 3) / w) * besselTheta (ℓ + 1) w + besselTheta ℓ w := by
  unfold besselTheta
  have hsum_ext : ∑ k ∈ Finset.range (ℓ + 1), ((besselPolyCoeff ℓ k : ℂ) / (2 * w) ^ k) =
      ∑ k ∈ Finset.range (ℓ + 3), ((besselPolyCoeff ℓ k : ℂ) / (2 * w) ^ k) := by
    refine Finset.sum_subset (Finset.range_mono (by omega : ℓ + 1 ≤ ℓ + 3)) ?_
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [besselPolyCoeff_of_gt (by omega : ℓ < k)]
  rw [hsum_ext, ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [besselPolyCoeff_zero, Complex.ofReal_one, pow_zero, div_one, sub_self, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hrec := besselPolyCoeff_recurrence ℓ (m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at hrec
  have hrecC : (besselPolyCoeff (ℓ + 2) (m + 1) : ℂ) - (besselPolyCoeff ℓ (m + 1) : ℂ) =
      2 * (2 * (ℓ : ℂ) + 3) * (besselPolyCoeff (ℓ + 1) m : ℂ) := by
    exact_mod_cast hrec
  rw [← sub_div, hrecC, pow_succ]
  have h2w : (2 * w) ^ m ≠ 0 := pow_ne_zero m (mul_ne_zero two_ne_zero hw)
  field_simp

/-- Exact derivative of `besselTheta ℓ` at `w ≠ 0`:
`θ_ℓ'(w) = (1 + (ℓ + 1)/w) θ_ℓ(w) - θ_{ℓ+1}(w)`. -/
theorem hasDerivAt_besselTheta (ℓ : ℕ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (besselTheta ℓ)
      ((1 + ((ℓ : ℂ) + 1) / w) * besselTheta ℓ w - besselTheta (ℓ + 1) w) w := by
  have hterm : ∀ k ∈ Finset.range (ℓ + 1),
      HasDerivAt (fun z : ℂ => (besselPolyCoeff ℓ k : ℂ) / (2 * z) ^ k)
        (-(k : ℂ) * (besselPolyCoeff ℓ k : ℂ) / (w * (2 * w) ^ k)) w := by
    intro k _
    have hpow : HasDerivAt (fun z : ℂ => (2 * z) ^ k) ((k : ℂ) * (2 * w) ^ (k - 1) * 2) w := by
      have h1 : HasDerivAt (fun z : ℂ => 2 * z) 2 w := by
        simpa using (hasDerivAt_id w).const_mul (2 : ℂ)
      exact h1.pow k
    have hne : (2 * w) ^ k ≠ 0 := pow_ne_zero k (mul_ne_zero two_ne_zero hw)
    have hd := (hasDerivAt_const w (besselPolyCoeff ℓ k : ℂ)).div hpow hne
    refine hd.congr_deriv ?_
    cases k with
    | zero => simp
    | succ m =>
      have h2w : (2 * w) ^ m ≠ 0 := pow_ne_zero m (mul_ne_zero two_ne_zero hw)
      simp only [Nat.add_sub_cancel, zero_mul, zero_sub, pow_succ]
      push_cast
      field_simp
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  have h_ext : ∑ k ∈ Finset.range (ℓ + 1), ((besselPolyCoeff ℓ k : ℂ) / (2 * w) ^ k) =
      ∑ k ∈ Finset.range (ℓ + 2), ((besselPolyCoeff ℓ k : ℂ) / (2 * w) ^ k) := by
    refine Finset.sum_subset (Finset.range_mono (by omega : ℓ + 1 ≤ ℓ + 2)) ?_
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [besselPolyCoeff_of_gt (by omega : ℓ < k)]
  have h_diff : besselTheta (ℓ + 1) w - besselTheta ℓ w =
      ∑ m ∈ Finset.range (ℓ + 1),
        (2 * ((ℓ : ℂ) + (m : ℂ) + 1) * (besselPolyCoeff ℓ m : ℂ)) / (2 * w) ^ (m + 1) := by
    unfold besselTheta
    rw [h_ext, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [besselPolyCoeff_zero, Complex.ofReal_one, pow_zero, div_one, sub_self, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hs := besselPolyCoeff_step_deriv ℓ (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at hs
    have hsC : (besselPolyCoeff (ℓ + 1) (m + 1) : ℂ) - (besselPolyCoeff ℓ (m + 1) : ℂ) =
        2 * ((ℓ : ℂ) + (m : ℂ) + 1) * (besselPolyCoeff ℓ m : ℂ) := by
      have : ((ℓ : ℝ) + ((m + 1 : ℕ) : ℝ)) = (ℓ : ℝ) + (m : ℝ) + 1 := by push_cast; ring
      rw [this] at hs
      exact_mod_cast hs
    rw [← sub_div, hsC]
  have h_rhs : (1 + ((ℓ : ℂ) + 1) / w) * besselTheta ℓ w - besselTheta (ℓ + 1) w =
      (((ℓ : ℂ) + 1) / w) * besselTheta ℓ w - (besselTheta (ℓ + 1) w - besselTheta ℓ w) := by ring
  rw [h_rhs, h_diff]
  unfold besselTheta
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2w : (2 * w) ^ m ≠ 0 := pow_ne_zero m (mul_ne_zero two_ne_zero hw)
  rw [pow_succ]
  field_simp
  ring

/-- Exact three-term recurrence for `ĥ_ℓ^{(1)}(z)`:
`ĥ_{ℓ+2}^{(1)}(z) = ((2ℓ + 3)/z) ĥ_{ℓ+1}^{(1)}(z) - ĥ_ℓ^{(1)}(z)`. -/
theorem riccatiH1_recurrence (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiH1 (ℓ + 2) z = ((2 * (ℓ : ℂ) + 3) / z) * riccatiH1 (ℓ + 1) z - riccatiH1 ℓ z := by
  unfold riccatiH1
  have hw : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
  rw [besselTheta_recurrence ℓ hw]
  have hI2 : (-Complex.I) ^ (ℓ + 3) = (-Complex.I) ^ (ℓ + 1) * (-1) := by
    rw [show ℓ + 3 = (ℓ + 1) + 2 by omega, pow_add]
    simp [pow_two, Complex.I_sq]
  have hI1 : (-Complex.I) ^ (ℓ + 2) = (-Complex.I) ^ (ℓ + 1) * (-Complex.I) := by
    rw [show ℓ + 2 = (ℓ + 1) + 1 by omega, pow_succ]
  rw [hI2, hI1]
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring_nf
  simp [Complex.I_sq]

/-- Exact derivative of `ĥ_ℓ^{(1)}(z)` for `z ≠ 0`:
`HasDerivAt (riccatiH1 ℓ) (riccatiH1Deriv ℓ z) z`. -/
theorem hasDerivAt_riccatiH1 (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (riccatiH1 ℓ) (riccatiH1Deriv ℓ z) z := by
  have hw : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (Complex.I * t))
      (Complex.exp (Complex.I * z) * Complex.I) z := by
    have h1 : HasDerivAt (fun t : ℂ => Complex.I * t) Complex.I z := by
      simpa using (hasDerivAt_id z).const_mul Complex.I
    exact h1.cexp
  have hth : HasDerivAt (fun t : ℂ => besselTheta ℓ (-Complex.I * t))
      (((1 + ((ℓ : ℂ) + 1) / (-Complex.I * z)) * besselTheta ℓ (-Complex.I * z) -
        besselTheta (ℓ + 1) (-Complex.I * z)) * (-Complex.I)) z := by
    have h1 : HasDerivAt (fun t : ℂ => -Complex.I * t) (-Complex.I) z := by
      simpa using (hasDerivAt_id z).const_mul (-Complex.I)
    exact (hasDerivAt_besselTheta ℓ hw).comp z h1
  have hprod := (hexp.const_mul ((-Complex.I) ^ (ℓ + 1))).mul hth
  refine hprod.congr_deriv ?_
  unfold riccatiH1Deriv riccatiH1
  have hI1 : (-Complex.I) ^ (ℓ + 2) = (-Complex.I) ^ (ℓ + 1) * (-Complex.I) := by
    rw [show ℓ + 2 = (ℓ + 1) + 1 by omega, pow_succ]
  rw [hI1]
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring_nf

/-- Downward derivative identity for `ℓ ≥ 1`:
`ĥ_ℓ^{(1)'}(z) = ĥ_{ℓ-1}^{(1)}(z) - (ℓ / z) ĥ_ℓ^{(1)}(z)`. -/
theorem riccatiH1Deriv_succ (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiH1Deriv (ℓ + 1) z = riccatiH1 ℓ z - (((ℓ : ℂ) + 1) / z) * riccatiH1 (ℓ + 1) z := by
  unfold riccatiH1Deriv
  rw [riccatiH1_recurrence ℓ hz]
  push_cast
  field_simp
  ring

/-- **Exact spherical Riccati--Bessel ODE for `ĥ_ℓ^{(1)}(z)`** (`z ≠ 0`):
`ĥ_ℓ^{(1)''}(z) = (ℓ(ℓ+1)/z² - 1) ĥ_ℓ^{(1)}(z)`. -/
theorem hasDerivAt_riccatiH1Deriv (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (riccatiH1Deriv ℓ)
      ((((ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 2) - 1) * riccatiH1 ℓ z) z := by
  cases ℓ with
  | zero =>
    have h0 : ∀ t : ℂ, t ≠ 0 → riccatiH1Deriv 0 t = Complex.exp (Complex.I * t) := by
      intro t ht
      unfold riccatiH1Deriv riccatiH1 besselTheta
      simp only [Nat.cast_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
        besselPolyCoeff, Nat.zero_le, le_refl, ↓reduceIte,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.sub_self, Nat.sub_zero,
        pow_zero, pow_one, div_one, Nat.cast_one, Nat.cast_ofNat]
      have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp
      ring_nf
      simp [Complex.I_sq]
    have hev : riccatiH1Deriv 0 =ᶠ[𝓝 z] (fun t => Complex.exp (Complex.I * t)) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) h0
    have hd : HasDerivAt (fun t : ℂ => Complex.exp (Complex.I * t))
        (Complex.exp (Complex.I * z) * Complex.I) z := by
      simpa using ((hasDerivAt_id z).const_mul Complex.I).cexp
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    unfold riccatiH1 besselTheta
    simp [besselPolyCoeff]
    ring
  | succ m =>
    have hev : riccatiH1Deriv (m + 1) =ᶠ[𝓝 z]
        (fun t => riccatiH1 m t - (((m : ℂ) + 1) / t) * riccatiH1 (m + 1) t) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) (fun t ht => riccatiH1Deriv_succ m ht)
    have h1 := hasDerivAt_riccatiH1 m hz
    have hinv : HasDerivAt (fun t : ℂ => ((m : ℂ) + 1) / t) (-((m : ℂ) + 1) / z ^ 2) z := by
      have h0 := (hasDerivAt_inv hz).const_mul ((m : ℂ) + 1)
      have hfn : (fun t : ℂ => ((m : ℂ) + 1) * t⁻¹) = (fun t : ℂ => ((m : ℂ) + 1) / t) := by
        funext t; rw [div_eq_mul_inv]
      rw [hfn] at h0
      exact h0.congr_deriv (by ring)
    have h2 := hinv.mul (hasDerivAt_riccatiH1 (m + 1) hz)
    refine ((h1.sub h2).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [riccatiH1Deriv_succ m hz]
    unfold riccatiH1Deriv
    push_cast
    field_simp
    ring

/-! ### 3. Symmetry `ĥ_ℓ^{(2)}(z) = (-1)^{ℓ+1} ĥ_ℓ^{(1)}(-z)`, Real Conjugation, and Exact Wronskian -/

theorem riccatiH2_eq_neg_arg (ℓ : ℕ) (z : ℂ) :
    riccatiH2 ℓ z = (-1 : ℂ) ^ (ℓ + 1) * riccatiH1 ℓ (-z) := by
  unfold riccatiH2 riccatiH1
  have h1 : (-1 : ℂ) ^ (ℓ + 1) * (-Complex.I) ^ (ℓ + 1) = Complex.I ^ (ℓ + 1) := by
    rw [← mul_pow]; ring
  rw [show Complex.I * -z = -Complex.I * z by ring,
      show -Complex.I * -z = Complex.I * z by ring,
      ← mul_assoc, ← mul_assoc, h1]

theorem riccatiH2Deriv_eq_neg_arg (ℓ : ℕ) (z : ℂ) :
    riccatiH2Deriv ℓ z = -((-1 : ℂ) ^ (ℓ + 1) * riccatiH1Deriv ℓ (-z)) := by
  unfold riccatiH2Deriv riccatiH1Deriv
  rw [riccatiH2_eq_neg_arg ℓ z, riccatiH2_eq_neg_arg (ℓ + 1) z, pow_succ]
  simp only [div_neg]
  ring

theorem hasDerivAt_riccatiH2 (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (riccatiH2 ℓ) (riccatiH2Deriv ℓ z) z := by
  have h1 : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id z).neg
  have h2 := ((hasDerivAt_riccatiH1 ℓ (neg_ne_zero.mpr hz)).comp z h1).const_mul ((-1 : ℂ) ^ (ℓ + 1))
  have heq : riccatiH2 ℓ =ᶠ[𝓝 z] (fun t : ℂ => (-1 : ℂ) ^ (ℓ + 1) * (riccatiH1 ℓ ∘ Neg.neg) t) :=
    Filter.Eventually.of_forall fun t => riccatiH2_eq_neg_arg ℓ t
  refine (h2.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [riccatiH2Deriv_eq_neg_arg]; ring

theorem hasDerivAt_riccatiH2Deriv (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (riccatiH2Deriv ℓ)
      ((((ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 2) - 1) * riccatiH2 ℓ z) z := by
  have h1 : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id z).neg
  have h2 := (((hasDerivAt_riccatiH1Deriv ℓ (neg_ne_zero.mpr hz)).comp z h1).const_mul ((-1 : ℂ) ^ (ℓ + 1))).neg
  have heq : riccatiH2Deriv ℓ =ᶠ[𝓝 z]
      (-fun t : ℂ => (-1 : ℂ) ^ (ℓ + 1) * (riccatiH1Deriv ℓ ∘ Neg.neg) t) :=
    Filter.Eventually.of_forall fun t => riccatiH2Deriv_eq_neg_arg ℓ t
  refine (h2.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [riccatiH2_eq_neg_arg]; simp only [neg_sq]; ring

theorem riccatiH2_recurrence (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiH2 (ℓ + 2) z = ((2 * (ℓ : ℂ) + 3) / z) * riccatiH2 (ℓ + 1) z - riccatiH2 ℓ z := by
  rw [riccatiH2_eq_neg_arg, riccatiH2_eq_neg_arg, riccatiH2_eq_neg_arg,
      riccatiH1_recurrence ℓ (neg_ne_zero.mpr hz)]
  simp only [pow_succ, div_neg]
  ring

theorem riccatiH2Deriv_succ (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiH2Deriv (ℓ + 1) z = riccatiH2 ℓ z - (((ℓ : ℂ) + 1) / z) * riccatiH2 (ℓ + 1) z := by
  unfold riccatiH2Deriv
  rw [riccatiH2_recurrence ℓ hz]
  push_cast
  field_simp
  ring

/-- For real `x : ℝ`, `conj (ĥ_ℓ^{(1)}(x)) = ĥ_ℓ^{(2)}(x)`. -/
theorem star_riccatiH1_ofReal (ℓ : ℕ) (x : ℝ) :
    starRingEnd ℂ (riccatiH1 ℓ (x : ℂ)) = riccatiH2 ℓ (x : ℂ) := by
  unfold riccatiH1 riccatiH2 besselTheta
  rw [map_mul, map_mul, map_pow, map_neg, Complex.conj_I, neg_neg, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, map_sum]
  have hexp : Complex.exp (-Complex.I * (x : ℂ)) = Complex.exp (-Complex.I * (x : ℂ)) := rfl
  have hsum : ∑ k ∈ Finset.range (ℓ + 1),
      starRingEnd ℂ ((besselPolyCoeff ℓ k : ℂ) / (2 * (-Complex.I * (x : ℂ))) ^ k) =
      ∑ k ∈ Finset.range (ℓ + 1),
      (besselPolyCoeff ℓ k : ℂ) / (2 * (Complex.I * (x : ℂ))) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_div₀, Complex.conj_ofReal, map_pow, map_mul, map_ofNat, map_neg,
      Complex.conj_I, neg_neg]
  rw [hsum]

/-- For real `x : ℝ`, `conj (ĥ_ℓ^{(1)'}(x)) = ĥ_ℓ^{(2)'}(x)`. -/
theorem star_riccatiH1Deriv_ofReal (ℓ : ℕ) (x : ℝ) :
    starRingEnd ℂ (riccatiH1Deriv ℓ (x : ℂ)) = riccatiH2Deriv ℓ (x : ℂ) := by
  unfold riccatiH1Deriv riccatiH2Deriv
  rw [map_sub, map_mul, map_div₀, map_add, map_natCast, map_one, Complex.conj_ofReal,
      star_riccatiH1_ofReal, star_riccatiH1_ofReal]

theorem riccatiJ_ofReal (ℓ : ℕ) (x : ℝ) :
    riccatiJ ℓ (x : ℂ) = ((riccatiH1 ℓ (x : ℂ)).re : ℂ) := by
  unfold riccatiJ
  rw [← star_riccatiH1_ofReal, Complex.add_conj]
  push_cast; ring

theorem riccatiY_ofReal (ℓ : ℕ) (x : ℝ) :
    riccatiY ℓ (x : ℂ) = ((riccatiH1 ℓ (x : ℂ)).im : ℂ) := by
  unfold riccatiY
  rw [← star_riccatiH1_ofReal, Complex.sub_conj]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp
  push_cast; ring

/-- **Exact Riccati--Hankel Wronskian**:
`ĥ_ℓ^{(2)}(z) ĥ_ℓ^{(1)'}(z) - ĥ_ℓ^{(2)'}(z) ĥ_ℓ^{(1)}(z) = 2 i` for all `ℓ : ℕ` and `z ≠ 0`. -/
theorem riccatiH_wronskian (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiH2 ℓ z * riccatiH1Deriv ℓ z - riccatiH2Deriv ℓ z * riccatiH1 ℓ z = 2 * Complex.I := by
  induction ℓ with
  | zero =>
    have h10 : riccatiH1 0 z = -Complex.I * Complex.exp (Complex.I * z) := by
      unfold riccatiH1 besselTheta; simp [besselPolyCoeff_zero]
    have h20 : riccatiH2 0 z = Complex.I * Complex.exp (-Complex.I * z) := by
      unfold riccatiH2 besselTheta; simp [besselPolyCoeff_zero]
    have hd10 : riccatiH1Deriv 0 z = Complex.exp (Complex.I * z) := by
      unfold riccatiH1Deriv riccatiH1 besselTheta
      simp only [Nat.cast_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
        besselPolyCoeff, Nat.zero_le, le_refl, ↓reduceIte,
        Nat.factorial_zero, Nat.factorial_one, Nat.sub_self, Nat.sub_zero,
        pow_zero, pow_one, div_one, Nat.cast_one, Nat.cast_ofNat]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp; ring_nf; simp [Complex.I_sq]
    have hd20 : riccatiH2Deriv 0 z = Complex.exp (-Complex.I * z) := by
      rw [riccatiH2Deriv_eq_neg_arg]
      have hd_neg : riccatiH1Deriv 0 (-z) = Complex.exp (Complex.I * (-z)) := by
        unfold riccatiH1Deriv riccatiH1 besselTheta
        simp only [Nat.cast_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
          besselPolyCoeff, Nat.zero_le, le_refl, ↓reduceIte,
          Nat.factorial_zero, Nat.factorial_one, Nat.sub_self, Nat.sub_zero,
          pow_zero, pow_one, div_one, Nat.cast_one, Nat.cast_ofNat]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
        field_simp; ring_nf; simp [Complex.I_sq]
      rw [hd_neg]; simp [mul_neg]
    rw [h10, h20, hd10, hd20]
    have hmul : Complex.exp (-Complex.I * z) * Complex.exp (Complex.I * z) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (2 * Complex.I) * hmul
  | succ m ih =>
    rw [riccatiH1Deriv_succ m hz, riccatiH2Deriv_succ m hz]
    have hstep :
        riccatiH2 (m + 1) z * (riccatiH1 m z - (((m : ℂ) + 1) / z) * riccatiH1 (m + 1) z) -
        (riccatiH2 m z - (((m : ℂ) + 1) / z) * riccatiH2 (m + 1) z) * riccatiH1 (m + 1) z =
        riccatiH2 m z * ((((m : ℂ) + 1) / z) * riccatiH1 m z - riccatiH1 (m + 1) z) -
        ((((m : ℂ) + 1) / z) * riccatiH2 m z - riccatiH2 (m + 1) z) * riccatiH1 m z := by ring
    rw [hstep]
    exact ih

/-- **Exact Riccati--Bessel Wronskian**: `ĵ_ℓ(z) ŷ_ℓ'(z) - ĵ_ℓ'(z) ŷ_ℓ(z) = 1` for all `ℓ : ℕ`, `z ≠ 0`. -/
theorem riccatiJY_wronskian (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiJ ℓ z * riccatiYDeriv ℓ z - riccatiJDeriv ℓ z * riccatiY ℓ z = 1 := by
  unfold riccatiJ riccatiY riccatiJDeriv riccatiYDeriv
  have hw := riccatiH_wronskian ℓ hz
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  linear_combination 2 * hw

/-! ### 4. Proof of Nicholson's Identity `ĵ_ℓ(x)² + ŷ_ℓ(x)² = nicholsonPoly ℓ x` (Appell ODE) -/

lemma riccatiH1_mul_riccatiH2 (ℓ : ℕ) (z : ℂ) :
    riccatiH1 ℓ z * riccatiH2 ℓ z = besselTheta ℓ (-Complex.I * z) * besselTheta ℓ (Complex.I * z) := by
  unfold riccatiH1 riccatiH2
  have hI : (-Complex.I) ^ (ℓ + 1) * Complex.I ^ (ℓ + 1) = 1 := by
    rw [← mul_pow]; simp
  have hexp : Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * z) = 1 := by
    rw [← Complex.exp_add]; simp
  calc (-Complex.I) ^ (ℓ + 1) * Complex.exp (Complex.I * z) * besselTheta ℓ (-Complex.I * z) *
        (Complex.I ^ (ℓ + 1) * Complex.exp (-Complex.I * z) * besselTheta ℓ (Complex.I * z))
      = ((-Complex.I) ^ (ℓ + 1) * Complex.I ^ (ℓ + 1)) *
        (Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * z)) *
        (besselTheta ℓ (-Complex.I * z) * besselTheta ℓ (Complex.I * z)) := by ring
    _ = besselTheta ℓ (-Complex.I * z) * besselTheta ℓ (Complex.I * z) := by
        rw [hI, hexp, one_mul, one_mul]

/-- The Appell 3rd-order ODE for `P(z) = ĥ_ℓ^{(1)}(z) ĥ_ℓ^{(2)}(z)`:
`P'''(z) + 4 (1 - ℓ(ℓ+1)/z²) P'(z) + (4 ℓ(ℓ+1)/z³) P(z) = 0`. -/
lemma appell_ode_riccati_product (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    let P : ℂ → ℂ := fun t => riccatiH1 ℓ t * riccatiH2 ℓ t
    let P1 : ℂ → ℂ := fun t => riccatiH1Deriv ℓ t * riccatiH2 ℓ t + riccatiH1 ℓ t * riccatiH2Deriv ℓ t
    let P2 : ℂ → ℂ := fun t => 2 * ((((ℓ : ℂ) * ((ℓ : ℂ) + 1) / t ^ 2) - 1) * P t +
      riccatiH1Deriv ℓ t * riccatiH2Deriv ℓ t)
    HasDerivAt P (P1 z) z ∧ HasDerivAt P1 (P2 z) z ∧
    HasDerivAt P2 (-4 * (1 - (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 2) * P1 z -
      (4 * (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 3) * P z) z := by
  intro P P1 P2
  have h1 := hasDerivAt_riccatiH1 ℓ hz
  have h2 := hasDerivAt_riccatiH2 ℓ hz
  have hd1 := hasDerivAt_riccatiH1Deriv ℓ hz
  have hd2 := hasDerivAt_riccatiH2Deriv ℓ hz
  have hP : HasDerivAt P (P1 z) z := h1.mul h2
  have hP1 : HasDerivAt P1 (P2 z) z := by
    have ha := (hd1.mul h2).add (h1.mul hd2)
    refine ha.congr_deriv ?_
    simp only [P2, P]; ring
  have hP2 : HasDerivAt P2 (-4 * (1 - (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 2) * P1 z -
      (4 * (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 3) * P z) z := by
    have hcoeff : HasDerivAt (fun t : ℂ => ((ℓ : ℂ) * ((ℓ : ℂ) + 1) / t ^ 2) - 1)
        (-2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 3) z := by
      have hp : HasDerivAt (fun t : ℂ => t ^ 2) (2 * z) z := by
        simpa using (hasDerivAt_pow 2 z)
      have hdiv := ((hasDerivAt_const z ((ℓ : ℂ) * ((ℓ : ℂ) + 1))).div hp (pow_ne_zero 2 hz)).sub_const 1
      refine hdiv.congr_deriv ?_
      field_simp; ring
    have ha := ((hcoeff.mul hP).add (hd1.mul hd2)).const_mul 2
    refine ha.congr_deriv ?_
    simp only [P1, P]; field_simp; ring
  exact ⟨hP, hP1, hP2⟩

/-- Exact complex coefficients of `ĥ_ℓ^{(1)}(z) ĥ_ℓ^{(2)}(z) = ∑_{j=0}^{2ℓ} a_j z^{-j}`. -/
def hankelSqCoeff (ℓ j : ℕ) : ℂ :=
  ∑ p ∈ Finset.range (j + 1),
    ((besselPolyCoeff ℓ p : ℂ) / (-2 * Complex.I) ^ p) *
    ((besselPolyCoeff ℓ (j - p) : ℂ) / (2 * Complex.I) ^ (j - p))

/-- Exact coefficients of `nicholsonPoly ℓ z` indexed by all `j : ℕ` (nonzero only at even `j = 2m ≤ 2ℓ`). -/
def nicholsonCoeff (ℓ j : ℕ) : ℂ :=
  if j % 2 = 0 ∧ j / 2 ≤ ℓ then
    let m := j / 2
    (((Nat.factorial (ℓ + m) : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (ℓ - m) : ℝ))) *
     ((Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) * (2 : ℝ) ^ (2 * m))) : ℂ)
  else 0

lemma hankelSqCoeff_zero (ℓ : ℕ) : hankelSqCoeff ℓ 0 = 1 := by
  simp [hankelSqCoeff, besselPolyCoeff_zero]

lemma nicholsonCoeff_zero (ℓ : ℕ) : nicholsonCoeff ℓ 0 = 1 := by
  simp only [nicholsonCoeff, Nat.zero_mod, Nat.zero_div, Nat.zero_le, and_self, ↓reduceIte,
    add_zero, Nat.sub_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, div_one]
  have hfac : (Nat.factorial ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  simp [hfac]

lemma nicholsonCoeff_odd (ℓ m : ℕ) : nicholsonCoeff ℓ (2 * m + 1) = 0 := by
  unfold nicholsonCoeff
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  simp [hmod]

/-- Expansion of `ĥ_ℓ^{(1)}(z) ĥ_ℓ^{(2)}(z)` in inverse powers `z^{-j}`. -/
lemma riccatiH1_mul_riccatiH2_eq_sum (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiH1 ℓ z * riccatiH2 ℓ z =
      ∑ j ∈ Finset.range (2 * ℓ + 1), hankelSqCoeff ℓ j / z ^ j := by
  rw [riccatiH1_mul_riccatiH2]
  unfold besselTheta hankelSqCoeff
  set f : ℕ → ℂ := fun p => (besselPolyCoeff ℓ p : ℂ) / (-2 * Complex.I) ^ p
  set g : ℕ → ℂ := fun q => (besselPolyCoeff ℓ q : ℂ) / (2 * Complex.I) ^ q
  have hL : ∑ k ∈ Finset.range (ℓ + 1), (besselPolyCoeff ℓ k : ℂ) / (2 * (-Complex.I * z)) ^ k =
      ∑ k ∈ Finset.range (ℓ + 1), f k / z ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f]
    rw [show 2 * (-Complex.I * z) = (-2 * Complex.I) * z by ring, mul_pow, div_div]
  have hR : ∑ k ∈ Finset.range (ℓ + 1), (besselPolyCoeff ℓ k : ℂ) / (2 * (Complex.I * z)) ^ k =
      ∑ k ∈ Finset.range (ℓ + 1), g k / z ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g]
    rw [show 2 * (Complex.I * z) = (2 * Complex.I) * z by ring, mul_pow, div_div]
  rw [hL, hR]
  have hprod : (∑ p ∈ Finset.range (ℓ + 1), f p / z ^ p) *
      (∑ q ∈ Finset.range (ℓ + 1), g q / z ^ q) =
      ∑ pq ∈ Finset.range (ℓ + 1) ×ˢ Finset.range (ℓ + 1), (f pq.1 * g pq.2) / z ^ (pq.1 + pq.2) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun pq _ => ?_
    rw [pow_add]; ring
  rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * ℓ + 1))
      (g := fun pq : ℕ × ℕ => pq.1 + pq.2)
      (by intro pq hpq; simp only [Finset.mem_product, Finset.mem_range] at hpq ⊢; omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  rw [Finset.sum_div]
  have hsub : (Finset.filter (fun x : ℕ × ℕ => x.1 + x.2 = j)
      (Finset.range (ℓ + 1) ×ˢ Finset.range (ℓ + 1))).sum (fun pq => (f pq.1 * g pq.2) / z ^ (pq.1 + pq.2)) =
      ∑ p ∈ Finset.range (j + 1), if p ≤ ℓ ∧ j - p ≤ ℓ then (f p * g (j - p)) / z ^ j else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun pq => pq.1) (fun p => (p, j - p)) ?_ ?_ ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq
      ext <;> dsimp <;> omega
    · intro p _
      rfl
    · intro pq hpq
      simp only [Finset.mem_filter] at hpq
      have hsub2 : j - pq.1 = pq.2 := by omega
      rw [hpq.2, hsub2]
  rw [hsub]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_range] at hp
  by_cases hcond : p ≤ ℓ ∧ j - p ≤ ℓ
  · simp [hcond, f, g]
  · simp only [hcond, ↓reduceIte]
    by_cases hpℓ : ℓ < p
    · simp [f, besselPolyCoeff_of_gt hpℓ]
    · have hqℓ : ℓ < j - p := by omega
      simp [g, besselPolyCoeff_of_gt hqℓ]

/-- Derivatives of a Laurent sum `S(z) = ∑_{j=0}^N c_j / z^j` up to order 3. -/
lemma laurent_sum_appell_eval (ℓ : ℕ) (c : ℕ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    let S : ℂ → ℂ := fun t => ∑ j ∈ Finset.range (2 * ℓ + 1), c j / t ^ j
    let S1 : ℂ → ℂ := fun t => ∑ j ∈ Finset.range (2 * ℓ + 1), -(j : ℂ) * c j / t ^ (j + 1)
    let S2 : ℂ → ℂ := fun t => ∑ j ∈ Finset.range (2 * ℓ + 1), (j : ℂ) * ((j : ℂ) + 1) * c j / t ^ (j + 2)
    let S3 : ℂ → ℂ := fun t => ∑ j ∈ Finset.range (2 * ℓ + 1),
      -(j : ℂ) * ((j : ℂ) + 1) * ((j : ℂ) + 2) * c j / t ^ (j + 3)
    HasDerivAt S (S1 z) z ∧ HasDerivAt S1 (S2 z) z ∧ HasDerivAt S2 (S3 z) z := by
  intro S S1 S2 S3
  have hpow_div : ∀ (a : ℂ) (k : ℕ), HasDerivAt (fun t : ℂ => a / t ^ k) (-(k : ℂ) * a / z ^ (k + 1)) z := by
    intro a k
    have hp : HasDerivAt (fun t : ℂ => t ^ k) ((k : ℂ) * z ^ (k - 1)) z := hasDerivAt_pow k z
    have hd := (hasDerivAt_const z a).div hp (pow_ne_zero k hz)
    refine hd.congr_deriv ?_
    cases k with
    | zero => simp
    | succ m =>
      have hzm : z ^ m ≠ 0 := pow_ne_zero m hz
      simp only [Nat.add_sub_cancel, zero_mul, zero_sub, pow_succ]
      push_cast; field_simp
  refine ⟨?_, ?_, ?_⟩
  · exact HasDerivAt.fun_sum fun (j : ℕ) _ => hpow_div (c j) j
  · refine (HasDerivAt.fun_sum fun (j : ℕ) _ => hpow_div (-(j : ℂ) * c j) (j + 1)).congr_deriv ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  · refine (HasDerivAt.fun_sum fun (j : ℕ) _ => hpow_div ((j : ℂ) * ((j : ℂ) + 1) * c j) (j + 2)).congr_deriv ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring

/-- The Appell ODE forces `hankelSqCoeff ℓ 1 = 0` and the exact 2-step recurrence
`4 (j + 2) * a_{j+2} = (j + 1) (2ℓ - j) (2ℓ + 2 + j) * a_j` for all `j + 2 ≤ 2ℓ`. -/
lemma hankelSqCoeff_appell_recurrence (ℓ : ℕ) :
    (1 ≤ 2 * ℓ → hankelSqCoeff ℓ 1 = 0) ∧
    (∀ j : ℕ, j + 2 ≤ 2 * ℓ →
      4 * ((j : ℂ) + 2) * hankelSqCoeff ℓ (j + 2) =
        ((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) * (2 * (ℓ : ℂ) + 2 + (j : ℂ)) * hankelSqCoeff ℓ j) := by
  -- Define the polynomial Q(X) = z^{2ℓ+3} * [S'''(z) + 4(1 - ℓ(ℓ+1)/z²) S'(z) + (4ℓ(ℓ+1)/z³) S(z)]
  let c := hankelSqCoeff ℓ
  let Q : Polynomial ℂ :=
    ∑ j ∈ Finset.range (2 * ℓ + 1),
      (Polynomial.C (-4 * (j : ℂ) * c j) * Polynomial.X ^ (2 * ℓ + 2 - j) +
       Polynomial.C (((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) * (2 * (ℓ : ℂ) + 2 + (j : ℂ)) * c j) *
         Polynomial.X ^ (2 * ℓ - j))
  have hQ_zero_on : ∀ z : ℂ, z ≠ 0 → Q.eval z = 0 := by
    intro z hz
    have hP := appell_ode_riccati_product ℓ hz
    have hS := laurent_sum_appell_eval ℓ c hz
    have heq_fn : (fun t : ℂ => riccatiH1 ℓ t * riccatiH2 ℓ t) =ᶠ[𝓝 z]
        (fun t : ℂ => ∑ j ∈ Finset.range (2 * ℓ + 1), c j / t ^ j) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) (fun t ht => riccatiH1_mul_riccatiH2_eq_sum ℓ ht)
    -- Match 1st, 2nd, 3rd derivatives on the open set `{t | t ≠ 0}`
    have hP1_eq : ∀ t : ℂ, t ≠ 0 →
        riccatiH1Deriv ℓ t * riccatiH2 ℓ t + riccatiH1 ℓ t * riccatiH2Deriv ℓ t =
        ∑ j ∈ Finset.range (2 * ℓ + 1), -(j : ℂ) * c j / t ^ (j + 1) := by
      intro t ht
      have hPt := appell_ode_riccati_product ℓ ht
      have hSt := laurent_sum_appell_eval ℓ c ht
      have hev : (fun u : ℂ => riccatiH1 ℓ u * riccatiH2 ℓ u) =ᶠ[𝓝 t]
          (fun u : ℂ => ∑ j ∈ Finset.range (2 * ℓ + 1), c j / u ^ j) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds ht)
          (fun u hu => riccatiH1_mul_riccatiH2_eq_sum ℓ hu)
      exact hPt.1.unique (hSt.1.congr_of_eventuallyEq hev)
    have hP2_eq : ∀ t : ℂ, t ≠ 0 →
        2 * ((((ℓ : ℂ) * ((ℓ : ℂ) + 1) / t ^ 2) - 1) * (riccatiH1 ℓ t * riccatiH2 ℓ t) +
          riccatiH1Deriv ℓ t * riccatiH2Deriv ℓ t) =
        ∑ j ∈ Finset.range (2 * ℓ + 1), (j : ℂ) * ((j : ℂ) + 1) * c j / t ^ (j + 2) := by
      intro t ht
      have hPt := appell_ode_riccati_product ℓ ht
      have hSt := laurent_sum_appell_eval ℓ c ht
      have hev : (fun u : ℂ => riccatiH1Deriv ℓ u * riccatiH2 ℓ u + riccatiH1 ℓ u * riccatiH2Deriv ℓ u) =ᶠ[𝓝 t]
          (fun u : ℂ => ∑ j ∈ Finset.range (2 * ℓ + 1), -(j : ℂ) * c j / u ^ (j + 1)) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) (fun u hu => hP1_eq u hu)
      exact hPt.2.1.unique (hSt.2.1.congr_of_eventuallyEq hev)
    have hP3_eq :
        -4 * (1 - (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 2) *
          (∑ j ∈ Finset.range (2 * ℓ + 1), -(j : ℂ) * c j / z ^ (j + 1)) -
        (4 * (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 3) *
          (∑ j ∈ Finset.range (2 * ℓ + 1), c j / z ^ j) =
        ∑ j ∈ Finset.range (2 * ℓ + 1),
          -(j : ℂ) * ((j : ℂ) + 1) * ((j : ℂ) + 2) * c j / z ^ (j + 3) := by
      have hev : (fun u : ℂ => 2 * ((((ℓ : ℂ) * ((ℓ : ℂ) + 1) / u ^ 2) - 1) * (riccatiH1 ℓ u * riccatiH2 ℓ u) +
          riccatiH1Deriv ℓ u * riccatiH2Deriv ℓ u)) =ᶠ[𝓝 z]
          (fun u : ℂ => ∑ j ∈ Finset.range (2 * ℓ + 1), (j : ℂ) * ((j : ℂ) + 1) * c j / u ^ (j + 2)) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) (fun u hu => hP2_eq u hu)
      have hu := hP.2.2.unique (hS.2.2.congr_of_eventuallyEq hev)
      dsimp only at hu
      rw [hP1_eq z hz, riccatiH1_mul_riccatiH2_eq_sum ℓ hz] at hu
      exact hu
    -- Multiply the Appell identity by z^{2ℓ+3} to get Q.eval z = 0
    have hsum_zero :
        ∑ j ∈ Finset.range (2 * ℓ + 1),
          (-(j : ℂ) * ((j : ℂ) + 1) * ((j : ℂ) + 2) * c j / z ^ (j + 3) +
           4 * (1 - (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 2) * (-(j : ℂ) * c j / z ^ (j + 1)) +
           (4 * (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 3) * (c j / z ^ j)) = 0 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination -hP3_eq
    have hmul := congrArg (fun w => z ^ (2 * ℓ + 3) * w) hsum_zero
    simp only [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    change (Polynomial.evalRingHom z) Q = _
    simp only [Q, map_sum, map_add, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hpow1 : z ^ (2 * ℓ + 3) / z ^ (j + 3) = z ^ (2 * ℓ - j) := by
      rw [div_eq_iff (pow_ne_zero _ hz), ← pow_add, show (2 * ℓ - j) + (j + 3) = 2 * ℓ + 3 by omega]
    have hpow2 : z ^ (2 * ℓ + 3) / z ^ (j + 1) = z ^ (2 * ℓ + 2 - j) := by
      rw [div_eq_iff (pow_ne_zero _ hz), ← pow_add, show (2 * ℓ + 2 - j) + (j + 1) = 2 * ℓ + 3 by omega]
    have hpow3 : z ^ (2 * ℓ + 3) / (z ^ 2 * z ^ (j + 1)) = z ^ (2 * ℓ - j) := by
      rw [← pow_add, show 2 + (j + 1) = j + 3 by omega]; exact hpow1
    have hpow4 : z ^ (2 * ℓ + 3) / (z ^ 3 * z ^ j) = z ^ (2 * ℓ - j) := by
      rw [← pow_add, show 3 + j = j + 3 by omega]; exact hpow1
    have hne_z2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have hne_z3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
    have hne_zj : z ^ j ≠ 0 := pow_ne_zero j hz
    have hne_zj1 : z ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hz
    have hne_zj3 : z ^ (j + 3) ≠ 0 := pow_ne_zero (j + 3) hz
    have hstep1 : z ^ (2 * ℓ + 3) * (-(j : ℂ) * ((j : ℂ) + 1) * ((j : ℂ) + 2) * c j / z ^ (j + 3) +
        4 * (1 - (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 2) * (-(j : ℂ) * c j / z ^ (j + 1)) +
        4 * (ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 3 * (c j / z ^ j)) =
        (-(j : ℂ) * ((j : ℂ) + 1) * ((j : ℂ) + 2) * c j) * (z ^ (2 * ℓ + 3) / z ^ (j + 3)) +
        (-4 * (j : ℂ) * c j) * (z ^ (2 * ℓ + 3) / z ^ (j + 1)) +
        (4 * (ℓ : ℂ) * ((ℓ : ℂ) + 1) * (j : ℂ) * c j) * (z ^ (2 * ℓ + 3) / (z ^ 2 * z ^ (j + 1))) +
        (4 * (ℓ : ℂ) * ((ℓ : ℂ) + 1) * c j) * (z ^ (2 * ℓ + 3) / (z ^ 3 * z ^ j)) := by
      field_simp; ring
    rw [hstep1, hpow1, hpow2, hpow3, hpow4]
    ring
  -- Since Q vanishes on all nonzero z ∈ ℂ (infinite set), Q = 0
  have hQ_eq_zero : Q = 0 := by
    by_contra hne
    have hfin : (Set.range (fun n : ℕ => ((n : ℂ) + 1))).Finite := by
      refine (Q.roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨n, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hQ_zero_on ((n : ℂ) + 1) (Nat.cast_add_one_ne_zero n)
    have hinf : (Set.range (fun n : ℕ => ((n : ℂ) + 1))).Infinite :=
      Set.infinite_range_of_injective (fun a b hab => by
        have : (a : ℂ) = (b : ℂ) := add_right_cancel hab
        exact Nat.cast_injective this)
    exact hinf hfin
  -- Helper: read off Q.coeff d = 0
  have hcoeff : ∀ d : ℕ,
      ∑ j ∈ Finset.range (2 * ℓ + 1),
        ((if 2 * ℓ + 2 - j = d then -4 * (j : ℂ) * c j else 0) +
         (if 2 * ℓ - j = d then ((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) * (2 * (ℓ : ℂ) + 2 + (j : ℂ)) * c j else 0)) = 0 := by
    intro d
    have h0 : Q.coeff d = 0 := by rw [hQ_eq_zero, Polynomial.coeff_zero]
    have hq : Q.coeff d = ∑ j ∈ Finset.range (2 * ℓ + 1),
        ((if 2 * ℓ + 2 - j = d then -4 * (j : ℂ) * c j else 0) +
         (if 2 * ℓ - j = d then ((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) * (2 * (ℓ : ℂ) + 2 + (j : ℂ)) * c j else 0)) := by
      change (Polynomial.lcoeff ℂ d) Q = _
      simp only [Q, map_sum, map_add, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1_iff : (d = 2 * ℓ + 2 - j) ↔ (2 * ℓ + 2 - j = d) := eq_comm
      have h2_iff : (d = 2 * ℓ - j) ↔ (2 * ℓ - j = d) := eq_comm
      simp only [h1_iff, h2_iff]
    rw [← hq, h0]
  refine ⟨?_, ?_⟩
  · intro hℓ1
    have h1 := hcoeff (2 * ℓ + 1)
    have hsum1 : ∑ j ∈ Finset.range (2 * ℓ + 1),
        ((if 2 * ℓ + 2 - j = 2 * ℓ + 1 then -4 * (j : ℂ) * c j else 0) +
         (if 2 * ℓ - j = 2 * ℓ + 1 then ((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) * (2 * (ℓ : ℂ) + 2 + (j : ℂ)) * c j else 0)) =
        -4 * (1 : ℂ) * c 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [show 2 * ℓ + 2 - 1 = 2 * ℓ + 1 by omega, show 2 * ℓ - 1 ≠ 2 * ℓ + 1 by omega]
      · intro j hj hne1
        simp only [Finset.mem_range] at hj
        simp [show 2 * ℓ + 2 - j ≠ 2 * ℓ + 1 by omega, show 2 * ℓ - j ≠ 2 * ℓ + 1 by omega]
      · intro hnot; simp only [Finset.mem_range] at hnot; omega
    rw [hsum1] at h1
    have h4 : (-4 * (1 : ℂ)) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h1).resolve_left h4
  · intro j hj
    have hd := hcoeff (2 * ℓ - j)
    rw [Finset.sum_add_distrib] at hd
    have hA : ∑ k ∈ Finset.range (2 * ℓ + 1),
        (if 2 * ℓ + 2 - k = 2 * ℓ - j then -4 * (k : ℂ) * c k else 0) =
        -4 * ((j : ℂ) + 2) * c (j + 2) := by
      rw [Finset.sum_eq_single (j + 2)]
      · simp [show 2 * ℓ + 2 - (j + 2) = 2 * ℓ - j by omega]
      · intro k hk hne
        simp only [Finset.mem_range] at hk
        simp [show 2 * ℓ + 2 - k ≠ 2 * ℓ - j by omega]
      · intro hnot; simp only [Finset.mem_range] at hnot; omega
    have hB : ∑ k ∈ Finset.range (2 * ℓ + 1),
        (if 2 * ℓ - k = 2 * ℓ - j then ((k : ℂ) + 1) * (2 * (ℓ : ℂ) - (k : ℂ)) * (2 * (ℓ : ℂ) + 2 + (k : ℂ)) * c k else 0) =
        ((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) * (2 * (ℓ : ℂ) + 2 + (j : ℂ)) * c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k hk hne
        simp only [Finset.mem_range] at hk
        simp [show 2 * ℓ - k ≠ 2 * ℓ - j by omega]
      · intro hnot; simp only [Finset.mem_range] at hnot; omega
    rw [hA, hB] at hd
    linear_combination -hd

/-- `nicholsonCoeff` satisfies the exact same 2-step recurrence as `hankelSqCoeff`. -/
lemma nicholsonCoeff_appell_recurrence (ℓ j : ℕ) (hj : j + 2 ≤ 2 * ℓ) :
    4 * ((j : ℂ) + 2) * nicholsonCoeff ℓ (j + 2) =
      ((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) * (2 * (ℓ : ℂ) + 2 + (j : ℂ)) * nicholsonCoeff ℓ j := by
  by_cases heven : j % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    have hm1 : m + 1 ≤ ℓ := by omega
    have hm0 : m ≤ ℓ := by omega
    have hmod1 : (2 * m + 2) % 2 = 0 := by omega
    have hdiv1 : (2 * m + 2) / 2 = m + 1 := by omega
    have hmod0 : (2 * m) % 2 = 0 := by omega
    have hdiv0 : (2 * m) / 2 = m := by omega
    unfold nicholsonCoeff
    simp only [hmod1, hdiv1, hm1, hmod0, hdiv0, hm0, and_self, ↓reduceIte]
    -- Pure real factorial identity lifted to ℂ
    suffices hR :
        4 * (2 * (m : ℝ) + 2) *
          (((Nat.factorial (ℓ + (m + 1)) : ℝ) / ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (ℓ - (m + 1)) : ℝ))) *
           ((Nat.factorial (2 * (m + 1)) : ℝ) / ((Nat.factorial (m + 1) : ℝ) * (2 : ℝ) ^ (2 * (m + 1))))) =
        (2 * (m : ℝ) + 1) * (2 * (ℓ : ℝ) - 2 * (m : ℝ)) * (2 * (ℓ : ℝ) + 2 + 2 * (m : ℝ)) *
          (((Nat.factorial (ℓ + m) : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (ℓ - m) : ℝ))) *
           ((Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) * (2 : ℝ) ^ (2 * m)))) by
      have := congrArg (fun r : ℝ => (r : ℂ)) hR
      push_cast at this ⊢
      exact this
    have h1 : ℓ + (m + 1) = (ℓ + m) + 1 := by omega
    have h2 : ℓ - m = (ℓ - (m + 1)) + 1 := by omega
    have h3 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, h3, Nat.factorial_succ (ℓ + m), Nat.factorial_succ (2 * m + 1),
        Nat.factorial_succ (2 * m), Nat.factorial_succ m, h2, Nat.factorial_succ (ℓ - (m + 1)), ← h2]
    have hcast : ((ℓ - m : ℕ) : ℝ) = (ℓ : ℝ) - (m : ℝ) := Nat.cast_sub hm0
    have hf1 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hf2 : (Nat.factorial (ℓ - (m + 1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hlm_ne : ((ℓ - (m + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hlm_pos : ((ℓ - m : ℕ) : ℝ) ≠ 0 := by rw [hcast]; linarith [show (m : ℝ) + 1 ≤ (ℓ : ℝ) by exact_mod_cast hm1]
    have hpow : (2 : ℝ) ^ ((2 * m + 1) + 1) = (2 : ℝ) ^ (2 * m) * 4 := by
      rw [show (2 * m + 1) + 1 = 2 * m + 2 by omega, pow_add]; norm_num
    rw [hpow]
    have hpow_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    push_cast
    field_simp
    rw [hcast]; field_simp; ring
  · have hmod2 : (j + 2) % 2 ≠ 0 := by omega
    simp [nicholsonCoeff, heven, hmod2]

/-- Exact equality `hankelSqCoeff ℓ j = nicholsonCoeff ℓ j` for all `j ≤ 2 ℓ`. -/
theorem hankelSqCoeff_eq_nicholsonCoeff (ℓ : ℕ) :
    ∀ j ≤ 2 * ℓ, hankelSqCoeff ℓ j = nicholsonCoeff ℓ j := by
  have ⟨h1, hrec⟩ := hankelSqCoeff_appell_recurrence ℓ
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    match j with
    | 0 => rw [hankelSqCoeff_zero, nicholsonCoeff_zero]
    | 1 =>
      rw [h1 (by omega), show (1 : ℕ) = 2 * 0 + 1 by rfl, nicholsonCoeff_odd]
    | k + 2 =>
      have hk_eq := ih k (by omega) (by omega)
      have hA := hrec k hj
      have hB := nicholsonCoeff_appell_recurrence ℓ k hj
      rw [hk_eq] at hA
      have h4 : (4 * ((k : ℂ) + 2)) ≠ 0 := by
        have : (4 * ((k : ℝ) + 2)) ≠ 0 := by positivity
        exact_mod_cast this
      exact mul_left_cancel₀ h4 (hA.trans hB.symm)

/-- **NICHOLSON'S IDENTITY (Theorem 2.2 Step 2, Eq. (17) / Watson 1944):**
For every angular momentum `ℓ : ℕ` and every nonzero real `x : ℝ`:
`‖ĥ_ℓ^{(1)}(x)‖² = ĵ_ℓ(x)² + ŷ_ℓ(x)² = nicholsonPoly ℓ x`. -/
theorem riccati_nicholson_identity (ℓ : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ‖riccatiH1 ℓ (x : ℂ)‖ ^ 2 = nicholsonPoly ℓ x ∧
    (riccatiJ ℓ (x : ℂ)).re ^ 2 + (riccatiY ℓ (x : ℂ)).re ^ 2 = nicholsonPoly ℓ x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hmul : riccatiH1 ℓ (x : ℂ) * riccatiH2 ℓ (x : ℂ) = ((‖riccatiH1 ℓ (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← star_riccatiH1_ofReal, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsum : riccatiH1 ℓ (x : ℂ) * riccatiH2 ℓ (x : ℂ) =
      ((nicholsonPoly ℓ x : ℝ) : ℂ) := by
    rw [riccatiH1_mul_riccatiH2_eq_sum ℓ hxC]
    have hcongr : ∑ j ∈ Finset.range (2 * ℓ + 1), hankelSqCoeff ℓ j / (x : ℂ) ^ j =
        ∑ j ∈ Finset.range (2 * ℓ + 1), nicholsonCoeff ℓ j / (x : ℂ) ^ j :=
      Finset.sum_congr rfl fun j hj => by
        rw [hankelSqCoeff_eq_nicholsonCoeff ℓ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [hcongr]
    -- Collapse the sum over j ∈ [0, 2ℓ] to even indices j = 2m, m ∈ [0, ℓ]
    have hfilt : ∑ j ∈ Finset.range (2 * ℓ + 1), nicholsonCoeff ℓ j / (x : ℂ) ^ j =
        ∑ j ∈ (Finset.range (2 * ℓ + 1)).filter (fun j => j % 2 = 0),
          nicholsonCoeff ℓ j / (x : ℂ) ^ j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hnot
      simp only [Finset.mem_filter, not_and] at hnot
      have hodd : j % 2 ≠ 0 := hnot hj
      simp [nicholsonCoeff, hodd]
    rw [hfilt]
    unfold nicholsonPoly
    rw [Complex.ofReal_sum]
    symm
    refine Finset.sum_nbij' (fun m => 2 * m) (fun j => j / 2) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro m _; omega
    · intro j hj
      simp only [Finset.mem_filter] at hj
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      have hmle : m ≤ ℓ := by omega
      have hmod : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      unfold nicholsonCoeff
      simp only [hmod, hdiv, hmle, and_self, ↓reduceIte]
      push_cast
      rw [mul_pow]
      ring
  have hnorm : ‖riccatiH1 ℓ (x : ℂ)‖ ^ 2 = nicholsonPoly ℓ x :=
    Complex.ofReal_injective (hmul.symm.trans hsum)
  refine ⟨hnorm, ?_⟩
  rw [riccatiJ_ofReal, riccatiY_ofReal, Complex.ofReal_re, Complex.ofReal_re]
  have hsq := Complex.normSq_apply (riccatiH1 ℓ (x : ℂ))
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [hnorm, hsq]

/-! ### 5. Real-Axis Penetrability `Im L_ℓ(kR) = P_ℓ(kR)`, Upper-Half-Plane `Im L_ℓ(E) > 0` (Eq. 11), and Exact `k₀R = 1/2` Huygens Values -/

/-- For every `ℓ : ℕ` and nonzero real `x : ℝ`, `ĥ_ℓ^{(1)}(x) ≠ 0` (since `‖ĥ_ℓ^{(1)}(x)‖² = nicholsonPoly ℓ x ≥ 1`). -/
theorem riccatiH1_ofReal_ne_zero (ℓ : ℕ) {x : ℝ} (hx : x ≠ 0) :
    riccatiH1 ℓ (x : ℂ) ≠ 0 := by
  have hnorm := (riccati_nicholson_identity ℓ hx).1
  have hge : (1 : ℝ) ≤ nicholsonPoly ℓ x := by
    unfold nicholsonPoly
    rw [Finset.sum_range_succ']
    have hnn : 0 ≤ ∑ k ∈ Finset.range ℓ,
        ((Nat.factorial (ℓ + (k + 1)) : ℝ) / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (ℓ - (k + 1)) : ℝ))) *
        ((Nat.factorial (2 * (k + 1)) : ℝ) / ((Nat.factorial (k + 1) : ℝ) * (2 * x) ^ (2 * (k + 1)))) :=
      Finset.sum_nonneg fun k _ => by
        have hx2 : 0 ≤ (2 * x) ^ (2 * (k + 1)) := by
          rw [pow_mul]; positivity
        positivity
    simp only [add_zero, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero,
      pow_zero, div_one]
    have hfac : (Nat.factorial ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
    rw [div_self hfac, one_mul]
    linarith
  intro h0
  rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
  linarith

/-- **Theorem 2.1 Part 2 (real-axis boundary value of `L_ℓ`)**:
For every `ℓ : ℕ` and every `x > 0`,
`Im L_ℓ(x) = Im(x * ĥ_ℓ^{(1)'}(x) / ĥ_ℓ^{(1)}(x)) = P_ℓ(x) = x / (ĵ_ℓ(x)² + ŷ_ℓ(x)²)`. -/
theorem exteriorLogDeriv_ofReal_im (ℓ : ℕ) {x : ℝ} (hx : 0 < x) :
    (exteriorLogDeriv ℓ (x : ℂ)).im = penetrability ℓ x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne
  have hne : riccatiH1 ℓ (x : ℂ) ≠ 0 := riccatiH1_ofReal_ne_zero ℓ hx_ne
  have hnorm : ‖riccatiH1 ℓ (x : ℂ)‖ ^ 2 = nicholsonPoly ℓ x := (riccati_nicholson_identity ℓ hx_ne).1
  unfold exteriorLogDeriv penetrability
  have hdiv : riccatiH1Deriv ℓ (x : ℂ) / riccatiH1 ℓ (x : ℂ) =
      (riccatiH2 ℓ (x : ℂ) * riccatiH1Deriv ℓ (x : ℂ)) / ((‖riccatiH1 ℓ (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : riccatiH2 ℓ (x : ℂ) * riccatiH1 ℓ (x : ℂ) = ((‖riccatiH1 ℓ (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← star_riccatiH1_ofReal, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpos : (‖riccatiH1 ℓ (x : ℂ)‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    rw [div_eq_div_iff hne (by exact_mod_cast hpos)]
    calc riccatiH1Deriv ℓ (x : ℂ) * ((‖riccatiH1 ℓ (x : ℂ)‖ ^ 2 : ℝ) : ℂ)
        = riccatiH1Deriv ℓ (x : ℂ) * (riccatiH2 ℓ (x : ℂ) * riccatiH1 ℓ (x : ℂ)) := by rw [hmul]
      _ = (riccatiH2 ℓ (x : ℂ) * riccatiH1Deriv ℓ (x : ℂ)) * riccatiH1 ℓ (x : ℂ) := by ring
  have hw := riccatiH_wronskian ℓ hxC
  -- Note conj(h2 * h1') = h1 * h2', so (h2 * h1') - conj(h2 * h1') = 2 i Im(h2 * h1') = 2 i
  have hconj : starRingEnd ℂ (riccatiH2 ℓ (x : ℂ) * riccatiH1Deriv ℓ (x : ℂ)) =
      riccatiH2Deriv ℓ (x : ℂ) * riccatiH1 ℓ (x : ℂ) := by
    rw [map_mul, ← star_riccatiH1_ofReal, starRingEnd_self_apply, star_riccatiH1Deriv_ofReal, mul_comm]
  have him_prod : (riccatiH2 ℓ (x : ℂ) * riccatiH1Deriv ℓ (x : ℂ)).im = 1 := by
    have hsub := Complex.sub_conj (riccatiH2 ℓ (x : ℂ) * riccatiH1Deriv ℓ (x : ℂ))
    rw [hconj, hw] at hsub
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have h1 : (((riccatiH2 ℓ (x : ℂ) * riccatiH1Deriv ℓ (x : ℂ)).im : ℂ)) = 1 := by
      have : (2 * Complex.I) * ((riccatiH2 ℓ (x : ℂ) * riccatiH1Deriv ℓ (x : ℂ)).im : ℂ) = 2 * Complex.I * 1 := by
        push_cast at hsub
        linear_combination -hsub
      exact mul_left_cancel₀ hI this
    exact_mod_cast h1
  rw [mul_div_assoc, hdiv, ← mul_div_assoc, Complex.div_ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him_prod, mul_one, hnorm]

/-- **Exact `k₀ R = 1/2` Riccati--Hankel formulas** (closes the link between `RiccatiBessel` and
Theorem 4.1(3)'s explicit `2 × 2` Quantum Huygens super-absorber at `k₀ R = 1/2`):
`ĥ_0^{(1)}(z) = -i e^{iz}`, `ĥ_1^{(1)}(z) = -e^{iz}(1 + i/z)`,
`L_0(1/2) = i/2`, `L_1(1/2) = -4/5 + i/10`, `P_0(1/2) = 1/2`, `P_1(1/2) = 1/10`. -/
theorem riccatiH1_zero_eq (z : ℂ) :
    riccatiH1 0 z = -Complex.I * Complex.exp (Complex.I * z) := by
  unfold riccatiH1 besselTheta
  simp [besselPolyCoeff]

theorem riccatiH1_one_eq {z : ℂ} (hz : z ≠ 0) :
    riccatiH1 1 z = -Complex.exp (Complex.I * z) * (1 + Complex.I / z) := by
  unfold riccatiH1 besselTheta
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, besselPolyCoeff,
    Nat.zero_le, le_refl, ↓reduceIte, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.sub_self, Nat.sub_zero, pow_zero, pow_one, zero_add, div_one, Nat.cast_one, Nat.cast_ofNat]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

theorem exteriorLogDeriv_zero_eq {z : ℂ} (hz : z ≠ 0) :
    exteriorLogDeriv 0 z = Complex.I * z := by
  unfold exteriorLogDeriv riccatiH1Deriv
  rw [riccatiH1_zero_eq, riccatiH1_one_eq hz]
  have hexp : Complex.exp (Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem exteriorLogDeriv_one_eq {z : ℂ} (hz : z ≠ 0) (hz1 : 1 + Complex.I / z ≠ 0) :
    exteriorLogDeriv 1 z = (Complex.I * z ^ 2 - z - Complex.I) / (z + Complex.I) := by
  unfold exteriorLogDeriv
  rw [riccatiH1Deriv_succ 0 hz, riccatiH1_zero_eq, riccatiH1_one_eq hz]
  have hexp : Complex.exp (Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hzi : z + Complex.I ≠ 0 := by
    intro h
    apply hz1
    have : z + Complex.I = z * (1 + Complex.I / z) := by field_simp
    rw [this] at h
    exact (mul_eq_zero.mp h).resolve_left hz
  field_simp
  ring

theorem exteriorLogDeriv_half_values :
    exteriorLogDeriv 0 (1 / 2 : ℂ) = Complex.I / 2 ∧
    exteriorLogDeriv 1 (1 / 2 : ℂ) = -((4 : ℂ) / 5) + Complex.I / 10 ∧
    penetrability 0 (1 / 2 : ℝ) = 1 / 2 ∧
    penetrability 1 (1 / 2 : ℝ) = 1 / 10 := by
  have hz : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hz1 : (1 : ℂ) + Complex.I / (1 / 2 : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exteriorLogDeriv_zero_eq hz]; ring
  · rw [exteriorLogDeriv_one_eq hz hz1]
    have hden : ((1 / 2 : ℂ) + Complex.I) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; norm_num at hre
    rw [div_eq_iff hden]
    ring_nf; simp [Complex.I_sq]; ring
  · unfold penetrability nicholsonPoly; norm_num
  · unfold penetrability nicholsonPoly
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.sub_self, Nat.sub_zero, zero_add]
    norm_num

/-! ### 6. Upper-Half-Plane Exponential Decay, Nonvanishing, and Theorem 2.1 Eq. (11) for Exact `ĥ_ℓ^{(1)}(kr)` -/

/-- Upper bound on `‖besselTheta ℓ w‖` for `‖w‖ ≥ c > 0`: uniform polynomial bound in `1/‖w‖`. -/
lemma norm_besselTheta_le (ℓ : ℕ) {w : ℂ} (hw : 0 < ‖w‖) :
    ‖besselTheta ℓ w‖ ≤
      ∑ k ∈ Finset.range (ℓ + 1), besselPolyCoeff ℓ k / (2 * ‖w‖) ^ k := by
  unfold besselTheta
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_ofNat]
  rw [abs_of_nonneg (le_of_lt (besselPolyCoeff_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))]

/-- `besselTheta ℓ (c * r) → 1` as `r → +∞` for any `c ≠ 0`. -/
lemma tendsto_besselTheta_atTop (ℓ : ℕ) {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun r : ℝ => besselTheta ℓ (c * (r : ℂ))) atTop (𝓝 1) := by
  unfold besselTheta
  rw [show (1 : ℂ) = ∑ k ∈ Finset.range (ℓ + 1), if k = 0 then (1 : ℂ) else 0 by
    rw [Finset.sum_ite_eq' (Finset.range (ℓ + 1)) 0]; simp]
  have hsum_tend : ∀ s : Finset ℕ,
      Tendsto (fun r : ℝ => ∑ k ∈ s, (besselPolyCoeff ℓ k : ℂ) / (2 * (c * (r : ℂ))) ^ k)
        atTop (𝓝 (∑ k ∈ s, if k = 0 then (1 : ℂ) else 0)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [tendsto_const_nhds]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine Filter.Tendsto.add ?_ ih
      cases a with
      | zero => simp [besselPolyCoeff_zero, tendsto_const_nhds]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hnorm : Tendsto (fun r : ℝ => ‖(besselPolyCoeff ℓ (m + 1) : ℂ) / (2 * (c * (r : ℂ))) ^ (m + 1)‖)
            atTop (𝓝 0) := by
          have hconst : 0 < (2 * ‖c‖) ^ (m + 1) := by positivity
          have hpow : Tendsto (fun r : ℝ => |besselPolyCoeff ℓ (m + 1)| / ((2 * ‖c‖) ^ (m + 1) * r ^ (m + 1)))
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun r : ℝ => r ^ (m + 1)) atTop atTop :=
              tendsto_pow_atTop (Nat.succ_ne_zero m)
            have h2 : Tendsto (fun r : ℝ => (2 * ‖c‖) ^ (m + 1) * r ^ (m + 1)) atTop atTop :=
              Filter.Tendsto.const_mul_atTop hconst h1
            exact tendsto_const_nhds.div_atTop h2
          refine hpow.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
          simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
            Complex.norm_ofNat, abs_of_pos hr]
          ring
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  exact hsum_tend (Finset.range (ℓ + 1))

/-- Exponential decay of `‖ĥ_ℓ^{(1)}(k r)‖` as `r → +∞` when `k.im > 0`:
for `r ≥ R > 0`, `‖ĥ_ℓ^{(1)}(k r)‖ ≤ C * exp(-k.im * r)`. -/
lemma norm_riccatiH1_exp_bound (ℓ : ℕ) {R : ℝ} (hR : 0 < R) {k : ℂ} (hk : 0 < k.im) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ici R, ‖riccatiH1 ℓ (k * (r : ℂ))‖ ≤ C * Real.exp (-k.im * r) := by
  have hk_ne : k ≠ 0 := fun h => by rw [h, Complex.zero_im] at hk; exact lt_irrefl 0 hk
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
  set C : ℝ := ∑ m ∈ Finset.range (ℓ + 1), besselPolyCoeff ℓ m / (2 * ‖k‖ * R) ^ m
  refine ⟨C, Finset.sum_nonneg fun m _ => by
    have : 0 ≤ besselPolyCoeff ℓ m := by
      by_cases hm : m ≤ ℓ
      · exact le_of_lt (besselPolyCoeff_pos hm)
      · rw [besselPolyCoeff_of_gt (Nat.lt_of_not_le hm)]
    positivity, ?_⟩
  intro r hr
  have hr_pos : 0 < r := lt_of_lt_of_le hR hr
  unfold riccatiH1
  rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
      Complex.norm_exp]
  have him : (Complex.I * (k * (r : ℂ))).re = -k.im * r := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [him, mul_comm (Real.exp (-k.im * r))]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have hw_pos : 0 < ‖-Complex.I * (k * (r : ℂ))‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr_pos]
    positivity
  refine (norm_besselTheta_le ℓ hw_pos).trans (Finset.sum_le_sum fun m hm => ?_)
  have hnorm_w : ‖-Complex.I * (k * (r : ℂ))‖ = ‖k‖ * r := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr_pos]
  rw [hnorm_w]
  have hle : (2 * ‖k‖ * R) ^ m ≤ (2 * (‖k‖ * r)) ^ m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    nlinarith [show R ≤ r from hr, norm_nonneg k]
  have hnn : 0 ≤ besselPolyCoeff ℓ m :=
    le_of_lt (besselPolyCoeff_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
  exact div_le_div_of_nonneg_left hnn (by positivity) hle

/-- **Theorem 2.1 Eq. (11) for the EXACT Riccati--Hankel function `u(r) = ĥ_ℓ^{(1)}(k r)`**:
For `R, μ, ℏ > 0`, `ℓ : ℕ`, `E : ℂ` with `E.im > 0`, and `k : ℂ` with `k² = (2μ/ℏ²) E` and `k.im > 0`:
1. `ĥ_ℓ^{(1)}(k R) ≠ 0` (nonvanishing in `ℂ₊`),
2. `Im L_ℓ(k R) = (2 μ Im(E) R / (ℏ² ‖ĥ_ℓ^{(1)}(k R)‖²)) ∫_R^∞ ‖ĥ_ℓ^{(1)}(k r)‖² dr`,
3. `0 < Im L_ℓ(k R)`. -/
theorem exact_riccatiH1_exterior_green_identity
    (R μ ℏ : ℝ) (hR : 0 < R) (hμ : 0 < μ) (hℏ : 0 < ℏ)
    (ℓ : ℕ) (E k : ℂ) (hγ : 0 < E.im)
    (hk_sq : k ^ 2 = ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E)
    (hk_im : 0 < k.im) :
    riccatiH1 ℓ (k * (R : ℂ)) ≠ 0 ∧
    (exteriorLogDeriv ℓ (k * (R : ℂ))).im =
      (2 * μ * E.im * R / (ℏ ^ 2 * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2)) *
        (∫ r in Ioi R, ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2) ∧
    0 < (exteriorLogDeriv ℓ (k * (R : ℂ))).im := by
  have hk_ne : k ≠ 0 := fun h => by rw [h, Complex.zero_im] at hk_im; exact lt_irrefl 0 hk_im
  set u : ℝ → ℂ := fun r => riccatiH1 ℓ (k * (r : ℂ))
  set u' : ℝ → ℂ := fun r => k * riccatiH1Deriv ℓ (k * (r : ℂ))
  have hkr_ne : ∀ r ∈ Ici R, k * (r : ℂ) ≠ 0 := fun r hr =>
    mul_ne_zero hk_ne (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hR hr).ne')
  have hu_deriv : ∀ r ∈ Ici R, HasDerivAt u (u' r) r := by
    intro r hr
    have hlin : HasDerivAt (fun t : ℝ => k * (t : ℂ)) k r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul k
    have hfd := ((hasDerivAt_riccatiH1 ℓ (hkr_ne r hr)).hasFDerivAt.restrictScalars ℝ).comp r hlin.hasFDerivAt
    have hd := hfd.hasDerivAt
    refine hd.congr_deriv ?_
    simp [u', mul_comm]
  have hu'_deriv : ∀ r ∈ Ici R, HasDerivAt u'
      ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * u r - (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) * u r) r := by
    intro r hr
    have hlin : HasDerivAt (fun t : ℝ => k * (t : ℂ)) k r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul k
    have hfd := ((hasDerivAt_riccatiH1Deriv ℓ (hkr_ne r hr)).hasFDerivAt.restrictScalars ℝ).comp r hlin.hasFDerivAt
    have hcomp := hfd.hasDerivAt.const_mul k
    refine hcomp.congr_deriv ?_
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hR hr).ne'
    simp only [u, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul]
    rw [← hk_sq]
    push_cast
    field_simp
  have hu_cont : ContinuousOn u (Ici R) :=
    fun r hr => (hu_deriv r hr).continuousAt.continuousWithinAt
  -- L² integrability of u on (R, ∞) from exponential decay
  obtain ⟨C0, hC0_nn, hC0⟩ := norm_riccatiH1_exp_bound ℓ hR hk_im
  have hexp_int : IntegrableOn (fun r : ℝ => C0 ^ 2 * Real.exp (-(2 * k.im) * r)) (Ioi R) volume := by
    have h1 : IntegrableOn (fun r : ℝ => Real.exp (-(2 * k.im) * r)) (Ioi R) volume :=
      integrableOn_exp_mul_Ioi (by linarith : -(2 * k.im) < 0) R
    exact h1.const_mul (C0 ^ 2)
  have hu_L2 : IntegrableOn (fun r : ℝ => ‖u r‖ ^ 2) (Ioi R) volume := by
    refine Integrable.mono' hexp_int
      (((hu_cont.mono Ioi_subset_Ici_self).norm.pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hC0 r (le_of_lt hr)
    have h2 : ‖u r‖ ^ 2 ≤ (C0 * Real.exp (-k.im * r)) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  -- Nonvanishing of u on (R, ∞) near ∞ implies ∫_R^∞ ‖u r‖² dr > 0
  have hθ_lim := tendsto_besselTheta_atTop ℓ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk_ne)
  have hθ_ev : ∀ᶠ r : ℝ in atTop, (1 / 2 : ℝ) ≤ ‖besselTheta ℓ (-Complex.I * (k * (r : ℂ)))‖ := by
    have h1 : Tendsto (fun r : ℝ => ‖besselTheta ℓ (-Complex.I * (k * (r : ℂ)))‖) atTop (𝓝 1) := by
      have h' : (fun r : ℝ => ‖besselTheta ℓ (-Complex.I * (k * (r : ℂ)))‖) =
          (fun r : ℝ => ‖besselTheta ℓ ((-Complex.I * k) * (r : ℂ))‖) := by
        funext r; congr 2; ring
      rw [h']
      simpa using hθ_lim.norm
    exact h1.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp hθ_ev
  have hu_pos_at : ∃ r0 ∈ Ioi R, 0 < ‖u r0‖ ^ 2 := by
    refine ⟨max (R + 1) M0, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    have hge := hM0 (max (R + 1) M0) (le_max_right _ _)
    have hnorm_pos : 0 < ‖u (max (R + 1) M0)‖ := by
      unfold u riccatiH1
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_exp]
      positivity
    exact sq_pos_of_pos hnorm_pos
  have hu_L2_pos : 0 < ∫ r in Ioi R, ‖u r‖ ^ 2 := by
    obtain ⟨r0, hr0_mem, hr0_pos⟩ := hu_pos_at
    have hcont_sq : ContinuousAt (fun r : ℝ => ‖u r‖ ^ 2) r0 :=
      ((hu_deriv r0 (le_of_lt hr0_mem)).continuousAt.norm).pow 2
    have hev : ∀ᶠ r in 𝓝 r0, ‖u r0‖ ^ 2 / 2 < ‖u r‖ ^ 2 :=
      hcont_sq.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    set a := max R (r0 - δ / 2)
    set b := r0 + δ / 2
    have hab : a < b := by
      simp only [a, b, max_lt_iff]
      exact ⟨by linarith [show R < r0 from hr0_mem], by linarith⟩
    have hsub : Ioo a b ⊆ Ioi R := fun x hx => lt_of_le_of_lt (le_max_left _ _) hx.1
    have hle_int : (∫ r in Ioo a b, ‖u r0‖ ^ 2 / 2) ≤ ∫ r in Ioi R, ‖u r‖ ^ 2 := by
      have h1 : ∫ r in Ioo a b, ‖u r0‖ ^ 2 / 2 ≤ ∫ r in Ioo a b, ‖u r‖ ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hu_L2.mono_set hsub)
          measurableSet_Ioo fun x hx => ?_
        have hdist : dist x r0 < δ := by
          rw [Real.dist_eq, abs_lt]
          have ha_le : r0 - δ / 2 ≤ a := le_max_right _ _
          have hb_eq : b = r0 + δ / 2 := rfl
          constructor <;> linarith [hx.1, hx.2, ha_le, hb_eq]
        exact le_of_lt (hδ hdist)
      have h2 : ∫ r in Ioo a b, ‖u r‖ ^ 2 ≤ ∫ r in Ioi R, ‖u r‖ ^ 2 :=
        setIntegral_mono_set hu_L2 (ae_of_all _ fun x => sq_nonneg _) (Filter.Eventually.of_forall hsub)
      exact h1.trans h2
    have hconst_pos : 0 < ∫ r in Ioo a b, ‖u r0‖ ^ 2 / 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (le_of_lt (sub_pos.mpr hab))]
      positivity
    exact lt_of_lt_of_le hconst_pos hle_int
  -- Boundary flux Im(conj(u(M)) u'(M)) → 0 as M → ∞
  obtain ⟨C1, hC1_nn, hC1⟩ := norm_riccatiH1_exp_bound (ℓ + 1) hR hk_im
  have h_flux_zero : Tendsto (fun M : ℝ => (starRingEnd ℂ (u M) * u' M).im) atTop (𝓝 0) := by
    have hnorm_zero : Tendsto (fun M : ℝ => ‖starRingEnd ℂ (u M) * u' M‖) atTop (𝓝 0) := by
      have hbound : ∀ M ∈ Ici R, ‖starRingEnd ℂ (u M) * u' M‖ ≤
          (C0 * (((ℓ : ℝ) + 1) / R * C0 + ‖k‖ * C1)) * Real.exp (-(2 * k.im) * M) := by
        intro M hM
        have hM_pos : 0 < M := lt_of_lt_of_le hR hM
        rw [norm_mul, starRingEnd_apply, norm_star]
        have huM := hC0 M hM
        have hu1M := hC1 M hM
        have hu'M : ‖u' M‖ ≤ (((ℓ : ℝ) + 1) / R * C0 + ‖k‖ * C1) * Real.exp (-k.im * M) := by
          unfold u' riccatiH1Deriv
          have heq : k * ((((ℓ : ℂ) + 1) / (k * (M : ℂ))) * riccatiH1 ℓ (k * (M : ℂ)) -
              riccatiH1 (ℓ + 1) (k * (M : ℂ))) =
              (((ℓ : ℂ) + 1) / (M : ℂ)) * riccatiH1 ℓ (k * (M : ℂ)) -
              k * riccatiH1 (ℓ + 1) (k * (M : ℂ)) := by
            field_simp [hk_ne]
          rw [heq]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos, norm_mul]
          have hℓ_norm : ‖((ℓ : ℂ) + 1)‖ = (ℓ : ℝ) + 1 := by
            have : ((ℓ : ℂ) + 1) = (((ℓ : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [hℓ_norm]
          have hdiv_le : ((ℓ : ℝ) + 1) / M ≤ ((ℓ : ℝ) + 1) / R :=
            div_le_div_of_nonneg_left (by positivity) hR hM
          have hterm1 : ((ℓ : ℝ) + 1) / M * ‖riccatiH1 ℓ (k * (M : ℂ))‖ ≤
              (((ℓ : ℝ) + 1) / R * C0) * Real.exp (-k.im * M) := by
            calc ((ℓ : ℝ) + 1) / M * ‖riccatiH1 ℓ (k * (M : ℂ))‖
                ≤ ((ℓ : ℝ) + 1) / R * (C0 * Real.exp (-k.im * M)) :=
                  mul_le_mul hdiv_le huM (norm_nonneg _) (by positivity)
              _ = (((ℓ : ℝ) + 1) / R * C0) * Real.exp (-k.im * M) := by ring
          have hterm2 : ‖k‖ * ‖riccatiH1 (ℓ + 1) (k * (M : ℂ))‖ ≤
              (‖k‖ * C1) * Real.exp (-k.im * M) := by
            calc ‖k‖ * ‖riccatiH1 (ℓ + 1) (k * (M : ℂ))‖
                ≤ ‖k‖ * (C1 * Real.exp (-k.im * M)) :=
                  mul_le_mul_of_nonneg_left hu1M (norm_nonneg _)
              _ = (‖k‖ * C1) * Real.exp (-k.im * M) := by ring
          linarith
        calc ‖u M‖ * ‖u' M‖
            ≤ (C0 * Real.exp (-k.im * M)) *
              ((((ℓ : ℝ) + 1) / R * C0 + ‖k‖ * C1) * Real.exp (-k.im * M)) :=
              mul_le_mul huM hu'M (norm_nonneg _) (by positivity)
          _ = (C0 * (((ℓ : ℝ) + 1) / R * C0 + ‖k‖ * C1)) * Real.exp (-(2 * k.im) * M) := by
              have hexp2 : Real.exp (-k.im * M) * Real.exp (-k.im * M) = Real.exp (-(2 * k.im) * M) := by
                rw [← Real.exp_add]; congr 1; ring
              calc (C0 * Real.exp (-k.im * M)) *
                    ((((ℓ : ℝ) + 1) / R * C0 + ‖k‖ * C1) * Real.exp (-k.im * M))
                  = (C0 * (((ℓ : ℝ) + 1) / R * C0 + ‖k‖ * C1)) *
                    (Real.exp (-k.im * M) * Real.exp (-k.im * M)) := by ring
                _ = _ := by rw [hexp2]
      have htop : Tendsto (fun M : ℝ => (C0 * (((ℓ : ℝ) + 1) / R * C0 + ‖k‖ * C1)) *
          Real.exp (-(2 * k.im) * M)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M : ℝ => -(2 * k.im) * M) atTop atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (C0 * (((ℓ : ℝ) + 1) / R * C0 + ‖k‖ * C1))
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨R, hbound⟩) htop
    have him_le : ∀ M, ‖(starRingEnd ℂ (u M) * u' M).im‖ ≤ ‖starRingEnd ℂ (u M) * u' M‖ :=
      fun M => by rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _
    exact squeeze_zero_norm' (Filter.Eventually.of_forall him_le) hnorm_zero
  -- Prove u R ≠ 0 by Green's identity (if u R = 0 then 0 = c * ∫_R^∞ ‖u‖² > 0!)
  have hu_R : u R ≠ 0 := by
    intro h0
    set f : ℝ → ℝ := fun r => (starRingEnd ℂ (u r) * u' r).im
    set c : ℝ := 2 * μ * E.im / ℏ ^ 2
    have hc_pos : 0 < c := by positivity
    have hf_deriv : ∀ r ∈ Ici R, HasDerivAt f (-c * ‖u r‖ ^ 2) r := by
      intro r hr
      have h1 : HasDerivAt (fun t => starRingEnd ℂ (u t)) (starRingEnd ℂ (u' r)) r :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hu_deriv r hr)
      have hprod := h1.mul (hu'_deriv r hr)
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hprod
      have hnormsq : ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      refine him.congr_deriv ?_
      change (starRingEnd ℂ (u' r) * u' r + starRingEnd ℂ (u r) *
        ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * u r -
          (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) * u r)).im = -c * ‖u r‖ ^ 2
      have hrearr : starRingEnd ℂ (u r) *
          ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * u r -
            (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) * u r) =
          ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) -
            (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E)) * (starRingEnd ℂ (u r) * u r) := by ring
      rw [Complex.add_im, hnormsq, Complex.ofReal_im, zero_add, hrearr, hnormsq,
          Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
          Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, zero_sub]
      simp only [c]; ring
    have hFTC : ∀ M : ℝ, R ≤ M → f M - f R = -c * (∫ r in R..M, ‖u r‖ ^ 2) := by
      intro M hRM
      have hcont : ContinuousOn (fun r => -c * ‖u r‖ ^ 2) (uIcc R M) := by
        rw [Set.uIcc_of_le hRM]
        exact continuousOn_const.mul ((hu_cont.mono Set.Icc_subset_Ici_self).norm.pow 2)
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hf_deriv x (by rw [Set.uIcc_of_le hRM] at hx; exact hx.1))
        hcont.intervalIntegrable
      rw [intervalIntegral.integral_const_mul] at hval
      exact hval.symm
    have hIntLim := intervalIntegral_tendsto_integral_Ioi R hu_L2 tendsto_id
    have hRHS_lim : Tendsto (fun M : ℝ => -c * (∫ r in R..M, ‖u r‖ ^ 2)) atTop
        (𝓝 (-c * (∫ r in Ioi R, ‖u r‖ ^ 2))) := tendsto_const_nhds.mul hIntLim
    have hLHS_lim : Tendsto (fun M : ℝ => f M - f R) atTop (𝓝 (0 - f R)) :=
      h_flux_zero.sub tendsto_const_nhds
    have hfR_neg : 0 - f R = -c * (∫ r in Ioi R, ‖u r‖ ^ 2) :=
      tendsto_nhds_unique (hLHS_lim.congr' (Filter.eventually_atTop.mpr ⟨R, hFTC⟩)) hRHS_lim
    have hfR_zero : f R = 0 := by simp [f, h0]
    rw [hfR_zero] at hfR_neg
    have hpos : 0 < c * (∫ r in Ioi R, ‖u r‖ ^ 2) := mul_pos hc_pos hu_L2_pos
    linarith
  have hgreen := finiteRange_exterior_green_identity R μ ℏ hR hμ hℏ ℓ E hγ u u'
    hu_deriv hu'_deriv hu_R hu_cont hu_L2 hu_L2_pos h_flux_zero
  have heq_L : (R : ℂ) * (u' R / u R) = exteriorLogDeriv ℓ (k * (R : ℂ)) := by
    unfold exteriorLogDeriv u u'; ring
  rw [heq_L] at hgreen
  exact ⟨hu_R, hgreen.1, hgreen.2⟩

/-- **High-energy imaginary-axis growth `Im L_ℓ(k(iγ) R) → +∞` as `γ → +∞` (Theorem 2.1 Step 8):**
With `k(iγ) = √(γ/2) (1 + i)` (so `k² = i γ` and `Im k > 0`),
`L_ℓ(k(iγ) R) = (ℓ + 1) + i k(iγ) R * θ_{ℓ+1}(-i k(iγ) R) / θ_ℓ(-i k(iγ) R)`.
Since `θ_m(-i k(iγ) R) → 1` as `γ → +∞` and `Im(i k(iγ) R) = R √(γ/2) → +∞`,
we prove `Tendsto (fun γ => (exteriorLogDeriv ℓ (k_imag γ * R)).im) atTop atTop`,
which directly forces `a_lin = 0` (`(Im L_ℓ(iγ))⁻¹ / γ → 0`) in Theorem 2.1(3)! -/
theorem tendsto_exteriorLogDeriv_im_atTop (ℓ : ℕ) {R : ℝ} (hR : 0 < R) :
    let k_imag : ℝ → ℂ := fun γ => ((Real.sqrt (γ / 2) : ℝ) : ℂ) * (1 + Complex.I)
    Tendsto (fun γ : ℝ => (exteriorLogDeriv ℓ (k_imag γ * (R : ℂ))).im) atTop atTop ∧
    Tendsto (fun γ : ℝ => (exteriorLogDeriv ℓ (k_imag γ * (R : ℂ))).im⁻¹ / γ) atTop (𝓝 0) := by
  intro k_imag
  set c : ℂ := -Complex.I * (1 + Complex.I) * (R : ℂ)
  have hc_ne : c ≠ 0 := by
    have h1I : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h1I)
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hsqrt_top : Tendsto (fun γ : ℝ => Real.sqrt (γ / 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hθ0 : Tendsto (fun γ : ℝ => besselTheta ℓ (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ))) atTop (𝓝 1) :=
    (tendsto_besselTheta_atTop ℓ hc_ne).comp hsqrt_top
  have hθ1 : Tendsto (fun γ : ℝ => besselTheta (ℓ + 1) (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ))) atTop (𝓝 1) :=
    (tendsto_besselTheta_atTop (ℓ + 1) hc_ne).comp hsqrt_top
  have hratio : Tendsto (fun γ : ℝ =>
      besselTheta (ℓ + 1) (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ)) /
        besselTheta ℓ (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ))) atTop (𝓝 1) := by
    have h := hθ1.div hθ0 one_ne_zero
    rw [div_one] at h
    exact h
  -- Express L_ℓ(k R) = (ℓ + 1) + i k R * (θ_{ℓ+1} / θ_ℓ) for large γ
  have hL_eq : ∀ᶠ γ : ℝ in atTop,
      exteriorLogDeriv ℓ (k_imag γ * (R : ℂ)) =
        ((ℓ : ℂ) + 1) +
          (Complex.I * (k_imag γ * (R : ℂ))) *
            (besselTheta (ℓ + 1) (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ)) /
              besselTheta ℓ (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ))) := by
    have hθ_ne : ∀ᶠ γ : ℝ in atTop, besselTheta ℓ (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ)) ≠ 0 :=
      hθ0.eventually (isOpen_ne.mem_nhds one_ne_zero)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hθ_ne] with γ hγ hθne
    have hsq_pos : 0 < Real.sqrt (γ / 2) := Real.sqrt_pos.mpr (by positivity)
    have h1I : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hkR_ne : k_imag γ * (R : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hsq_pos.ne') h1I)
        (Complex.ofReal_ne_zero.mpr hR.ne')
    have harg : -Complex.I * (k_imag γ * (R : ℂ)) = c * ((Real.sqrt (γ / 2) : ℝ) : ℂ) := by
      simp only [c, k_imag]; ring
    unfold exteriorLogDeriv riccatiH1Deriv riccatiH1
    rw [harg]
    have hk_ne : k_imag γ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hsq_pos.ne') h1I
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hexp_ne : Complex.exp (Complex.I * (k_imag γ * (R : ℂ))) ≠ 0 := Complex.exp_ne_zero _
    have hIp_ne : (-Complex.I) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    have hIsucc : (-Complex.I) ^ (ℓ + 1 + 1) = (-Complex.I) ^ (ℓ + 1) * (-Complex.I) := pow_succ _ _
    rw [hIsucc]
    field_simp [hk_ne, hR_ne, hkR_ne, hθne, hexp_ne, hIp_ne]
    ring_nf
  -- Im(i k_imag γ R * ratio) = R √(γ/2) * (ratio.re - ratio.im) ≥ (R / 2) √(γ/2) eventually!
  have him_ge : ∀ᶠ γ : ℝ in atTop, (R / 2) * Real.sqrt (γ / 2) ≤ (exteriorLogDeriv ℓ (k_imag γ * (R : ℂ))).im := by
    have hre : Tendsto (fun γ : ℝ =>
        (besselTheta (ℓ + 1) (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ)) /
          besselTheta ℓ (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ))).re) atTop (𝓝 1) :=
      Complex.continuous_re.continuousAt.tendsto.comp hratio
    have him : Tendsto (fun γ : ℝ =>
        (besselTheta (ℓ + 1) (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ)) /
          besselTheta ℓ (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ))).im) atTop (𝓝 0) :=
      Complex.continuous_im.continuousAt.tendsto.comp hratio
    have hdiff : Tendsto (fun γ : ℝ =>
        (besselTheta (ℓ + 1) (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ)) /
          besselTheta ℓ (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ))).re -
        (besselTheta (ℓ + 1) (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ)) /
          besselTheta ℓ (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ))).im) atTop (𝓝 1) := by
      simpa using hre.sub him
    filter_upwards [hL_eq, hdiff.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      Filter.eventually_gt_atTop (0 : ℝ)] with γ hEq hge hγ
    rw [hEq, Complex.add_im]
    have hℓ_im : (((ℓ : ℂ) + 1)).im = 0 := by simp
    have hikR : Complex.I * (k_imag γ * (R : ℂ)) =
        ((Real.sqrt (γ / 2) * R : ℝ) : ℂ) * (-1 + Complex.I) := by
      simp only [k_imag]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hℓ_im, zero_add, hikR, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
    set q := besselTheta (ℓ + 1) (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ)) /
      besselTheta ℓ (c * ((Real.sqrt (γ / 2) : ℝ) : ℂ))
    have hq_im : ((-1 + Complex.I) * q).im = q.re - q.im := by
      simp [Complex.mul_im]; ring
    rw [hq_im]
    have hsq_nn : 0 ≤ Real.sqrt (γ / 2) := Real.sqrt_nonneg _
    have hsqR_nn : 0 ≤ Real.sqrt (γ / 2) * R := mul_nonneg hsq_nn hR.le
    nlinarith [hge, hsqR_nn]
  have htop : Tendsto (fun γ : ℝ => (exteriorLogDeriv ℓ (k_imag γ * (R : ℂ))).im) atTop atTop :=
    Filter.tendsto_atTop_mono' atTop him_ge (Filter.Tendsto.const_mul_atTop (by positivity) hsqrt_top)
  refine ⟨htop, ?_⟩
  have hinv_zero : Tendsto (fun γ : ℝ => (exteriorLogDeriv ℓ (k_imag γ * (R : ℂ))).im⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hγ_inv : Tendsto (fun γ : ℝ => γ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa [div_eq_mul_inv] using hinv_zero.mul hγ_inv

end QuantumScattering

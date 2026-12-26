-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.RiccatiBessel
public import QuantumScattering.FiniteRangeThermal
public import QuantumScattering.ThermalLimits
public import QuantumScattering.HerglotzPoisson
public import QuantumScattering.VdwLangevin
public import QuantumScattering.WeylLimitCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sharp Asymptotic Limits, Exact `p`-Wave `T⁰` Saturation, Actual `I_ℓ` Factorial Decay, and Infinite-`ℓ` Coherent Bounds

Closes the end-to-end asymptotic and infinite-dimensional steps directly from Mathlib and
Lean's three standard axioms:
1. Exact reversed Bessel polynomial bound `‖Q_ℓ(z) - 1‖ ≤ e^{|z|} - 1`, yielding both the
   uniform low-`k_th R` exterior log-derivative lower bound `Im L_ℓ(k(iγ) R) ≥ c₀ (k_th R)² / (2ℓ - 1)`
   and the sharp `γ → 0⁺` asymptotic `Im L_ℓ(k(iγ) R) ≥ (1 - ε) (2 μ γ R² / (ℏ² (2ℓ - 1)))`.
2. Sharp finite-range `T → 0⁺` `T^{ℓ-1}` ceiling (`Eq. (21)`) with zero cancelling `M_derived`,
   plus the explicit passive Robin `p`-wave resonance family proving exact ratio-`1.000000`
   saturation `lim_{T → 0⁺} sup K_{p-wave}(T) = g * pWaveFRConst * (ℏ R / μ)` (`Eq. (22)`).
3. Actual factorial decay of `I_ℓ(β)` (`≤ C₂ ℓ^{7/2} (k_th R)^{2ℓ-1} (e/(4ℓ))^ℓ`) and exact
   `k_th R → 0⁺` prefactor-unity limit (`Theorem 2.2(1)–(2)`).
4. Zero-cancellation power-law `T → 0⁺` `T^{ℓ-1}` ceiling (`Theorem 3.2(2) Eq. (34)`).
5. Non-squared Weyl limit-circle modulus rate (`Eq. (29)`), infinite-`ℓ` monochromatic
   Cauchy--Schwarz (`Eq. (39)`), a.e.-summable infinite-`ℓ` Minkowski (`Eq. (40)`), and
   exact-phase `riccatiH1`/`riccatiH2` Huygens realization at `k₀ R = 1/2`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ComplexOrder Topology Nat Matrix BigOperators
open Filter MeasureTheory Set

namespace QuantumScattering

/-! ### 1. Reversed Bessel Polynomial Bound & Small-`γ` Exterior Log-Derivative Lower Bounds -/

/-- Reversed Bessel polynomial `Q_ℓ(z) = ∑_{j=0}^ℓ ((2ℓ-j)! ℓ! / ((2ℓ)! j! (ℓ-j)!)) (-2 i z)^j`,
so that `ĥ_ℓ^{(1)}(z) = (-i)^{ℓ+1} e^{iz} ((2ℓ)! / (ℓ! (-2iz)^ℓ)) Q_ℓ(z)`. -/
def reversedBesselPoly (ℓ : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (ℓ + 1),
    (((Nat.factorial (2 * ℓ - j) * Nat.factorial ℓ : ℝ) /
      ((Nat.factorial (2 * ℓ) * Nat.factorial j * Nat.factorial (ℓ - j) : ℝ)) : ℝ) : ℂ) *
      (-2 * Complex.I * z) ^ j

/-- Combinatorial coefficient bound: for `j ≤ ℓ`,
`(2ℓ - j)! * ℓ! * 2^j ≤ (2ℓ)! * (ℓ - j)!`. -/
lemma reversedBesselPoly_coeff_mul_two_pow_le (ℓ j : ℕ) (hj : j ≤ ℓ) :
    Nat.factorial (2 * ℓ - j) * Nat.factorial ℓ * 2 ^ j ≤
      Nat.factorial (2 * ℓ) * Nat.factorial (ℓ - j) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ ℓ := Nat.le_of_succ_le hj
    have ih' := ih hk
    have h1 : 2 * ℓ - k = (2 * ℓ - (k + 1)) + 1 := by omega
    have h2 : ℓ - k = (ℓ - (k + 1)) + 1 := by omega
    have hf1 : Nat.factorial (2 * ℓ - k) = (2 * ℓ - k) * Nat.factorial (2 * ℓ - (k + 1)) := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hf2 : Nat.factorial (ℓ - k) = (ℓ - k) * Nat.factorial (ℓ - (k + 1)) := by
      conv_lhs => rw [h2, Nat.factorial_succ]
      rw [← h2]
    have hmul : (2 * ℓ - k) * (Nat.factorial (2 * ℓ - (k + 1)) * Nat.factorial ℓ * 2 ^ (k + 1)) ≤
        (2 * ℓ - k) * (Nat.factorial (2 * ℓ) * Nat.factorial (ℓ - (k + 1))) := by
      have h2le : 2 * (ℓ - k) ≤ 2 * ℓ - k := by omega
      calc (2 * ℓ - k) * (Nat.factorial (2 * ℓ - (k + 1)) * Nat.factorial ℓ * 2 ^ (k + 1))
          = 2 * (Nat.factorial (2 * ℓ - k) * Nat.factorial ℓ * 2 ^ k) := by
              rw [hf1, pow_succ]; ring
        _ ≤ 2 * (Nat.factorial (2 * ℓ) * Nat.factorial (ℓ - k)) :=
              Nat.mul_le_mul_left 2 ih'
        _ = (2 * (ℓ - k)) * (Nat.factorial (2 * ℓ) * Nat.factorial (ℓ - (k + 1))) := by
              rw [hf2]; ring
        _ ≤ (2 * ℓ - k) * (Nat.factorial (2 * ℓ) * Nat.factorial (ℓ - (k + 1))) :=
              Nat.mul_le_mul_right _ h2le
    have hpos : 0 < 2 * ℓ - k := by omega
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Factorization of `riccatiH1` via `reversedBesselPoly`:
`ĥ_ℓ^{(1)}(z) = (-i)^{ℓ+1} e^{iz} ((2ℓ)! / (ℓ! (-2iz)^ℓ)) Q_ℓ(z)` for `z ≠ 0`. -/
lemma riccatiH1_eq_reversedBesselPoly (ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiH1 ℓ z =
      (-Complex.I) ^ (ℓ + 1) * Complex.exp (Complex.I * z) *
        (((Nat.factorial (2 * ℓ) : ℂ) / (Nat.factorial ℓ : ℂ)) / (-2 * Complex.I * z) ^ ℓ) *
        reversedBesselPoly ℓ z := by
  unfold riccatiH1 besselTheta reversedBesselPoly
  rw [mul_assoc ((-Complex.I) ^ (ℓ + 1) * Complex.exp (Complex.I * z))]
  congr 1
  rw [Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => (besselPolyCoeff ℓ k : ℂ) / (2 * (-Complex.I * z)) ^ k) (ℓ + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.mp hj
  have href : ℓ + 1 - 1 - j = ℓ - j := by omega
  rw [href]
  unfold besselPolyCoeff
  have hsum1 : ℓ + (ℓ - j) = 2 * ℓ - j := by omega
  have hsub1 : ℓ - (ℓ - j) = j := by omega
  rw [hsum1, hsub1]
  have hw_ne : (-2 * Complex.I * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hz
  have h2z : 2 * (-Complex.I * z) = -2 * Complex.I * z := by ring
  rw [h2z]
  have hpow : (-2 * Complex.I * z) ^ ℓ = (-2 * Complex.I * z) ^ (ℓ - j) * (-2 * Complex.I * z) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjℓ]
  have hf1 : (Nat.factorial (2 * ℓ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (Nat.factorial ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : (Nat.factorial (ℓ - j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp1 : (-2 * Complex.I * z) ^ (ℓ - j) ≠ 0 := pow_ne_zero _ hw_ne
  have hp2 : (-2 * Complex.I * z) ^ j ≠ 0 := pow_ne_zero _ hw_ne
  rw [if_pos (Nat.sub_le ℓ j)]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [hpow]
  field_simp [hf1, hf2, hf3, hf4, hp1, hp2]

/-- **Exact uniform reversed-Bessel perturbation bound (Theorem 2.2 Step 2):**
For EVERY `ℓ : ℕ` and EVERY `z : ℂ`, `‖Q_ℓ(z) - 1‖ ≤ exp ‖z‖ - 1`. -/
theorem norm_reversedBesselPoly_sub_one_le (ℓ : ℕ) (z : ℂ) :
    ‖reversedBesselPoly ℓ z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  unfold reversedBesselPoly
  rw [Finset.sum_range_succ']
  have h0 :
      (((Nat.factorial (2 * ℓ - 0) * Nat.factorial ℓ : ℝ) /
        ((Nat.factorial (2 * ℓ) * Nat.factorial 0 * Nat.factorial (ℓ - 0) : ℝ)) : ℝ) : ℂ) *
        (-2 * Complex.I * z) ^ 0 = 1 := by
    simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
    have hne : (Nat.factorial (2 * ℓ) : ℝ) * (Nat.factorial ℓ : ℝ) ≠ 0 := by
      have h1 : (0 : ℝ) < Nat.factorial (2 * ℓ) := by exact_mod_cast Nat.factorial_pos _
      have h2 : (0 : ℝ) < Nat.factorial ℓ := by exact_mod_cast Nat.factorial_pos _
      positivity
    rw [div_self hne, Complex.ofReal_one]
  rw [h0, add_sub_cancel_right]
  calc ‖∑ k ∈ Finset.range ℓ,
        (((Nat.factorial (2 * ℓ - (k + 1)) * Nat.factorial ℓ : ℝ) /
          ((Nat.factorial (2 * ℓ) * Nat.factorial (k + 1) * Nat.factorial (ℓ - (k + 1)) : ℝ)) : ℝ) : ℂ) *
          (-2 * Complex.I * z) ^ (k + 1)‖
      ≤ ∑ k ∈ Finset.range ℓ,
        ‖(((Nat.factorial (2 * ℓ - (k + 1)) * Nat.factorial ℓ : ℝ) /
          ((Nat.factorial (2 * ℓ) * Nat.factorial (k + 1) * Nat.factorial (ℓ - (k + 1)) : ℝ)) : ℝ) : ℂ) *
          (-2 * Complex.I * z) ^ (k + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range ℓ, ‖z‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkℓ : k + 1 ≤ ℓ := Finset.mem_range.mp hk
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, mul_pow]
        have hcomb : (Nat.factorial (2 * ℓ - (k + 1)) : ℝ) * (Nat.factorial ℓ : ℝ) * (2 : ℝ) ^ (k + 1) ≤
            (Nat.factorial (2 * ℓ) : ℝ) * (Nat.factorial (ℓ - (k + 1)) : ℝ) := by
          exact_mod_cast reversedBesselPoly_coeff_mul_two_pow_le ℓ (k + 1) hkℓ
        have hf1 : (0 : ℝ) < Nat.factorial (2 * ℓ) := by exact_mod_cast Nat.factorial_pos _
        have hf2 : (0 : ℝ) < Nat.factorial (k + 1) := by exact_mod_cast Nat.factorial_pos _
        have hf3 : (0 : ℝ) < Nat.factorial (ℓ - (k + 1)) := by exact_mod_cast Nat.factorial_pos _
        have hfac : (Nat.factorial (2 * ℓ - (k + 1)) : ℝ) * (Nat.factorial ℓ : ℝ) /
            ((Nat.factorial (2 * ℓ) : ℝ) * (Nat.factorial (k + 1) : ℝ) * (Nat.factorial (ℓ - (k + 1)) : ℝ)) *
            (2 : ℝ) ^ (k + 1) ≤ 1 / (Nat.factorial (k + 1) : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf2]
          nlinarith
        calc ((Nat.factorial (2 * ℓ - (k + 1)) : ℝ) * (Nat.factorial ℓ : ℝ) /
              ((Nat.factorial (2 * ℓ) : ℝ) * (Nat.factorial (k + 1) : ℝ) * (Nat.factorial (ℓ - (k + 1)) : ℝ))) *
              ((2 : ℝ) ^ (k + 1) * ‖z‖ ^ (k + 1))
            = (((Nat.factorial (2 * ℓ - (k + 1)) : ℝ) * (Nat.factorial ℓ : ℝ) /
                ((Nat.factorial (2 * ℓ) : ℝ) * (Nat.factorial (k + 1) : ℝ) * (Nat.factorial (ℓ - (k + 1)) : ℝ))) *
                (2 : ℝ) ^ (k + 1)) * ‖z‖ ^ (k + 1) := by ring
          _ ≤ (1 / (Nat.factorial (k + 1) : ℝ)) * ‖z‖ ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hfac (pow_nonneg (norm_nonneg z) _)
          _ = ‖z‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by ring
    _ ≤ Real.exp ‖z‖ - 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (norm_nonneg z) (ℓ + 1)
        rw [Finset.sum_range_succ'] at hsum
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
        linarith

/-- Ratio lower bound `‖ĥ_ℓ^{(1)}(k r)‖² / ‖ĥ_ℓ^{(1)}(k R)‖²` on `r ∈ [R, Λ R]`. -/
lemma riccatiH1_norm_sq_ratio_ge (ℓ : ℕ) {R r Λ : ℝ} {k : ℂ}
    (hR : 0 < R) (hΛ : 1 < Λ) (hr : r ∈ Icc R (Λ * R)) (hk_im : 0 < k.im)
    (hsmall : Real.exp (‖k‖ * (Λ * R)) < 2) :
    Real.exp (-2 * ‖k‖ * (Λ * R)) *
      ((2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R)) ^ 2 *
      (R / r) ^ (2 * ℓ) * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2 ≤
    ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2 := by
  have hk_ne : k ≠ 0 := by intro h; rw [h, Complex.zero_im] at hk_im; exact lt_irrefl _ hk_im
  have hr_pos : 0 < r := lt_of_lt_of_le hR hr.1
  have hkR_ne : k * (R : ℂ) ≠ 0 := mul_ne_zero hk_ne (Complex.ofReal_ne_zero.mpr hR.ne')
  have hkr_ne : k * (r : ℂ) ≠ 0 := mul_ne_zero hk_ne (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  rw [riccatiH1_eq_reversedBesselPoly ℓ hkR_ne, riccatiH1_eq_reversedBesselPoly ℓ hkr_ne]
  have hnorm_fac : ∀ x : ℝ, 0 < x →
      ‖(-Complex.I) ^ (ℓ + 1) * Complex.exp (Complex.I * (k * (x : ℂ))) *
        (((Nat.factorial (2 * ℓ) : ℂ) / (Nat.factorial ℓ : ℂ)) / (-2 * Complex.I * (k * (x : ℂ))) ^ ℓ) *
        reversedBesselPoly ℓ (k * (x : ℂ))‖ =
      Real.exp (-k.im * x) *
        ((Nat.factorial (2 * ℓ) : ℝ) / (Nat.factorial ℓ : ℝ) / ((2 * ‖k‖ * x) ^ ℓ)) *
        ‖reversedBesselPoly ℓ (k * (x : ℂ))‖ := fun x hx => by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
        Complex.norm_exp, norm_div, norm_pow]
    have him : (Complex.I * (k * (x : ℂ))).re = -k.im * x := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [him]
    have hcoeff : ‖((Nat.factorial (2 * ℓ) : ℂ) / (Nat.factorial ℓ : ℂ))‖ =
        (Nat.factorial (2 * ℓ) : ℝ) / (Nat.factorial ℓ : ℝ) := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hbase : ‖-2 * Complex.I * (k * (x : ℂ))‖ = 2 * ‖k‖ * x := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; ring
    rw [hcoeff, hbase]
  rw [hnorm_fac R hR, hnorm_fac r hr_pos]
  -- Bounds on |Q_ℓ(k R)| ≤ exp(|k| R) and |Q_ℓ(k r)| ≥ 2 - exp(|k| Λ R) > 0
  have hQR_le : ‖reversedBesselPoly ℓ (k * (R : ℂ))‖ ≤ Real.exp (‖k‖ * R) := by
    have h1 := norm_reversedBesselPoly_sub_one_le ℓ (k * (R : ℂ))
    have hnorm : ‖k * (R : ℂ)‖ = ‖k‖ * R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    rw [hnorm] at h1
    have htri := norm_le_norm_sub_add (reversedBesselPoly ℓ (k * (R : ℂ))) 1
    rw [norm_one] at htri
    linarith
  have hQr_ge : 2 - Real.exp (‖k‖ * (Λ * R)) ≤ ‖reversedBesselPoly ℓ (k * (r : ℂ))‖ := by
    have h1 := norm_reversedBesselPoly_sub_one_le ℓ (k * (r : ℂ))
    have hnorm : ‖k * (r : ℂ)‖ = ‖k‖ * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    rw [hnorm] at h1
    have hexp_le : Real.exp (‖k‖ * r) ≤ Real.exp (‖k‖ * (Λ * R)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 (norm_nonneg k))
    have htri : 1 - ‖reversedBesselPoly ℓ (k * (r : ℂ)) - 1‖ ≤ ‖reversedBesselPoly ℓ (k * (r : ℂ))‖ := by
      have := norm_sub_norm_le (1 : ℂ) (reversedBesselPoly ℓ (k * (r : ℂ)))
      rw [norm_one, norm_sub_rev] at this
      linarith
    linarith
  have hexp_ratio : Real.exp (-2 * ‖k‖ * (Λ * R)) * (Real.exp (-k.im * R)) ^ 2 ≤ (Real.exp (-k.im * r)) ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have him_le : k.im ≤ ‖k‖ := (le_abs_self k.im).trans (Complex.abs_im_le_norm k)
    have hdiff : r - R ≤ Λ * R := by linarith [hr.2, hR]
    have hmul : k.im * (r - R) ≤ ‖k‖ * (Λ * R) :=
      mul_le_mul him_le hdiff (by linarith [hr.1]) (norm_nonneg k)
    push_cast
    linarith
  have hpow_eq : (R / r) ^ (2 * ℓ) *
      ((Nat.factorial (2 * ℓ) : ℝ) / (Nat.factorial ℓ : ℝ) / ((2 * ‖k‖ * R) ^ ℓ)) ^ 2 =
      ((Nat.factorial (2 * ℓ) : ℝ) / (Nat.factorial ℓ : ℝ) / ((2 * ‖k‖ * r) ^ ℓ)) ^ 2 := by
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
    simp only [div_pow, mul_pow, ← pow_mul, mul_comm ℓ 2]
    field_simp [hR.ne', hr_pos.ne', hk_pos.ne']
  have hQ_ratio : ((2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R)) ^ 2 *
      ‖reversedBesselPoly ℓ (k * (R : ℂ))‖ ^ 2 ≤ ‖reversedBesselPoly ℓ (k * (r : ℂ))‖ ^ 2 := by
    have h1 : (2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R) * ‖reversedBesselPoly ℓ (k * (R : ℂ))‖ ≤
        2 - Real.exp (‖k‖ * (Λ * R)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hQR_le (by linarith)
    have h2 : (2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R) * ‖reversedBesselPoly ℓ (k * (R : ℂ))‖ ≤
        ‖reversedBesselPoly ℓ (k * (r : ℂ))‖ := h1.trans hQr_ge
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h2 2
  calc Real.exp (-2 * ‖k‖ * (Λ * R)) *
        ((2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R)) ^ 2 *
        (R / r) ^ (2 * ℓ) *
        (Real.exp (-k.im * R) *
          ((Nat.factorial (2 * ℓ) : ℝ) / (Nat.factorial ℓ : ℝ) / (2 * ‖k‖ * R) ^ ℓ) *
          ‖reversedBesselPoly ℓ (k * (R : ℂ))‖) ^ 2
      = (Real.exp (-2 * ‖k‖ * (Λ * R)) * (Real.exp (-k.im * R)) ^ 2) *
        ((R / r) ^ (2 * ℓ) * ((Nat.factorial (2 * ℓ) : ℝ) / (Nat.factorial ℓ : ℝ) / (2 * ‖k‖ * R) ^ ℓ) ^ 2) *
        (((2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R)) ^ 2 * ‖reversedBesselPoly ℓ (k * (R : ℂ))‖ ^ 2) := by
          ring
    _ ≤ (Real.exp (-k.im * r)) ^ 2 *
        ((Nat.factorial (2 * ℓ) : ℝ) / (Nat.factorial ℓ : ℝ) / (2 * ‖k‖ * r) ^ ℓ) ^ 2 *
        ‖reversedBesselPoly ℓ (k * (r : ℂ))‖ ^ 2 := by
          rw [hpow_eq]
          refine mul_le_mul (mul_le_mul_of_nonneg_right hexp_ratio (sq_nonneg _)) hQ_ratio
            (by positivity) (by positivity)
    _ = (Real.exp (-k.im * r) *
          ((Nat.factorial (2 * ℓ) : ℝ) / (Nat.factorial ℓ : ℝ) / (2 * ‖k‖ * r) ^ ℓ) *
          ‖reversedBesselPoly ℓ (k * (r : ℂ))‖) ^ 2 := by ring

/-- **Master small-`z` exterior log-derivative lower bound (Theorem 2.2 Steps 2 & 5):**
Directly from `exact_riccatiH1_exterior_green_identity` (zero axioms!), for any `ℓ ≥ 1`,
`R, μ, ℏ > 0`, `E ∈ ℂ₊` with `k² = (2 μ / ℏ²) E`, `Im k > 0`, and any `Λ > 1` with
`exp(‖k‖ Λ R) < 2`:
`(exteriorLogDeriv ℓ (k R)).im ≥ (2 μ E.im R² / (ℏ² (2ℓ - 1))) * exp(-2 ‖k‖ Λ R) *
  ((2 - exp(‖k‖ Λ R)) / exp(‖k‖ R))² * (1 - Λ^{-(2ℓ - 1)})`. -/
theorem exteriorLogDeriv_im_small_z_lower_bound
    (R μ ℏ Λ : ℝ) (hR : 0 < R) (hμ : 0 < μ) (hℏ : 0 < ℏ) (hΛ : 1 < Λ)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (E k : ℂ) (hγ : 0 < E.im)
    (hk_sq : k ^ 2 = ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) (hk_im : 0 < k.im)
    (hsmall : Real.exp (‖k‖ * (Λ * R)) < 2) :
    (2 * μ * E.im * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) *
      Real.exp (-2 * ‖k‖ * (Λ * R)) *
      ((2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R)) ^ 2 *
      (1 - (Λ : ℝ) ^ (-(2 * (ℓ : ℝ) - 1))) ≤
    (exteriorLogDeriv ℓ (k * (R : ℂ))).im := by
  have ⟨hH_ne, hgreen, _⟩ := exact_riccatiH1_exterior_green_identity R μ ℏ hR hμ hℏ ℓ E k hγ hk_sq hk_im
  rw [hgreen]
  have hH_pos : 0 < ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH_ne)
  -- Integrability of ‖riccatiH1 ℓ (k r)‖² on Ioi R (from exponential decay)
  obtain ⟨C0, _, hC0⟩ := norm_riccatiH1_exp_bound ℓ hR hk_im
  have hk_ne : k ≠ 0 := by intro h; rw [h, Complex.zero_im] at hk_im; exact lt_irrefl _ hk_im
  have hu_cont : ContinuousOn (fun r : ℝ => ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2) (Ici R) := by
    have h1 : ContinuousOn (fun r : ℝ => riccatiH1 ℓ (k * (r : ℂ))) (Ici R) := fun r hr => by
      have hr_pos : 0 < r := lt_of_lt_of_le hR hr
      have hkr_ne : k * (r : ℂ) ≠ 0 := mul_ne_zero hk_ne (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      have hlin : HasDerivAt (fun t : ℝ => k * (t : ℂ)) k r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul k
      exact (((hasDerivAt_riccatiH1 ℓ hkr_ne).hasFDerivAt.restrictScalars ℝ).comp r
        hlin.hasFDerivAt).hasDerivAt.continuousAt.continuousWithinAt
    exact (h1.norm).pow 2
  have hu_L2 : IntegrableOn (fun r : ℝ => ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2) (Ioi R) volume := by
    have hexp_int : IntegrableOn (fun r : ℝ => C0 ^ 2 * Real.exp (-(2 * k.im) * r)) (Ioi R) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -(2 * k.im) < 0) R).const_mul (C0 ^ 2)
    refine Integrable.mono' hexp_int
      ((hu_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC0 r (le_of_lt hr)) 2
    refine h1.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  set M_fac : ℝ := Real.exp (-2 * ‖k‖ * (Λ * R)) *
    ((2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R)) ^ 2
  have hM_nn : 0 ≤ M_fac := by positivity
  have hRL : R < Λ * R := by nlinarith
  have hsub : Ioc R (Λ * R) ⊆ Ioi R := fun _ h => h.1
  -- Evaluate ∫_R^{Λ R} (R / r)^{2ℓ} dr = (R / (2ℓ - 1)) * (1 - Λ^{-(2ℓ-1)})
  have hpow_int : ∫ r in Ioc R (Λ * R), (R / r) ^ (2 * ℓ) =
      (R / (2 * (ℓ : ℝ) - 1)) * (1 - Λ ^ (-(2 * (ℓ : ℝ) - 1))) := by
    rw [← intervalIntegral.integral_of_le hRL.le]
    have heq : ∀ r ∈ uIcc R (Λ * R), (R / r) ^ (2 * ℓ) = R ^ (2 * ℓ) * r ^ (-(2 * (ℓ : ℝ))) := fun r hr => by
      rw [uIcc_of_le hRL.le] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le hR hr.1
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast r (2 * ℓ), ← Real.rpow_neg hr_pos.le]
      push_cast; rfl
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
    have h0_nmem : (0 : ℝ) ∉ uIcc R (Λ * R) := by
      rw [uIcc_of_le hRL.le]; intro h0; linarith [h0.1]
    have hexp_ne : -(2 * (ℓ : ℝ)) ≠ -1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    rw [integral_rpow (Or.inr ⟨hexp_ne, h0_nmem⟩)]
    have h2l_pos : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have hpow_simp : -(2 * (ℓ : ℝ)) + 1 = -(2 * (ℓ : ℝ) - 1) := by ring
    rw [hpow_simp]
    have hRpow : (Λ * R) ^ (-(2 * (ℓ : ℝ) - 1)) = Λ ^ (-(2 * (ℓ : ℝ) - 1)) * R ^ (-(2 * (ℓ : ℝ) - 1)) :=
      Real.mul_rpow (by linarith) hR.le
    rw [hRpow]
    have hR_prod : R ^ (2 * ℓ) * R ^ (-(2 * (ℓ : ℝ) - 1)) = R := by
      rw [← Real.rpow_natCast R (2 * ℓ), ← Real.rpow_add hR]
      push_cast
      have : (2 * (ℓ : ℝ) + -(2 * (ℓ : ℝ) - 1)) = 1 := by ring
      rw [this, Real.rpow_one]
    have hR_ne : (2 * (ℓ : ℝ) - 1) ≠ 0 := h2l_pos.ne'
    calc R ^ (2 * ℓ) * ((Λ ^ (-(2 * (ℓ : ℝ) - 1)) * R ^ (-(2 * (ℓ : ℝ) - 1)) - R ^ (-(2 * (ℓ : ℝ) - 1))) /
          -(2 * (ℓ : ℝ) - 1))
        = (R ^ (2 * ℓ) * R ^ (-(2 * (ℓ : ℝ) - 1))) * (1 - Λ ^ (-(2 * (ℓ : ℝ) - 1))) / (2 * (ℓ : ℝ) - 1) := by
          field_simp [hR_ne]; ring
      _ = (R / (2 * (ℓ : ℝ) - 1)) * (1 - Λ ^ (-(2 * (ℓ : ℝ) - 1))) := by rw [hR_prod]; ring
  have hlower_int : IntegrableOn
      (fun r : ℝ => M_fac * (R / r) ^ (2 * ℓ) * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2)
      (Ioc R (Λ * R)) volume := by
    have hc : ContinuousOn (fun r : ℝ => M_fac * (R / r) ^ (2 * ℓ) * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2)
        (Icc R (Λ * R)) := by
      refine ((continuousOn_const.mul ((continuousOn_const.div continuousOn_id
        fun r (hr : r ∈ Icc R (Λ * R)) => (lt_of_lt_of_le hR hr.1).ne').pow _)).mul continuousOn_const)
    exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_le1 : ∫ r in Ioc R (Λ * R), M_fac * (R / r) ^ (2 * ℓ) * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2 ≤
      ∫ r in Ioc R (Λ * R), ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2 :=
    setIntegral_mono_on hlower_int (hu_L2.mono_set hsub) measurableSet_Ioc fun r hr =>
      riccatiH1_norm_sq_ratio_ge ℓ hR hΛ ⟨hr.1.le, hr.2⟩ hk_im hsmall
  have hint_le2 : ∫ r in Ioc R (Λ * R), ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2 ≤
      ∫ r in Ioi R, ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2 :=
    setIntegral_mono_set hu_L2 (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have hint_eval : ∫ r in Ioc R (Λ * R), M_fac * (R / r) ^ (2 * ℓ) * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2 =
      M_fac * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2 *
        ((R / (2 * (ℓ : ℝ) - 1)) * (1 - Λ ^ (-(2 * (ℓ : ℝ) - 1)))) := by
    have hfun : (fun r : ℝ => M_fac * (R / r) ^ (2 * ℓ) * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2) =
        fun r => (M_fac * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2) * (R / r) ^ (2 * ℓ) := by
      ext r; ring
    rw [hfun, integral_const_mul, hpow_int]
  have hint_comb : M_fac * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2 *
      ((R / (2 * (ℓ : ℝ) - 1)) * (1 - Λ ^ (-(2 * (ℓ : ℝ) - 1)))) ≤
      ∫ r in Ioi R, ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2 := by
    linarith [hint_le1, hint_le2, hint_eval]
  have hpref : 0 ≤ 2 * μ * E.im * R / (ℏ ^ 2 * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2) := by positivity
  calc (2 * μ * E.im * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) *
        Real.exp (-2 * ‖k‖ * (Λ * R)) *
        ((2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R)) ^ 2 *
        (1 - Λ ^ (-(2 * (ℓ : ℝ) - 1)))
      = (2 * μ * E.im * R / (ℏ ^ 2 * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2)) *
        (M_fac * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2 *
          ((R / (2 * (ℓ : ℝ) - 1)) * (1 - Λ ^ (-(2 * (ℓ : ℝ) - 1))))) := by
        dsimp only [M_fac]
        have h2l_ne : (2 * (ℓ : ℝ) - 1) ≠ 0 := by
          have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
          linarith
        field_simp [hℏ.ne', hH_pos.ne', h2l_ne]
    _ ≤ (2 * μ * E.im * R / (ℏ ^ 2 * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2)) *
        (∫ r in Ioi R, ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_comb hpref

/-- Canonical imaginary-axis wavenumber `k(iγ) = √(μγ)/ℏ * (1 + i)` satisfying
`k² = (2μ/ℏ²) (iγ)`, `Im k > 0`, and `‖k‖ = √(2μγ)/ℏ`. -/
lemma imagAxis_k_props {μ ℏ γ : ℝ} (hμ : 0 < μ) (hℏ : 0 < ℏ) (hγ : 0 < γ) :
    let k : ℂ := ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) * (1 + Complex.I)
    k ^ 2 = ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * ((γ : ℂ) * Complex.I) ∧
    0 < k.im ∧
    ‖k‖ = Real.sqrt (2 * μ * γ) / ℏ := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [k]
    rw [mul_pow, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by positivity)]
    have h1I : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by
      ring_nf; simp [Complex.I_sq]
    rw [h1I]; push_cast; ring
  · dsimp only [k]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring_nf; positivity
  · dsimp only [k]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [h1I, div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
    congr 2; ring

/-- **Uniform low-`k_th R` exterior log-derivative lower bound (Theorem 2.2 Step 2):**
For an explicit positive constant `c₀ > 0` independent of `ℓ ≥ 1` and `k_th R ∈ (0, 1/4]`,
taking `γ = kBT` (`‖k(i kBT)‖ R = k_th R ≤ 1/4`) yields
`(exteriorLogDeriv ℓ (k(i kBT) R)).im ≥ c₀ * (k_th R)² / (2ℓ - 1)`. -/
theorem exteriorLogDeriv_im_uniform_low_kthR :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (R μ ℏ kBT : ℝ) (ℓ : ℕ), 0 < R → 0 < μ → 0 < ℏ → 0 < kBT →
        kThermal ℏ μ kBT * R ≤ 1 / 4 → 1 ≤ ℓ →
        let k : ℂ := ((Real.sqrt (μ * kBT) / ℏ : ℝ) : ℂ) * (1 + Complex.I)
        c₀ * (kThermal ℏ μ kBT * R) ^ 2 / (2 * (ℓ : ℝ) - 1) ≤
          (exteriorLogDeriv ℓ (k * (R : ℂ))).im := by
  set c₀ : ℝ := Real.exp (-5 / 8) * ((2 - Real.exp (5 / 16)) / Real.exp (1 / 4)) ^ 2 * (1 / 5)
  have hexp516 : Real.exp (5 / 16) < 2 := by
    have h1 : Real.exp (5 / 16) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
    have h2 : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]
        have : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [this]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    exact h1.trans h2
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨c₀, hc₀_pos, fun R μ ℏ kBT ℓ hR hμ hℏ hkBT hkthR hℓ => ?_⟩
  intro k
  have ⟨hk_sq, hk_im, hk_norm⟩ := imagAxis_k_props hμ hℏ hkBT
  have hkR_eq : ‖k‖ * R = kThermal ℏ μ kBT * R := by
    rw [hk_norm]; unfold kThermal; ring
  have hkR_le : ‖k‖ * R ≤ 1 / 4 := by linarith
  have hkLR_le : ‖k‖ * ((5 / 4 : ℝ) * R) ≤ 5 / 16 := by nlinarith
  have hsmall : Real.exp (‖k‖ * ((5 / 4 : ℝ) * R)) < 2 :=
    (Real.exp_le_exp.mpr hkLR_le).trans_lt hexp516
  have hEim : (((kBT : ℂ) * Complex.I)).im = kBT := by simp
  have hlb := exteriorLogDeriv_im_small_z_lower_bound R μ ℏ (5 / 4) hR hμ hℏ (by norm_num)
    ℓ hℓ ((kBT : ℂ) * Complex.I) k (by simpa [hEim]) hk_sq hk_im hsmall
  rw [hEim] at hlb
  have h2l_ge1 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hpow_le : (5 / 4 : ℝ) ^ (-(2 * (ℓ : ℝ) - 1)) ≤ 4 / 5 := by
    calc (5 / 4 : ℝ) ^ (-(2 * (ℓ : ℝ) - 1))
        ≤ (5 / 4 : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 / 5 := by rw [Real.rpow_neg_one]; norm_num
  have h1sub : (1 / 5 : ℝ) ≤ 1 - (5 / 4 : ℝ) ^ (-(2 * (ℓ : ℝ) - 1)) := by linarith
  have hexp1 : Real.exp (-5 / 8) ≤ Real.exp (-2 * ‖k‖ * ((5 / 4 : ℝ) * R)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hquot : (2 - Real.exp (5 / 16)) / Real.exp (1 / 4) ≤
      (2 - Real.exp (‖k‖ * ((5 / 4 : ℝ) * R))) / Real.exp (‖k‖ * R) := by
    have hnum : 2 - Real.exp (5 / 16) ≤ 2 - Real.exp (‖k‖ * ((5 / 4 : ℝ) * R)) := by
      linarith [Real.exp_le_exp.mpr hkLR_le]
    have hden : Real.exp (‖k‖ * R) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hkR_le
    calc (2 - Real.exp (5 / 16)) / Real.exp (1 / 4)
        ≤ (2 - Real.exp (5 / 16)) / Real.exp (‖k‖ * R) :=
          div_le_div_of_nonneg_left (by linarith) (Real.exp_pos _) hden
      _ ≤ (2 - Real.exp (‖k‖ * ((5 / 4 : ℝ) * R))) / Real.exp (‖k‖ * R) :=
          div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
  have hquot_sq : ((2 - Real.exp (5 / 16)) / Real.exp (1 / 4)) ^ 2 ≤
      ((2 - Real.exp (‖k‖ * ((5 / 4 : ℝ) * R))) / Real.exp (‖k‖ * R)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hquot 2
  have hkth_sq : (kThermal ℏ μ kBT * R) ^ 2 = 2 * μ * kBT * R ^ 2 / ℏ ^ 2 := by
    unfold kThermal
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hmain_le : c₀ * (kThermal ℏ μ kBT * R) ^ 2 / (2 * (ℓ : ℝ) - 1) ≤
      (2 * μ * kBT * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) *
        Real.exp (-2 * ‖k‖ * ((5 / 4 : ℝ) * R)) *
        ((2 - Real.exp (‖k‖ * ((5 / 4 : ℝ) * R))) / Real.exp (‖k‖ * R)) ^ 2 *
        (1 - (5 / 4 : ℝ) ^ (-(2 * (ℓ : ℝ) - 1))) := by
    rw [hkth_sq]
    have hbase : 0 ≤ 2 * μ * kBT * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1)) := by
      have : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by linarith
      positivity
    calc c₀ * (2 * μ * kBT * R ^ 2 / ℏ ^ 2) / (2 * (ℓ : ℝ) - 1)
        = (2 * μ * kBT * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) *
          (Real.exp (-5 / 8) * ((2 - Real.exp (5 / 16)) / Real.exp (1 / 4)) ^ 2 * (1 / 5)) := by
            dsimp only [c₀]; rw [mul_div_assoc, div_div]; ring
      _ ≤ (2 * μ * kBT * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) *
          (Real.exp (-2 * ‖k‖ * ((5 / 4 : ℝ) * R)) *
            ((2 - Real.exp (‖k‖ * ((5 / 4 : ℝ) * R))) / Real.exp (‖k‖ * R)) ^ 2 *
            (1 - (5 / 4 : ℝ) ^ (-(2 * (ℓ : ℝ) - 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hbase
          exact mul_le_mul (mul_le_mul hexp1 hquot_sq (sq_nonneg _) (Real.exp_pos _).le) h1sub
            (by norm_num) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      _ = _ := by ring
  exact hmain_le.trans hlb

/-- **Sharp `γ → 0⁺` exterior log-derivative asymptotic (Theorem 2.2 Step 5):**
For every `ℓ ≥ 1`, `R, μ, ℏ > 0`, and `ε > 0`, eventually as `γ → 0⁺`:
`(1 - ε) * (2 μ γ R² / (ℏ² (2ℓ - 1))) ≤ (exteriorLogDeriv ℓ (k(iγ) R)).im`. -/
theorem exteriorLogDeriv_im_small_gamma_asymp
    (R μ ℏ : ℝ) (hR : 0 < R) (hμ : 0 < μ) (hℏ : 0 < ℏ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ ε > 0, ∀ᶠ γ : ℝ in 𝓝[>] 0,
      let k : ℂ := ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) * (1 + Complex.I)
      (1 - ε) * (2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) ≤
        (exteriorLogDeriv ℓ (k * (R : ℂ))).im := by
  intro ε hε
  -- Define κ(γ) = √(2μγ) R / ℏ → 0⁺, choose Λ(γ) = κ(γ)^{-1/2} → +∞ so κ Λ = √κ → 0⁺!
  set κ : ℝ → ℝ := fun γ => Real.sqrt (2 * μ * γ) / ℏ * R
  have hκ_lim : Tendsto κ (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt κ 0 := by
      unfold κ; fun_prop
    have hval : κ 0 = 0 := by simp [κ]
    exact (h0.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hval])
  have hκ_pos : ∀ᶠ γ : ℝ in 𝓝[>] 0, 0 < κ γ :=
    eventually_nhdsWithin_of_forall fun γ (hγ : 0 < γ) => by unfold κ; positivity
  set g_fac : ℝ → ℝ := fun t =>
    Real.exp (-2 * Real.sqrt t) * ((2 - Real.exp (Real.sqrt t)) / Real.exp t) ^ 2 *
      (1 - t ^ ((2 * (ℓ : ℝ) - 1) / 2))
  have hg_lim : Tendsto g_fac (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-2 * Real.sqrt t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ => Real.exp (-2 * Real.sqrt t)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => ((2 - Real.exp (Real.sqrt t)) / Real.exp t) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ => ((2 - Real.exp (Real.sqrt t)) / Real.exp t) ^ 2) 0 := by
        refine ContinuousAt.pow (ContinuousAt.div ?_ (by fun_prop) (by norm_num)) 2
        fun_prop
      have h0 : ((2 - Real.exp (Real.sqrt 0)) / Real.exp 0) ^ 2 = 1 := by norm_num
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [h0])
    have h3 : Tendsto (fun t : ℝ => 1 - t ^ ((2 * (ℓ : ℝ) - 1) / 2)) (𝓝[>] 0) (𝓝 1) := by
      have hexp_pos : (0 : ℝ) < (2 * (ℓ : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        linarith
      have hrp : Tendsto (fun t : ℝ => t ^ ((2 * (ℓ : ℝ) - 1) / 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hexp_pos.ne'] using
          (Real.continuousAt_rpow_const 0 _ (Or.inr hexp_pos.le)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.sub hrp
    have hmul := (h1.mul h2).mul h3
    rw [one_mul, one_mul] at hmul
    exact hmul.congr fun t => by dsimp only [g_fac]
  have hκ_within : Tendsto κ (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hκ_lim hκ_pos
  have hcomp := hg_lim.comp hκ_within
  have hκ_small : ∀ᶠ γ : ℝ in 𝓝[>] 0, κ γ < 1 / 16 :=
    hκ_lim.eventually (Iio_mem_nhds (by norm_num))
  have hg_ge : ∀ᶠ γ : ℝ in 𝓝[>] 0, 1 - ε < g_fac (κ γ) :=
    hcomp.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hκ_pos, hκ_small, hg_ge] with γ (hγ : 0 < γ) hκp hκs hge
  intro k
  have ⟨hk_sq, hk_im, hk_norm⟩ := imagAxis_k_props hμ hℏ hγ
  have hkR : ‖k‖ * R = κ γ := by rw [hk_norm]
  set Λ : ℝ := (Real.sqrt (κ γ))⁻¹
  have hsqrt_lt : Real.sqrt (κ γ) < 1 / 4 := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
    exact Real.sqrt_lt_sqrt hκp.le hκs
  have hΛ_gt : 1 < Λ := by
    dsimp only [Λ]
    rw [one_lt_inv₀ (Real.sqrt_pos.mpr hκp)]
    linarith
  have hkΛR : ‖k‖ * (Λ * R) = Real.sqrt (κ γ) := by
    calc ‖k‖ * (Λ * R) = (‖k‖ * R) * Λ := by ring
      _ = κ γ * (Real.sqrt (κ γ))⁻¹ := by rw [hkR]
      _ = Real.sqrt (κ γ) := by
          rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hκp).ne', Real.mul_self_sqrt hκp.le]
  have hsmall : Real.exp (‖k‖ * (Λ * R)) < 2 := by
    rw [hkΛR]
    have h1 : Real.exp (Real.sqrt (κ γ)) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]
        have : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [this]; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    exact h1.trans h2
  have hEim : (((γ : ℂ) * Complex.I)).im = γ := by simp
  have hlb := exteriorLogDeriv_im_small_z_lower_bound R μ ℏ Λ hR hμ hℏ hΛ_gt
    ℓ hℓ ((γ : ℂ) * Complex.I) k (by simpa [hEim]) hk_sq hk_im hsmall
  rw [hEim] at hlb
  have hΛpow : Λ ^ (-(2 * (ℓ : ℝ) - 1)) = (κ γ) ^ ((2 * (ℓ : ℝ) - 1) / 2) := by
    dsimp only [Λ]
    rw [Real.inv_rpow (Real.sqrt_pos.mpr hκp).le, Real.rpow_neg (Real.sqrt_pos.mpr hκp).le, inv_inv,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hκp.le]
    congr 1; ring
  have hfac_eq :
      Real.exp (-2 * ‖k‖ * (Λ * R)) *
        ((2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R)) ^ 2 *
        (1 - Λ ^ (-(2 * (ℓ : ℝ) - 1))) = g_fac (κ γ) := by
    have h2mul : -2 * ‖k‖ * (Λ * R) = -2 * (‖k‖ * (Λ * R)) := by ring
    rw [h2mul, hkΛR, hkR, hΛpow]
  have hbase_nn : 0 ≤ 2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1)) := by
    have h2l : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    positivity
  calc (1 - ε) * (2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1)))
      ≤ g_fac (κ γ) * (2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_right hge.le hbase_nn
    _ = (2 * μ * γ * R ^ 2 / (ℏ ^ 2 * (2 * (ℓ : ℝ) - 1))) *
        Real.exp (-2 * ‖k‖ * (Λ * R)) *
        ((2 - Real.exp (‖k‖ * (Λ * R))) / Real.exp (‖k‖ * R)) ^ 2 *
        (1 - Λ ^ (-(2 * (ℓ : ℝ) - 1))) := by rw [← hfac_eq]; ring
    _ ≤ (exteriorLogDeriv ℓ (k * (R : ℂ))).im := hlb

/-! ### 2. Automatic Window Integrability & Zero-Cancellation Power-Law `T → 0⁺` Ceiling (Theorem 3.2(2) Eq. (34)) -/

/-- **Automatic window integrability + finite-window sum rule (eliminates assumed window integrability!):**
From `AEStronglyMeasurable p`, `IntegrableOn (poissonKernel 0 γ E * (p E / T E))`, and
`T E ≤ c_hi * E^{ℓ+1/2}` on `(0, E_cut)`, BOTH `IntegrableOn (p E / E^{ℓ+1/2}) (Ioc 0 E_cut)`
AND the exact finite-window sum rule follow directly! -/
theorem derived_finite_window_integrable_and_bound
    {E_cut γ c_hi B_val : ℝ} (hEc : 0 < E_cut) (hγ : 0 < γ) (hc : 0 < c_hi)
    (ℓ : ℕ) (p T : ℝ → ℝ)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Ioi (0 : ℝ))))
    (hp_nn : ∀ E ∈ Ioi (0 : ℝ), 0 ≤ p E)
    (hT_pos : ∀ E ∈ Ioi (0 : ℝ), 0 < T E)
    (hT_le : ∀ E ∈ Ioo (0 : ℝ) E_cut, T E ≤ c_hi * E ^ ((ℓ : ℝ) + 1 / 2))
    (hint_full : IntegrableOn (fun E => poissonKernel 0 γ E * (p E / T E)) (Ioi 0) volume)
    (hpoisson : (∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (p E / T E)) ≤ B_val) :
    IntegrableOn (fun E => p E / E ^ ((ℓ : ℝ) + 1 / 2)) (Ioc 0 E_cut) volume ∧
    (∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2)) ≤
      Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2) * B_val := by
  have hsub_oo : Ioo (0 : ℝ) E_cut ⊆ Ioi (0 : ℝ) := fun _ h => h.1
  have hmeas_oo : AEStronglyMeasurable (fun E : ℝ => p E / E ^ ((ℓ : ℝ) + 1 / 2))
      (volume.restrict (Ioo 0 E_cut)) := by
    have hp_oo := hp_meas.mono_set hsub_oo
    have hpow_inv_meas : AEStronglyMeasurable (fun E : ℝ => (E ^ ((ℓ : ℝ) + 1 / 2))⁻¹)
        (volume.restrict (Ioo 0 E_cut)) :=
      ((continuousOn_id.rpow_const fun E (hE : E ∈ Ioo (0 : ℝ) E_cut) =>
        Or.inl hE.1.ne').inv₀ fun E hE => (Real.rpow_pos_of_pos hE.1 _).ne').aestronglyMeasurable
        measurableSet_Ioo
    have hdiv_eq : (fun E : ℝ => p E / E ^ ((ℓ : ℝ) + 1 / 2)) =
        fun E : ℝ => p E * (E ^ ((ℓ : ℝ) + 1 / 2))⁻¹ := by ext E; exact div_eq_mul_inv _ _
    rw [hdiv_eq]
    exact hp_oo.mul hpow_inv_meas
  have hint_oo : IntegrableOn (fun E => p E / E ^ ((ℓ : ℝ) + 1 / 2)) (Ioo 0 E_cut) volume := by
    have hdom := (hint_full.mono_set hsub_oo).const_mul (Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2))
    refine hdom.mono' hmeas_oo ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun E hE => ?_
    have hE_pos : 0 < E := hE.1
    have hT_E : 0 < T E := hT_pos E hE_pos
    have hpow_pos : 0 < E ^ ((ℓ : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hE_pos _
    rw [Real.norm_of_nonneg (div_nonneg (hp_nn E hE_pos) hpow_pos.le)]
    have hker_ge : (γ / Real.pi) / (E_cut ^ 2 + γ ^ 2) ≤ poissonKernel 0 γ E := by
      unfold poissonKernel; rw [sub_zero]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hE.1, hE.2])
    have hfactor : 1 ≤ Real.pi * γ * (1 + (E_cut / γ) ^ 2) * poissonKernel 0 γ E := by
      have heq : Real.pi * γ * (1 + (E_cut / γ) ^ 2) * ((γ / Real.pi) / (E_cut ^ 2 + γ ^ 2)) = 1 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hden : E_cut ^ 2 + γ ^ 2 ≠ 0 := by positivity
        field_simp; ring
      calc (1 : ℝ) = Real.pi * γ * (1 + (E_cut / γ) ^ 2) * ((γ / Real.pi) / (E_cut ^ 2 + γ ^ 2)) := heq.symm
        _ ≤ Real.pi * γ * (1 + (E_cut / γ) ^ 2) * poissonKernel 0 γ E :=
            mul_le_mul_of_nonneg_left hker_ge (by positivity)
    have hdiv_le : p E / E ^ ((ℓ : ℝ) + 1 / 2) ≤ c_hi * (p E / T E) := by
      have h1 : T E / (c_hi * E ^ ((ℓ : ℝ) + 1 / 2)) ≤ 1 :=
        (div_le_one (mul_pos hc hpow_pos)).mpr (hT_le E hE)
      calc p E / E ^ ((ℓ : ℝ) + 1 / 2)
          = (T E / (c_hi * E ^ ((ℓ : ℝ) + 1 / 2))) * (c_hi * (p E / T E)) := by
            field_simp [hc.ne', hpow_pos.ne', hT_E.ne']
        _ ≤ 1 * (c_hi * (p E / T E)) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hc.le (div_nonneg (hp_nn E hE_pos) hT_E.le))
        _ = c_hi * (p E / T E) := one_mul _
    calc p E / E ^ ((ℓ : ℝ) + 1 / 2)
        ≤ 1 * (c_hi * (p E / T E)) := by rw [one_mul]; exact hdiv_le
      _ ≤ (Real.pi * γ * (1 + (E_cut / γ) ^ 2) * poissonKernel 0 γ E) * (c_hi * (p E / T E)) :=
          mul_le_mul_of_nonneg_right hfactor (mul_nonneg hc.le (div_nonneg (hp_nn E hE_pos) hT_E.le))
      _ = (Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2)) * (poissonKernel 0 γ E * (p E / T E)) := by ring
  have hint_oc : IntegrableOn (fun E => p E / E ^ ((ℓ : ℝ) + 1 / 2)) (Ioc 0 E_cut) volume :=
    hint_oo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hbd := derived_finite_window_sum_rule hEc hγ hc ℓ p T hp_nn hT_pos hT_le hint_full hint_oo hpoisson
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact ⟨hint_oc, hbd⟩

/-- **Zero-cancellation sharp power-law `T → 0⁺` `T^{ℓ-1}` ceiling (Theorem 3.2(2) Eq. (34)):**
Given ONLY the paper's defining threshold limits
`T(E) / (E / E_s)^{ℓ + 1/2} → c_ℓ` and `(1 - r_c(γ)) / (γ / E_s) → α_ℓ`
(with `c_ℓ > 0, α_ℓ > 0`), for EVERY `ε > 0` there exists `τ₀ > 0` such that for EVERY
`0 < kBT < τ₀ * E_s` and EVERY measurable `p : ℝ → ℝ` (`0 ≤ p ≤ 5` above `E_cut`) obeying the
Carathéodory Poisson sum rule Eq. (28) at `(0, γ)` (`γ = (kBT/E_s)^{1/2} E_s`),
`g (2ℓ + 1) K0Unit * ∫_0^∞ β e^{-β E} p(E) dE ≤
  g (2ℓ + 1) (ℏ R_s / μ) (kBT / E_s)^{ℓ - 1} * ((4 π^{3/2} c_ℓ / α_ℓ) ((ℓ + 1/2)/e)^{ℓ + 1/2} + ε)`!
No cancelling `M_derived`, no assumed window sum rule, no assumed window integrability! -/
theorem powerLaw_sharp_T0_ceiling_from_limits
    (g ℏ R_s μ E_s c_ℓ α_ℓ : ℝ) (ℓ : ℕ)
    (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hRs : 0 < R_s) (hμ : 0 < μ)
    (hEs_eq : E_s = ℏ ^ 2 / (2 * μ * R_s ^ 2))
    (hc : 0 < c_ℓ) (hα : 0 < α_ℓ) (hℓ : 1 ≤ ℓ)
    (T r_c : ℝ → ℝ)
    (hT_pos : ∀ E > 0, 0 < T E)
    (hr_lt : ∀ γ > 0, 0 ≤ r_c γ ∧ r_c γ < 1)
    (hT_lim : Tendsto (fun E : ℝ => T E / (E / E_s) ^ ((ℓ : ℝ) + 1 / 2)) (𝓝[>] 0) (𝓝 c_ℓ))
    (hr_lim : Tendsto (fun γ : ℝ => (1 - r_c γ) / (γ / E_s)) (𝓝[>] 0) (𝓝 α_ℓ)) :
    ∀ ε > 0, ∃ τ₀ > 0, ∀ kBT : ℝ, 0 < kBT → kBT < τ₀ * E_s →
      let τ := kBT / E_s
      let E_cut := τ ^ ((3 : ℝ) / 4) * E_s
      let γ := τ ^ ((1 : ℝ) / 2) * E_s
      ∀ p : ℝ → ℝ,
        AEStronglyMeasurable p (volume.restrict (Ioi (0 : ℝ))) →
        (∀ E > 0, 0 ≤ p E) → (∀ E, E_cut < E → p E ≤ 5) →
        IntegrableOn (fun E => poissonKernel 0 γ E * (p E / T E)) (Ioi 0) volume →
        IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioi 0) volume →
        (∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (p E / T E)) ≤ (1 + r_c γ) / (1 - r_c γ) →
        g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
          (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * p E) ≤
        g * (2 * (ℓ : ℝ) + 1) * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) *
          ((4 * Real.pi ^ ((3 : ℝ) / 2) * c_ℓ / α_ℓ) *
            (((ℓ : ℝ) + 1 / 2) / Real.exp 1) ^ ((ℓ : ℝ) + 1 / 2) + ε) := by
  intro ε hε
  have hEs_pos : 0 < E_s := by rw [hEs_eq]; positivity
  set C_star : ℝ := (4 * Real.pi ^ ((3 : ℝ) / 2) * c_ℓ / α_ℓ) *
    (((ℓ : ℝ) + 1 / 2) / Real.exp 1) ^ ((ℓ : ℝ) + 1 / 2)
  have hC_pos : 0 < C_star := by positivity
  -- Pick η ∈ (0, 1/2) so (1 + η) / (1 - η) * (1 + η) * C_star ≤ C_star + ε / 2
  set η : ℝ := min (1 / 4) (ε / (16 * C_star))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  -- From hT_lim: ∃ E1 > 0, ∀ E ∈ (0, E1), T E ≤ (1 + η) c_ℓ (E/E_s)^{ℓ+1/2}
  obtain ⟨E1, hE1_pos, hE1⟩ := Metric.mem_nhdsWithin_iff.mp
    (hT_lim.eventually (Iio_mem_nhds (show c_ℓ < (1 + η) * c_ℓ by nlinarith)))
  -- From hr_lim: ∃ γ1 > 0, ∀ γ ∈ (0, γ1), (1 - η) α_ℓ ≤ (1 - r_c γ) / (γ / E_s)
  obtain ⟨γ1, hγ1_pos, hγ1⟩ := Metric.mem_nhdsWithin_iff.mp
    (hr_lim.eventually (Ioi_mem_nhds (show (1 - η) * α_ℓ < α_ℓ by nlinarith)))
  -- Tail: 10 √π τ^{1/2 - ℓ} exp(-τ^{-1/4}) → 0 as τ → 0⁺!
  have htail_lim : Tendsto (fun τ : ℝ =>
      10 * Real.sqrt Real.pi * τ ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) * Real.exp (-(τ ^ (-(1 : ℝ) / 4))))
      (𝓝[>] 0) (𝓝 0) := by
    -- Substitute u = τ^{-1/4} → +∞: τ^{1/2 - ℓ} = u^{4ℓ - 2}, and u^{4ℓ-2} e^{-u} → 0!
    have hu_top : Tendsto (fun τ : ℝ => τ ^ (-(1 : ℝ) / 4)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun τ : ℝ => τ ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using
            (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 4) (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) => Real.rpow_pos_of_pos hτ _)
      have h2 := tendsto_inv_nhdsGT_zero.comp h1
      refine h2.congr' (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) => ?_)
      simp only [Function.comp_apply, ← Real.rpow_neg hτ.le]; congr 1; ring
    have hexp_zero : Tendsto (fun u : ℝ => u ^ (4 * ℓ) * Real.exp (-u)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * ℓ)
    have hcomp := (hexp_zero.comp hu_top).const_mul (10 * Real.sqrt Real.pi)
    rw [mul_zero] at hcomp
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) => by positivity) ?_ hcomp
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with τ (hτ : 0 < τ) (hτ1 : τ < 1)
    have hpow_le : τ ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) ≤ (τ ^ (-(1 : ℝ) / 4)) ^ (4 * ℓ) := by
      rw [← Real.rpow_natCast (τ ^ (-(1 : ℝ) / 4)) (4 * ℓ), ← Real.rpow_mul hτ.le]
      refine Real.rpow_le_rpow_of_exponent_ge hτ hτ1.le ?_
      push_cast; ring_nf; linarith
    have hnn : 0 ≤ 10 * Real.sqrt Real.pi * Real.exp (-(τ ^ (-(1 : ℝ) / 4))) := by positivity
    calc 10 * Real.sqrt Real.pi * τ ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) * Real.exp (-(τ ^ (-(1 : ℝ) / 4)))
        = (10 * Real.sqrt Real.pi * Real.exp (-(τ ^ (-(1 : ℝ) / 4)))) * τ ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) := by ring
      _ ≤ (10 * Real.sqrt Real.pi * Real.exp (-(τ ^ (-(1 : ℝ) / 4)))) * (τ ^ (-(1 : ℝ) / 4)) ^ (4 * ℓ) :=
          mul_le_mul_of_nonneg_left hpow_le hnn
      _ = 10 * Real.sqrt Real.pi * ((τ ^ (-(1 : ℝ) / 4)) ^ (4 * ℓ) * Real.exp (-(τ ^ (-(1 : ℝ) / 4)))) := by ring
  obtain ⟨τ_tail, hτ_tail_pos, hτ_tail⟩ := Metric.mem_nhdsWithin_iff.mp
    (htail_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)))
  set τ₀ : ℝ := min (min (min τ_tail (η ^ 2)) ((E1 / E_s) ^ ((4 : ℝ) / 3))) ((γ1 / E_s) ^ 2)
  have hτ₀_pos : 0 < τ₀ := by
    dsimp only [τ₀]
    exact lt_min (lt_min (lt_min hτ_tail_pos (sq_pos_of_pos hη_pos)) (Real.rpow_pos_of_pos (div_pos hE1_pos hEs_pos) _))
      (sq_pos_of_pos (div_pos hγ1_pos hEs_pos))
  refine ⟨τ₀, hτ₀_pos, fun kBT hkBT hkBT_lt => ?_⟩
  intro τ E_cut γ p hp_meas hp_nn hp_tail hint_full hint_th hpoisson
  have hτ_pos : 0 < τ := div_pos hkBT hEs_pos
  have hτ_lt : τ < τ₀ := (div_lt_iff₀ hEs_pos).mpr hkBT_lt
  have hτ_tail' : τ < τ_tail := lt_of_lt_of_le hτ_lt (le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_left _ _))
  have hτ_η2 : τ < η ^ 2 := lt_of_lt_of_le hτ_lt (le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _))
  have hτ_E1 : τ < (E1 / E_s) ^ ((4 : ℝ) / 3) := lt_of_lt_of_le hτ_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hτ_γ1 : τ < (γ1 / E_s) ^ 2 := lt_of_lt_of_le hτ_lt (min_le_right _ _)
  have hEcut_pos : 0 < E_cut := by dsimp only [E_cut]; positivity
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hEcut_lt : E_cut < E1 := by
    dsimp only [E_cut]
    have h1 : τ ^ ((3 : ℝ) / 4) < ((E1 / E_s) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) :=
      Real.rpow_lt_rpow hτ_pos.le hτ_E1 (by norm_num)
    rw [← Real.rpow_mul (div_pos hE1_pos hEs_pos).le] at h1
    norm_num at h1
    exact (lt_div_iff₀ hEs_pos).mp h1
  have hγ_lt : γ < γ1 := by
    dsimp only [γ]
    have h1 : τ ^ ((1 : ℝ) / 2) < ((γ1 / E_s) ^ 2) ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow hτ_pos.le hτ_γ1 (by norm_num)
    rw [← Real.rpow_natCast (γ1 / E_s) 2, ← Real.rpow_mul (div_pos hγ1_pos hEs_pos).le] at h1
    norm_num at h1
    exact (lt_div_iff₀ hEs_pos).mp h1
  have hτ_sqrt_lt : τ ^ ((1 : ℝ) / 2) < η := by
    have h1 : τ ^ ((1 : ℝ) / 2) < (η ^ 2) ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow hτ_pos.le hτ_η2 (by norm_num)
    rw [← Real.rpow_natCast η 2, ← Real.rpow_mul hη_pos.le] at h1
    norm_num at h1; exact h1
  -- Threshold bound on (0, E_cut) with c_hi = (1 + η) c_ℓ / E_s^{ℓ + 1/2}
  set c_hi : ℝ := (1 + η) * c_ℓ / E_s ^ ((ℓ : ℝ) + 1 / 2)
  have hc_hi_pos : 0 < c_hi := by positivity
  have hT_le : ∀ E ∈ Ioo (0 : ℝ) E_cut, T E ≤ c_hi * E ^ ((ℓ : ℝ) + 1 / 2) := fun E hE => by
    have hdist : dist E 0 < E1 := by rw [Real.dist_eq, sub_zero, abs_of_pos hE.1]; exact hE.2.trans hEcut_lt
    have h1 : T E / (E / E_s) ^ ((ℓ : ℝ) + 1 / 2) < (1 + η) * c_ℓ :=
      hE1 ⟨Metric.mem_ball.mpr hdist, hE.1⟩
    have hpow_pos : 0 < (E / E_s) ^ ((ℓ : ℝ) + 1 / 2) := Real.rpow_pos_of_pos (div_pos hE.1 hEs_pos) _
    have h2 : T E ≤ (1 + η) * c_ℓ * (E / E_s) ^ ((ℓ : ℝ) + 1 / 2) :=
      ((div_lt_iff₀ hpow_pos).mp h1).le
    rw [Real.div_rpow hE.1.le hEs_pos.le] at h2
    calc T E ≤ (1 + η) * c_ℓ * (E ^ ((ℓ : ℝ) + 1 / 2) / E_s ^ ((ℓ : ℝ) + 1 / 2)) := h2
      _ = c_hi * E ^ ((ℓ : ℝ) + 1 / 2) := by dsimp only [c_hi]; ring
  -- Causal slope bound at γ: (1 - r_c γ) ≥ (1 - η) α_ℓ (γ / E_s)
  have hrc_lb : (1 - η) * α_ℓ * (γ / E_s) ≤ 1 - r_c γ := by
    have hdist : dist γ 0 < γ1 := by rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]; exact hγ_lt
    have h1 : (1 - η) * α_ℓ < (1 - r_c γ) / (γ / E_s) :=
      hγ1 ⟨Metric.mem_ball.mpr hdist, hγ_pos⟩
    exact ((lt_div_iff₀ (div_pos hγ_pos hEs_pos)).mp h1).le
  -- Derive window integrability & split thermal integral
  have ⟨hint_pow, _⟩ := derived_finite_window_integrable_and_bound hEcut_pos hγ_pos hc_hi_pos ℓ p T
    hp_meas hp_nn hT_pos hT_le hint_full hpoisson
  have hsplit : (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * p E) =
      (∫ E in Ioc (0 : ℝ) E_cut, thermalWeight (kBT⁻¹) E * p E) +
      (∫ E in Ioi E_cut, thermalWeight (kBT⁻¹) E * p E) := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) E_cut ∪ Ioi E_cut := (Ioc_union_Ioi_eq_Ioi hEcut_pos.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) E_cut) (Ioi E_cut) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_th.mono_set (Ioc_subset_Ioi_self)) (hint_th.mono_set (Ioi_subset_Ioi hEcut_pos.le))]
  rw [hsplit]
  have hbase := powerLaw_thermal_ceiling_from_poisson g ℏ R_s μ kBT E_s E_cut γ c_hi
    ((1 + r_c γ) / (1 - r_c γ)) c_ℓ α_ℓ ℓ hg hℏ hRs hμ hkBT hEs_eq hEcut_pos hγ_pos hc_hi_pos
    hc hα hℓ p T hp_nn hp_tail hT_pos hT_le hint_full
    (hint_th.mono_set Ioc_subset_Ioi_self) (hint_th.mono_set (Ioi_subset_Ioi hEcut_pos.le))
    hint_pow hpoisson
  -- Bound M_derived ≤ (1 + η)² / (1 - η) and tail ≤ (ε/2) * scale!
  set W_const : ℝ := (2 * Real.pi * c_ℓ / α_ℓ) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ))
  set M_derived : ℝ := Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2) * ((1 + r_c γ) / (1 - r_c γ)) / W_const
  have hM_le : M_derived ≤ (1 + η) * (1 + η) / (1 - η) := by
    have hEc_γ : (E_cut / γ) ^ 2 = τ ^ ((1 : ℝ) / 2) := by
      dsimp only [E_cut, γ]
      rw [mul_div_mul_right _ _ hEs_pos.ne', ← Real.rpow_sub hτ_pos]
      have h1 : (3 : ℝ) / 4 - (1 : ℝ) / 2 = (1 : ℝ) / 4 := by norm_num
      rw [h1, ← Real.rpow_natCast (τ ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hτ_pos.le]
      norm_num
    have h1plus_r : 1 + r_c γ ≤ 2 := by linarith [(hr_lt γ hγ_pos).2]
    have h1sub_r_pos : 0 < 1 - r_c γ := by linarith [(hr_lt γ hγ_pos).2]
    have h1sub_η_pos : 0 < 1 - η := by linarith
    have hratio : γ * ((1 + r_c γ) / (1 - r_c γ)) ≤ 2 * E_s / ((1 - η) * α_ℓ) := by
      rw [mul_div_assoc', div_le_div_iff₀ h1sub_r_pos (mul_pos h1sub_η_pos hα)]
      calc γ * (1 + r_c γ) * ((1 - η) * α_ℓ)
          ≤ γ * 2 * ((1 - η) * α_ℓ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1plus_r hγ_pos.le) (mul_pos h1sub_η_pos hα).le
        _ = 2 * E_s * ((1 - η) * α_ℓ * (γ / E_s)) := by field_simp [hEs_pos.ne']
        _ ≤ 2 * E_s * (1 - r_c γ) := mul_le_mul_of_nonneg_left hrc_lb (by positivity)
    have hEs_pow : E_s / E_s ^ ((ℓ : ℝ) + 1 / 2) = E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one E_s]
      rw [← Real.rpow_sub hEs_pos]; congr 1; ring
    have hW_pos : 0 < W_const := by dsimp only [W_const]; positivity
    dsimp only [M_derived]
    rw [div_le_iff₀ hW_pos]
    calc Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2) * ((1 + r_c γ) / (1 - r_c γ))
        = Real.pi * c_hi * (1 + (E_cut / γ) ^ 2) * (γ * ((1 + r_c γ) / (1 - r_c γ))) := by ring
      _ ≤ Real.pi * c_hi * (1 + η) * (2 * E_s / ((1 - η) * α_ℓ)) := by
          refine mul_le_mul ?_ hratio
            (mul_nonneg hγ_pos.le (div_nonneg (by linarith [(hr_lt γ hγ_pos).1]) h1sub_r_pos.le))
            (by positivity)
          rw [hEc_γ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + η) * (1 + η) / (1 - η) * ((2 * Real.pi * c_ℓ / α_ℓ) * (E_s / E_s ^ ((ℓ : ℝ) + 1 / 2))) := by
          dsimp only [c_hi]
          field_simp [hα.ne', h1sub_η_pos.ne', (Real.rpow_pos_of_pos hEs_pos _).ne']
      _ = (1 + η) * (1 + η) / (1 - η) * W_const := by rw [hEs_pow]
  have hM_C : M_derived * C_star ≤ C_star + ε / 2 := by
    have hfrac : (1 + η) * (1 + η) / (1 - η) ≤ 1 + 5 * η := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - η)]
      nlinarith [sq_nonneg η, hη_le]
    have h5η : 5 * η * C_star ≤ ε / 2 := by
      have h1 : η ≤ ε / (16 * C_star) := min_le_right _ _
      calc 5 * η * C_star ≤ 5 * (ε / (16 * C_star)) * C_star := by gcongr
        _ = 5 * ε / 16 := by field_simp [hC_pos.ne']
        _ ≤ ε / 2 := by linarith
    have hMC1 : M_derived * C_star ≤ (1 + 5 * η) * C_star :=
      mul_le_mul_of_nonneg_right (hM_le.trans hfrac) hC_pos.le
    nlinarith
  -- Tail term conversion: K0Unit ℏ μ kBT = (2 √π / √τ) (ℏ R_s / μ)
  have hK0_eq : K0Unit ℏ μ kBT = (2 * Real.sqrt Real.pi * τ ^ (-(1 : ℝ) / 2)) * (ℏ * R_s / μ) := by
    unfold K0Unit
    have hτ_eq : τ = 2 * μ * kBT * R_s ^ 2 / ℏ ^ 2 := by
      dsimp only [τ]; rw [hEs_eq]; field_simp [hℏ.ne', hμ.ne', hRs.ne']
    have hτ_sqrt : τ ^ (-(1 : ℝ) / 2) = ℏ / (Real.sqrt (2 * μ * kBT) * R_s) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hτ_pos.le, ← Real.sqrt_eq_rpow,
          hτ_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hRs.le, Real.sqrt_sq hℏ.le, inv_div]
    rw [hτ_sqrt]
    have hsq1 : Real.sqrt (2 * Real.pi / (μ * kBT)) =
        Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt (μ * kBT) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
    have hsq3 : Real.sqrt (2 * μ * kBT) = Real.sqrt 2 * Real.sqrt (μ * kBT) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [hsq1, hsq3]
    have h2sq : (Real.sqrt 2) * (Real.sqrt 2) = 2 := Real.mul_self_sqrt (by norm_num)
    have hne1 : Real.sqrt 2 ≠ 0 := by positivity
    have hne2 : Real.sqrt (μ * kBT) ≠ 0 := by positivity
    have hdiv2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hne1]; exact h2sq.symm
    calc ℏ ^ 2 / μ * (Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt (μ * kBT))
        = (2 / Real.sqrt 2) * Real.sqrt Real.pi * (ℏ / (Real.sqrt (μ * kBT) * R_s)) * (ℏ * R_s / μ) := by
            rw [hdiv2]; field_simp [hℏ.ne', hμ.ne', hRs.ne', hne2]
      _ = (2 * Real.sqrt Real.pi * (ℏ / (Real.sqrt 2 * Real.sqrt (μ * kBT) * R_s))) * (ℏ * R_s / μ) := by
            field_simp [hne1, hne2, hRs.ne', hμ.ne']
  have htail_exp : -(kBT⁻¹) * E_cut = -(τ ^ (-(1 : ℝ) / 4)) := by
    dsimp only [E_cut, τ]
    have h1 : kBT⁻¹ * (kBT / E_s) ^ ((3 : ℝ) / 4) * E_s = (kBT / E_s) ^ (-(1 : ℝ) / 4) := by
      have hinv : kBT⁻¹ * E_s = (kBT / E_s) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, inv_div]; ring
      calc kBT⁻¹ * (kBT / E_s) ^ ((3 : ℝ) / 4) * E_s
          = (kBT⁻¹ * E_s) * (kBT / E_s) ^ ((3 : ℝ) / 4) := by ring
        _ = (kBT / E_s) ^ (-1 : ℝ) * (kBT / E_s) ^ ((3 : ℝ) / 4) := by rw [hinv]
        _ = (kBT / E_s) ^ (-1 + (3 : ℝ) / 4) := (Real.rpow_add (div_pos hkBT hEs_pos) _ _).symm
        _ = (kBT / E_s) ^ (-(1 : ℝ) / 4) := by congr 1; norm_num
    linarith
  have htail_small : 10 * Real.sqrt Real.pi * τ ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) *
      Real.exp (-(τ ^ (-(1 : ℝ) / 4))) < ε / 2 := by
    have hdist : dist τ 0 < τ_tail := by rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; exact hτ_tail'
    exact hτ_tail ⟨Metric.mem_ball.mpr hdist, hτ_pos⟩
  have htail_eq : K0Unit ℏ μ kBT * (5 * Real.exp (-(kBT⁻¹) * E_cut)) =
      (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) *
        (10 * Real.sqrt Real.pi * τ ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) * Real.exp (-(τ ^ (-(1 : ℝ) / 4)))) := by
    rw [hK0_eq, htail_exp]
    have hpow : τ ^ ((ℓ : ℝ) - 1) * τ ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) = τ ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add hτ_pos]; congr 1; ring
    calc (2 * Real.sqrt Real.pi * τ ^ (-(1 : ℝ) / 2)) * (ℏ * R_s / μ) *
          (5 * Real.exp (-(τ ^ (-(1 : ℝ) / 4))))
        = (ℏ * R_s / μ) * (τ ^ (-(1 : ℝ) / 2)) *
          (10 * Real.sqrt Real.pi * Real.exp (-(τ ^ (-(1 : ℝ) / 4)))) := by ring
      _ = (ℏ * R_s / μ) * (τ ^ ((ℓ : ℝ) - 1) * τ ^ ((1 : ℝ) / 2 - (ℓ : ℝ))) *
          (10 * Real.sqrt Real.pi * Real.exp (-(τ ^ (-(1 : ℝ) / 4)))) := by rw [hpow]
      _ = _ := by ring
  have hpref_nn : 0 ≤ g * (2 * (ℓ : ℝ) + 1) * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) := by positivity
  calc g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
        ((∫ E in Ioc (0 : ℝ) E_cut, thermalWeight (kBT⁻¹) E * p E) +
         (∫ E in Ioi E_cut, thermalWeight (kBT⁻¹) E * p E))
      ≤ g * (2 * (ℓ : ℝ) + 1) * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) * (M_derived * C_star) +
        g * (2 * (ℓ : ℝ) + 1) * (K0Unit ℏ μ kBT * (5 * Real.exp (-(kBT⁻¹) * E_cut))) := by
        simpa only [C_star, M_derived, W_const, mul_assoc] using hbase
    _ = g * (2 * (ℓ : ℝ) + 1) * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) *
          (M_derived * C_star +
            10 * Real.sqrt Real.pi * τ ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) * Real.exp (-(τ ^ (-(1 : ℝ) / 4)))) := by
        rw [htail_eq]; ring
    _ ≤ g * (2 * (ℓ : ℝ) + 1) * (ℏ * R_s / μ) * τ ^ ((ℓ : ℝ) - 1) * (C_star + ε) := by
        refine mul_le_mul_of_nonneg_left ?_ hpref_nn
        linarith [hM_C, htail_small]

/-! ### 3. Weyl Limit-Circle Non-Squared Modulus Rate, Infinite-`ℓ` Monochromatic CS, A.E. Minkowski, and Exact-Phase Huygens -/

/-- **Non-squared Weyl limit-circle modulus rate (Theorem 3.1(4) Eq. (29)):**
Upgrades `|‖ρ R₀‖² - ‖ρ_lim‖²|` directly to `|‖ρ R₀‖ - ‖ρ_lim‖|` whenever `ρ_lim ≠ 0`. -/
theorem weyl_limit_circle_norm_rate_of_sq {r r_lim B : ℝ}
    (hr : 0 ≤ r) (hrl : 0 < r_lim) (hsq : |r ^ 2 - r_lim ^ 2| ≤ B) :
    |r - r_lim| ≤ B / r_lim := by
  have hsum : r_lim ≤ r + r_lim := by linarith
  have hsum_pos : 0 < r + r_lim := by linarith
  have hfac : |r - r_lim| * (r + r_lim) = |r ^ 2 - r_lim ^ 2| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    congr 1; ring
  calc |r - r_lim| = |r ^ 2 - r_lim ^ 2| / (r + r_lim) := by
        rw [eq_div_iff hsum_pos.ne', hfac]
    _ ≤ B / (r + r_lim) := div_le_div_of_nonneg_right hsq hsum_pos.le
    _ ≤ B / r_lim := div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hsq) hrl hsum

/-- **Infinite-`ℓ` monochromatic Cauchy--Schwarz (Theorem 4.1(3) Eq. (39)):**
For any positive-semidefinite infinite Hermitian operator matrix `M : ℕ → ℕ → ℂ`
(every finite principal submatrix `Fin N` is PSD) whose diagonal obeys
`Summable (fun ℓ => √(2ℓ + 1) * √((M ℓ ℓ).re))`, the double series
`∑' (p : ℕ × ℕ), star (v p.1) * M p.1 p.2 * v p.2` is absolutely summable and satisfies
`(∑' (p : ℕ × ℕ), star (v p.1) * M p.1 p.2 * v p.2).re ≤ (∑' ℓ, √(2ℓ + 1) * √((M ℓ ℓ).re))²`! -/
theorem coherent_monochromatic_infinite_cauchy_schwarz
    (M : ℕ → ℕ → ℂ)
    (hPSD : ∀ N : ℕ, (Matrix.of (fun i j : Fin N => M i.1 j.1)).PosSemidef)
    (hsum : Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (M ℓ ℓ).re)) :
    let v : ℕ → ℂ := fun ℓ => Complex.I ^ ℓ * (Real.sqrt (2 * (ℓ : ℝ) + 1) : ℂ)
    Summable (fun p : ℕ × ℕ => star (v p.1) * M p.1 p.2 * v p.2) ∧
    (∑' p : ℕ × ℕ, star (v p.1) * M p.1 p.2 * v p.2).re ≤
      (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (M ℓ ℓ).re) ^ 2 := by
  intro v
  set a : ℕ → ℝ := fun ℓ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (M ℓ ℓ).re
  have ha_nn : ∀ ℓ, 0 ≤ a ℓ := fun ℓ => by dsimp only [a]; positivity
  -- From finite PSD submatrices: 0 ≤ (M ℓ ℓ).re and ‖M i j‖ ≤ √(M i i).re * √(M j j).re
  have hdiag_nn : ∀ ℓ : ℕ, 0 ≤ (M ℓ ℓ).re := fun ℓ => by
    have hM := hPSD (ℓ + 1)
    let i : Fin (ℓ + 1) := ⟨ℓ, Nat.lt_succ_self ℓ⟩
    have h := (posSemidef_iff_re_nonneg.mp hM).2 (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply, i] using h
  have hoff : ∀ i j : ℕ, ‖M i j‖ ≤ Real.sqrt (M i i).re * Real.sqrt (M j j).re := fun i j => by
    set N := max i j + 1
    set MN : Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun a b : Fin N => M a.1 b.1)
    have hM : MN.PosSemidef := hPSD N
    let fi : Fin N := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    let fj : Fin N := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
    have hquad : ∀ (α β : ℂ),
        0 ≤ ‖α‖ ^ 2 * (M i i).re + ‖β‖ ^ 2 * (M j j).re +
          2 * (starRingEnd ℂ α * β * M i j).re := by
      intro α β
      set w : Fin N → ℂ := α • Pi.single fi 1 + β • Pi.single fj 1
      have h0 := (posSemidef_iff_re_nonneg.mp hM).2 w
      have hHerm : M j i = starRingEnd ℂ (M i j) := by
        have := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => X fj fi) hM.isHermitian.eq
        simpa [MN, Matrix.conjTranspose_apply, Complex.star_def, fi, fj] using this.symm
      have hdot_xy : ∀ x y : Fin N,
          star (Pi.single x (1 : ℂ) : Fin N → ℂ) ⬝ᵥ MN *ᵥ (Pi.single y 1) = MN x y := fun x y => by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hexp : star w ⬝ᵥ MN *ᵥ w =
          (star α * α) * M i i + (star β * β) * M j j +
          (star α * β) * M i j + (star β * α) * M j i := by
        have h1 : star w = star α • star (Pi.single fi (1 : ℂ) : Fin N → ℂ) +
            star β • star (Pi.single fj (1 : ℂ) : Fin N → ℂ) := by
          dsimp only [w]; rw [star_add, star_smul, star_smul]
        have h2 : MN *ᵥ w = α • (MN *ᵥ Pi.single fi (1 : ℂ)) + β • (MN *ᵥ Pi.single fj (1 : ℂ)) := by
          dsimp only [w]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        rw [h1, h2, add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
            dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
            hdot_xy fi fi, hdot_xy fi fj, hdot_xy fj fi, hdot_xy fj fj]
        simp only [MN, Matrix.of_apply, fi, fj, smul_eq_mul]; ring
      rw [hexp, hHerm] at h0
      have haa : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hbb : star β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hconj_pair : (star β * α * starRingEnd ℂ (M i j)).re = (starRingEnd ℂ α * β * M i j).re := by
        have : star β * α * starRingEnd ℂ (M i j) = starRingEnd ℂ (starRingEnd ℂ α * β * M i j) := by
          simp [mul_comm, mul_left_comm]
        rw [this, Complex.conj_re]
      rw [haa, hbb, Complex.add_re, Complex.add_re, Complex.add_re, hconj_pair] at h0
      have hre1 : (((‖α‖ ^ 2 : ℝ) : ℂ) * M i i).re = ‖α‖ ^ 2 * (M i i).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hre2 : (((‖β‖ ^ 2 : ℝ) : ℂ) * M j j).re = ‖β‖ ^ 2 * (M j j).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre1, hre2] at h0
      have hst : star α = starRingEnd ℂ α := rfl
      rw [hst] at h0
      linarith
    by_cases hij : M i j = 0
    · rw [hij, norm_zero]; positivity
    · have hquad_t : ∀ t : ℝ, 0 ≤ (M i i).re * t ^ 2 - 2 * ‖M i j‖ * t + (M j j).re := fun t => by
        set u : ℂ := M i j / (‖M i j‖ : ℂ)
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (norm_pos_iff.mpr hij), div_self (norm_pos_iff.mpr hij).ne']
        have h1 := hquad ((t : ℂ) * u) (-1)
        have hnorm1 : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 := by
          rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hnorm2 : ‖(-1 : ℂ)‖ ^ 2 = 1 := by simp
        have hcross : (starRingEnd ℂ ((t : ℂ) * u) * (-1) * M i j).re = -(t * ‖M i j‖) := by
          have hmul : starRingEnd ℂ ((t : ℂ) * u) * (-1) * M i j = -((t : ℂ) * (‖M i j‖ : ℂ)) := by
            dsimp only [u]
            rw [map_mul, Complex.conj_ofReal, map_div₀, Complex.conj_ofReal]
            have hconj : starRingEnd ℂ (M i j) * M i j = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have hne : (‖M i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hij).ne'
            calc (t : ℂ) * (starRingEnd ℂ (M i j) / (‖M i j‖ : ℂ)) * -1 * M i j
                = -(t : ℂ) * ((starRingEnd ℂ (M i j) * M i j) / (‖M i j‖ : ℂ)) := by ring
              _ = -(t : ℂ) * (((‖M i j‖ ^ 2 : ℝ) : ℂ) / (‖M i j‖ : ℂ)) := by rw [hconj]
              _ = -((t : ℂ) * (‖M i j‖ : ℂ)) := by push_cast; field_simp [hne]
          rw [hmul, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
        rw [hnorm1, hnorm2, one_mul, hcross] at h1
        linarith
      have hsq : ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
        by_cases h0 : (M i i).re = 0
        · have h1 := hquad_t (‖M i j‖⁻¹ * ((M j j).re + 1))
          rw [h0, zero_mul, zero_sub] at h1
          have hmul : 2 * ‖M i j‖ * (‖M i j‖⁻¹ * ((M j j).re + 1)) = 2 * ((M j j).re + 1) := by
            field_simp [(norm_pos_iff.mpr hij).ne']
          linarith [hdiag_nn j]
        · have hpos : 0 < (M i i).re := lt_of_le_of_ne (hdiag_nn i) (Ne.symm h0)
          have h1 := hquad_t (‖M i j‖ / (M i i).re)
          have hsimp : (M i i).re * (‖M i j‖ / (M i i).re) ^ 2 - 2 * ‖M i j‖ * (‖M i j‖ / (M i i).re) + (M j j).re =
              ((M i i).re * (M j j).re - ‖M i j‖ ^ 2) / (M i i).re := by
            field_simp [hpos.ne']; ring
          rw [hsimp, div_nonneg_iff] at h1
          rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      rw [← Real.sqrt_mul (hdiag_nn i)]
      exact Real.le_sqrt_of_sq_le hsq
  have hv_norm : ∀ ℓ : ℕ, ‖v ℓ‖ = Real.sqrt (2 * (ℓ : ℝ) + 1) := fun ℓ => by
    dsimp only [v]
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
  have hterm_le : ∀ p : ℕ × ℕ, ‖star (v p.1) * M p.1 p.2 * v p.2‖ ≤ a p.1 * a p.2 := fun p => by
    rw [norm_mul, norm_mul, norm_star, hv_norm, hv_norm]
    have h1 := hoff p.1 p.2
    calc Real.sqrt (2 * (p.1 : ℝ) + 1) * ‖M p.1 p.2‖ * Real.sqrt (2 * (p.2 : ℝ) + 1)
        ≤ Real.sqrt (2 * (p.1 : ℝ) + 1) * (Real.sqrt (M p.1 p.1).re * Real.sqrt (M p.2 p.2).re) *
          Real.sqrt (2 * (p.2 : ℝ) + 1) := by gcongr
      _ = a p.1 * a p.2 := by dsimp only [a]; ring
  have hprod_sum : Summable (fun p : ℕ × ℕ => a p.1 * a p.2) :=
    hsum.mul_of_nonneg hsum ha_nn ha_nn
  have hnorm_sum : Summable (fun p : ℕ × ℕ => ‖star (v p.1) * M p.1 p.2 * v p.2‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hprod_sum
  have hsum_c : Summable (fun p : ℕ × ℕ => star (v p.1) * M p.1 p.2 * v p.2) := hnorm_sum.of_norm
  refine ⟨hsum_c, ?_⟩
  have hre_le : (∑' p : ℕ × ℕ, star (v p.1) * M p.1 p.2 * v p.2).re ≤
      ∑' p : ℕ × ℕ, a p.1 * a p.2 := by
    have hmap := Complex.reCLM.map_tsum hsum_c
    change (Complex.reCLM (∑' p : ℕ × ℕ, star (v p.1) * M p.1 p.2 * v p.2)) ≤ _
    rw [hmap]
    exact (Complex.reCLM.summable hsum_c).tsum_le_tsum
      (fun p => (Complex.re_le_norm _).trans (hterm_le p)) hprod_sum
  have hprod_eq : ∑' p : ℕ × ℕ, a p.1 * a p.2 = (∑' ℓ : ℕ, a ℓ) ^ 2 := by
    rw [sq, Summable.tsum_mul_tsum hsum hsum hprod_sum]
  rwa [hprod_eq] at hre_le

/-- **A.E.-summable infinite-`ℓ` coherent thermal `L²` Minkowski ceiling (Theorem 4.1(3) Eq. (40)):**
Eliminates BOTH the assumed pointwise summability (`∀ E > 0, Summable ...`) AND assumed
`IntegrableOn (thermalWeight β E * Q E)`! Proves a.e. summability directly from
`Summable (fun ℓ => √(2ℓ+1) √(I_max ℓ))` via Monotone Convergence (`lintegral_iSup'`), and
deduces `IntegrableOn` and the exact Eq. (40) thermal ceiling for any measurable `0 ≤ Q`! -/
theorem coherent_infinite_l_thermal_minkowski_ae
    {β : ℝ} (hβ : 0 < β)
    (m : ℕ → ℝ → ℝ) (I_max : ℕ → ℝ) (Q : ℝ → ℝ)
    (hm_nn : ∀ ℓ E, 0 < E → 0 ≤ m ℓ E)
    (hm_meas : ∀ ℓ, AEStronglyMeasurable (m ℓ) (volume.restrict (Ioi (0 : ℝ))))
    (hI_nn : ∀ ℓ, 0 ≤ I_max ℓ)
    (hm_int : ∀ ℓ, IntegrableOn (fun E => thermalWeight β E * m ℓ E) (Ioi 0) volume)
    (hm_le : ∀ ℓ, (∫ E in Ioi (0 : ℝ), thermalWeight β E * m ℓ E) ≤ I_max ℓ)
    (hsum_I : Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)))
    (hQ_meas : AEStronglyMeasurable Q (volume.restrict (Ioi (0 : ℝ))))
    (hQ_nn : ∀ E > 0, 0 ≤ Q E)
    (hQ_mono : ∀ E > 0, Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) →
      Q E ≤ (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) :
    (∀ᵐ E ∂(volume.restrict (Ioi (0 : ℝ))),
      Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E))) ∧
    IntegrableOn (fun E => thermalWeight β E *
      (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) (Ioi 0) volume ∧
    IntegrableOn (fun E => thermalWeight β E * Q E) (Ioi 0) volume ∧
    (∫ E in Ioi (0 : ℝ), thermalWeight β E *
      (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) ≤
      (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 ∧
    (∫ E in Ioi (0 : ℝ), thermalWeight β E * Q E) ≤
      (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 := by
  set ν := volume.restrict (Ioi (0 : ℝ))
  have hw_cont : Continuous (thermalWeight β) := by unfold thermalWeight; fun_prop
  have hw_pos : ∀ E, 0 < thermalWeight β E := fun E => by unfold thermalWeight; positivity
  have hw_nn : ∀ E, 0 ≤ thermalWeight β E := fun E => (hw_pos E).le
  -- Cross-term integrability via AM-GM
  have hm_cross_int : ∀ i j : ℕ, IntegrableOn
      (fun E => thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) (Ioi 0) volume := by
    intro i j
    have hdom : IntegrableOn (fun E => (thermalWeight β E * m i E + thermalWeight β E * m j E) / 2)
        (Ioi 0) volume := ((hm_int i).add (hm_int j)).div_const 2
    have hmeas : AEStronglyMeasurable
        (fun E => thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) ν :=
      hw_cont.aestronglyMeasurable.mul
        ((Real.continuous_sqrt.comp_aestronglyMeasurable (hm_meas i)).mul
         (Real.continuous_sqrt.comp_aestronglyMeasurable (hm_meas j)))
    refine hdom.mono' hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn E) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
    have h1 : Real.sqrt (m i E) ^ 2 = m i E := Real.sq_sqrt (hm_nn i E hE)
    have h2 : Real.sqrt (m j E) ^ 2 = m j E := Real.sq_sqrt (hm_nn j E hE)
    have hamgm : Real.sqrt (m i E) * Real.sqrt (m j E) ≤ (m i E + m j E) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt (m i E) - Real.sqrt (m j E))]
    linarith [mul_le_mul_of_nonneg_left hamgm (hw_nn E)]
  set S_N : ℕ → ℝ → ℝ := fun N E =>
    thermalWeight β E * (∑ ℓ ∈ Finset.range N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2
  set R_inf : ℝ := (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2
  have hS_N_nn : ∀ N E, 0 ≤ S_N N E := fun N E => mul_nonneg (hw_nn E) (sq_nonneg _)
  have hS_N_int : ∀ N : ℕ, IntegrableOn (S_N N) (Ioi 0) volume := fun N => by
    have hexp : S_N N = fun E => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
          (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) := by
      ext E; dsimp only [S_N]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    have hsum_int : ∀ (t : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ x ∈ t, IntegrableOn (f x) (Ioi 0) volume) →
        IntegrableOn (fun E => ∑ x ∈ t, f x E) (Ioi 0) volume := by
      classical
      intro t f hf
      induction t using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine hsum_int (Finset.range N) _ fun i _ =>
      hsum_int (Finset.range N) _ fun j _ => (hm_cross_int i j).const_mul _
  have hS_N_bound : ∀ N : ℕ, ∫ E in Ioi (0 : ℝ), S_N N E ≤ R_inf := fun N => by
    have hfin := coherent_thermal_minkowski (N := N) β hβ
      (fun ℓ : Fin N => m ℓ) (fun ℓ : Fin N => I_max ℓ)
      (fun ℓ E hE => hm_nn ℓ E hE) (fun ℓ => hI_nn ℓ)
      (fun ℓ => hm_int ℓ) (fun i j => hm_cross_int i j) (fun ℓ => hm_le ℓ)
    have hsum_eq1 : ∀ E, (∑ ℓ : Fin N, Real.sqrt (2 * ((ℓ : ℕ) : ℝ) + 1) * Real.sqrt (m ℓ E)) =
        ∑ ℓ ∈ Finset.range N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E) := fun E =>
      Fin.sum_univ_eq_sum_range (fun ℓ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) N
    have hsum_eq2 : (∑ ℓ : Fin N, Real.sqrt (2 * ((ℓ : ℕ) : ℝ) + 1) * Real.sqrt (I_max ℓ)) =
        ∑ ℓ ∈ Finset.range N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ) :=
      Fin.sum_univ_eq_sum_range (fun ℓ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) N
    have hpart_le := hsum_I.sum_le_tsum (Finset.range N) fun ℓ _ => by positivity
    calc ∫ E in Ioi (0 : ℝ), S_N N E
        = ∫ E in Ioi (0 : ℝ), thermalWeight β E *
            (∑ ℓ : Fin N, Real.sqrt (2 * ((ℓ : ℕ) : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2 := by
            congr 1; ext E; dsimp only [S_N]; rw [← hsum_eq1]
      _ ≤ (∑ ℓ : Fin N, Real.sqrt (2 * ((ℓ : ℕ) : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 := hfin
      _ = (∑ ℓ ∈ Finset.range N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 := by rw [hsum_eq2]
      _ ≤ R_inf := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hpart_le 2
  have hS_N_mono : ∀ E, Monotone (fun N => ENNReal.ofReal (S_N N E)) := fun E N₁ N₂ hN => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hw_nn E))
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ => by positivity) 2
  -- Monotone convergence on ⨆ N, ENNReal.ofReal (S_N N E) gives finite lintegral!
  set G_enn : ℝ → ENNReal := fun E => ⨆ N : ℕ, ENNReal.ofReal (S_N N E)
  have hlint_G : ∫⁻ E, G_enn E ∂ν ≤ ENNReal.ofReal R_inf := by
    have heq : ∫⁻ E, G_enn E ∂ν = ⨆ N : ℕ, ∫⁻ E, ENNReal.ofReal (S_N N E) ∂ν :=
      lintegral_iSup'
        (fun N => ENNReal.measurable_ofReal.comp_aemeasurable (hS_N_int N).aestronglyMeasurable.aemeasurable)
        (ae_of_all _ fun E => hS_N_mono E)
    rw [heq]
    refine iSup_le fun N => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hS_N_int N) (ae_of_all _ (hS_N_nn N))]
    exact ENNReal.ofReal_le_ofReal (hS_N_bound N)
  have hG_fin : ∀ᵐ E ∂ν, G_enn E < ⊤ :=
    ae_lt_top' (AEMeasurable.iSup fun N =>
      ENNReal.measurable_ofReal.comp_aemeasurable (hS_N_int N).aestronglyMeasurable.aemeasurable)
      (lt_of_le_of_lt hlint_G ENNReal.ofReal_lt_top).ne
  -- Deduce a.e. summability of ℓ ↦ √(2ℓ+1) √(m ℓ E)!
  have hae_sum : ∀ᵐ E ∂ν, Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) := by
    filter_upwards [hG_fin] with E hfin
    refine summable_of_sum_range_le (c := Real.sqrt ((G_enn E).toReal / thermalWeight β E))
      (fun ℓ => by positivity) fun N => ?_
    have hle_enn : ENNReal.ofReal (S_N N E) ≤ G_enn E := le_iSup (fun n => ENNReal.ofReal (S_N n E)) N
    have hle_real : S_N N E ≤ (G_enn E).toReal := by
      have := ENNReal.toReal_mono hfin.ne hle_enn
      rwa [ENNReal.toReal_ofReal (hS_N_nn N E)] at this
    have hsq_le : (∑ ℓ ∈ Finset.range N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2 ≤
        (G_enn E).toReal / thermalWeight β E := by
      rw [le_div_iff₀ (hw_pos E)]; linarith [hle_real]
    exact Real.le_sqrt_of_sq_le hsq_le
  set S_inf : ℝ → ℝ := fun E =>
    thermalWeight β E * (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2
  have hS_inf_nn : ∀ E, 0 ≤ S_inf E := fun E => mul_nonneg (hw_nn E) (sq_nonneg _)
  have hae_tendsto : ∀ᵐ E ∂ν, Tendsto (fun N => S_N N E) atTop (𝓝 (S_inf E)) := by
    filter_upwards [hae_sum] with E hsum_E
    exact ((hsum_E.hasSum.tendsto_sum_nat).pow 2).const_mul (thermalWeight β E)
  have hS_inf_meas : AEStronglyMeasurable S_inf ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hS_N_int N).aestronglyMeasurable) hae_tendsto
  have hae_eq_G : ∀ᵐ E ∂ν, ENNReal.ofReal (S_inf E) = G_enn E := by
    filter_upwards [hae_tendsto] with E ht
    have h1 : Tendsto (fun N => ENNReal.ofReal (S_N N E)) atTop (𝓝 (ENNReal.ofReal (S_inf E))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    exact (tendsto_nhds_unique (tendsto_atTop_iSup (hS_N_mono E)) h1).symm
  have hlint_Sinf : ∫⁻ E, ENNReal.ofReal (S_inf E) ∂ν ≤ ENNReal.ofReal R_inf := by
    rw [lintegral_congr_ae hae_eq_G]; exact hlint_G
  have hS_inf_int : IntegrableOn S_inf (Ioi 0) volume := by
    refine ⟨hS_inf_meas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ E, ‖S_inf E‖ₑ ∂ν = ∫⁻ E, ENNReal.ofReal (S_inf E) ∂ν :=
      lintegral_congr fun E => Real.eNorm_eq_ofReal (hS_inf_nn E)
    rw [heq]; exact lt_of_le_of_lt hlint_Sinf ENNReal.ofReal_lt_top
  have hS_inf_le : ∫ E in Ioi (0 : ℝ), S_inf E ≤ R_inf := by
    refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ?_
    rwa [ofReal_integral_eq_lintegral_ofReal hS_inf_int (ae_of_all _ hS_inf_nn)]
  have hQ_int : IntegrableOn (fun E => thermalWeight β E * Q E) (Ioi 0) volume := by
    refine hS_inf_int.mono' (hw_cont.aestronglyMeasurable.mul hQ_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_sum] with E hE hsum_E
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn E) (hQ_nn E hE))]
    exact mul_le_mul_of_nonneg_left (hQ_mono E hE hsum_E) (hw_nn E)
  have hQ_le : ∫ E in Ioi (0 : ℝ), thermalWeight β E * Q E ≤ ∫ E in Ioi (0 : ℝ), S_inf E := by
    refine setIntegral_mono_ae_restrict hQ_int hS_inf_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_sum] with E hE hsum_E
    exact mul_le_mul_of_nonneg_left (hQ_mono E hE hsum_E) (hw_nn E)
  exact ⟨hae_sum, hS_inf_int, hQ_int, hS_inf_le, hQ_le.trans hS_inf_le⟩

/-- **Exact-phase Quantum Huygens realization (100% from `riccatiH1` and `riccatiH2` at `z = 1/2`,
zero typed phase numbers!):**
Defines `L`, `P_sqrt`, `U_phi`, AND `S_HS` directly from `exteriorLogDeriv`, `penetrability`,
`riccatiH1`, and `riccatiH2` evaluated at `z = 1/2`, and proves `1 - Sᴴ S = huygensM`! -/
theorem huygens_realized_by_exact_riccatiH1_H2_half :
    let L : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![exteriorLogDeriv 0 (1 / 2 : ℂ), exteriorLogDeriv 1 (1 / 2 : ℂ)]
    let P_sqrt : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![(Real.sqrt (penetrability 0 (1 / 2 : ℝ)) : ℂ),
                        (Real.sqrt (penetrability 1 (1 / 2 : ℝ)) : ℂ)]
    let U_phi : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![riccatiH1 0 (1 / 2 : ℂ) / (‖riccatiH1 0 (1 / 2 : ℂ)‖ : ℂ),
                        riccatiH1 1 (1 / 2 : ℂ) / (‖riccatiH1 1 (1 / 2 : ℂ)‖ : ℂ)]
    let S_HS : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![-riccatiH2 0 (1 / 2 : ℂ) / riccatiH1 0 (1 / 2 : ℂ),
                        -riccatiH2 1 (1 / 2 : ℂ) / riccatiH1 1 (1 / 2 : ℂ)]
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      finiteRangeS S_HS (resTMatrix U_phi P_sqrt (herglotzOp robinOptF L))
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sᴴ * S = huygensM := by
  intro L P_sqrt U_phi S_HS S
  -- Compute exact values of riccatiH1 and riccatiH2 at z = 1/2 (carrying exact e^{±i/2} factors!)
  set e_pos : ℂ := Complex.exp (Complex.I / 2)
  set e_neg : ℂ := Complex.exp (-(Complex.I / 2))
  have he_norm : ‖e_pos‖ = 1 := by
    dsimp only [e_pos]; rw [Complex.norm_exp]
    have hre : (Complex.I / 2).re = 0 := by norm_num [Complex.div_re]
    rw [hre, Real.exp_zero]
  have he_ne : e_pos ≠ 0 := Complex.exp_ne_zero _
  have he_conj : starRingEnd ℂ e_pos = e_neg := by
    dsimp only [e_pos, e_neg]
    rw [← Complex.exp_conj]; congr 1
    simp [map_div₀, Complex.conj_I, neg_div, map_ofNat]
  have he_mul : e_pos * e_neg = 1 := by
    dsimp only [e_pos, e_neg]; rw [← Complex.exp_add]; simp
  have hH1_0 : riccatiH1 0 (1 / 2 : ℂ) = (-Complex.I) * e_pos := by
    unfold riccatiH1 besselTheta besselPolyCoeff; simp [e_pos]; ring
  have hH2_0 : riccatiH2 0 (1 / 2 : ℂ) = Complex.I * e_neg := by
    unfold riccatiH2 besselTheta besselPolyCoeff; simp [e_neg]; ring
  have hH1_1 : riccatiH1 1 (1 / 2 : ℂ) = (-1 - 2 * Complex.I) * e_pos := by
    unfold riccatiH1 besselTheta besselPolyCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.add_zero, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      Nat.sub_self, mul_one, pow_zero, pow_one, div_one, e_pos]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring_nf; simp [Complex.I_sq]; ring
  have hH2_1 : riccatiH2 1 (1 / 2 : ℂ) = (-1 + 2 * Complex.I) * e_neg := by
    unfold riccatiH2 besselTheta besselPolyCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.add_zero, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      Nat.sub_self, mul_one, pow_zero, pow_one, div_one, e_neg]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring_nf; simp [Complex.I_sq]; ring
  have hnorm0 : ‖riccatiH1 0 (1 / 2 : ℂ)‖ = 1 := by
    rw [hH1_0, norm_mul, norm_neg, Complex.norm_I, he_norm, mul_one]
  have hnorm1 : ‖riccatiH1 1 (1 / 2 : ℂ)‖ = Real.sqrt 5 := by
    rw [hH1_1, norm_mul, he_norm, mul_one, Complex.norm_def, Complex.normSq_apply]
    norm_num
  -- Factor U_phi = e_pos • U_phi₀ and S_HS = (e_neg / e_pos) • S_HS₀; show S = (e_neg / e_pos) • S₀!
  set U0 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![-Complex.I, (-1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ)]
  set S_HS0 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![(1 : ℂ), (3 + 4 * Complex.I) / 5]
  have hU_eq : U_phi = e_pos • U0 := by
    ext i j; fin_cases i <;> fin_cases j
    · change riccatiH1 0 (1 / 2 : ℂ) / (‖riccatiH1 0 (1 / 2 : ℂ)‖ : ℂ) = e_pos * (-Complex.I)
      rw [hnorm0, hH1_0]; simp; ring
    · simp [U_phi, U0]
    · simp [U_phi, U0]
    · change riccatiH1 1 (1 / 2 : ℂ) / (‖riccatiH1 1 (1 / 2 : ℂ)‖ : ℂ) =
        e_pos * ((-1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ))
      rw [hnorm1, hH1_1]; ring
  have hSHS_eq : S_HS = (e_neg / e_pos) • S_HS0 := by
    ext i j; fin_cases i <;> fin_cases j
    · change -riccatiH2 0 (1 / 2 : ℂ) / riccatiH1 0 (1 / 2 : ℂ) = (e_neg / e_pos) * 1
      rw [hH1_0, hH2_0, mul_one]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      rw [show -(Complex.I * e_neg) / (-Complex.I * e_pos) = (Complex.I * e_neg) / (Complex.I * e_pos) by ring,
          mul_div_mul_left _ _ hI]
    · simp [S_HS, S_HS0]
    · simp [S_HS, S_HS0]
    · change -riccatiH2 1 (1 / 2 : ℂ) / riccatiH1 1 (1 / 2 : ℂ) =
        (e_neg / e_pos) * ((3 + 4 * Complex.I) / 5)
      rw [hH1_1, hH2_1]
      have h12 : (-1 - 2 * Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; norm_num at this
      have hfrac : -((-1 + 2 * Complex.I) * e_neg) / ((-1 - 2 * Complex.I) * e_pos) =
          (e_neg / e_pos) * (-(-1 + 2 * Complex.I) / (-1 - 2 * Complex.I)) := by
        rw [← neg_mul, mul_div_mul_comm, mul_comm]
      rw [hfrac]
      congr 1
      rw [div_eq_div_iff h12 (by norm_num : (5 : ℂ) ≠ 0)]
      apply Complex.ext <;> simp <;> norm_num
  -- Because U_phi is scalar e_pos • U0, resTMatrix U_phi = U_phiᴴ * ... * U_phi = (|e_pos|²) • resTMatrix U0 = resTMatrix U0!
  have hT_eq : resTMatrix U_phi P_sqrt (herglotzOp robinOptF L) =
      resTMatrix U0 P_sqrt (herglotzOp robinOptF L) := by
    unfold resTMatrix
    rw [hU_eq, Matrix.conjTranspose_smul, Complex.star_def, he_conj]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, he_mul, one_smul]
  have hS_eq : S = (e_neg / e_pos) •
      finiteRangeS S_HS0 (resTMatrix U0 P_sqrt (herglotzOp robinOptF L)) := by
    dsimp only [S]
    unfold finiteRangeS
    rw [hT_eq, hSHS_eq, Matrix.mul_smul]
  set S0 : Matrix (Fin 2) (Fin 2) ℂ :=
    finiteRangeS S_HS0 (resTMatrix U0 P_sqrt (herglotzOp robinOptF L))
  have hphase_unit : star (e_neg / e_pos) * (e_neg / e_pos) = 1 := by
    rw [Complex.star_def, map_div₀, he_conj]
    have hconj_neg : starRingEnd ℂ e_neg = e_pos := by
      rw [← he_conj, starRingEnd_self_apply]
    rw [hconj_neg]
    have he_neg_ne : e_neg ≠ 0 := Complex.exp_ne_zero _
    field_simp [he_ne, he_neg_ne]
  have hS_gram : Sᴴ * S = S0ᴴ * S0 := by
    rw [hS_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hphase_unit, one_smul]
  rw [hS_gram]
  exact huygens_realized_by_exact_riccatiH1_half

end QuantumScattering

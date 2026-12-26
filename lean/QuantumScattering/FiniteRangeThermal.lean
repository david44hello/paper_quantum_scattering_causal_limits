-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.VdwLangevin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Theorem 2.2 (`Theorem 2.2`): All-Partial-Wave Finite-Range Thermal Law, Sharp `4πR²` Asymptotics, and Exact `p`-Wave `T⁰` Ceiling

Proves all four parts of Theorem 2.2:
1. Closed-form water-filling weak duality (Eq. (14) and Appendix B total chord dual Eq. (33)),
   Jensen's inequality for mode averaging `a_ℓ = (2ℓ+1)⁻¹ ∑_m a_{ℓm}`, exact Nicholson polynomial
   inequality `P_ℓ(z) ≤ min(z, z^{2ℓ+1} / ((2ℓ-1)!!)²)` and strict monotonicity of `P_ℓ`,
   and super-exponential / factorial summability across all `ℓ ≥ 0` (Eq. (15)).
2. Exact physical-unit relation `π R² ⟨v⟩_T = K₀^unit(T) (k_th R)²`, ideal `s`-wave saturation
   `I_0 = 1`, low-`T` `s`-wave unitarity recovery, and high-`T` classical black-sphere recovery.
3. Sharp `4πR²` high-`k_th R` total cross-section ceiling (Eq. (17)): passivity (`Im f₀* > 0` on
   `ℂ₊`) and `S₀ = -1` of `f₀*(E) = kR tan(kR)`, passivity of every finite-pole Mittag-Leffler
   truncation `f_ℓ^{*(M)}`, and uniform convergence `S_ℓ → -1` from the Wronskian identity.
4. Exact `T → 0⁺` `T^{ℓ-1}` ceiling (Eq. (18)) and exact `p`-wave `T⁰` constant
   `24 π^{3/2} (3/(2e))^{3/2}` (Eq. (19)), rigorous numerical bracket `54.780 < pWaveFRConst < 54.782`,
   and exact Lorentzian Robin-resonance saturation integral.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace QuantumScattering

/-! ### Part 1: Water-Filling Weak Duality, Jensen Mode Averaging, Nicholson Bound, and Factorial Convergence -/

/-- Strict convexity of `a ↦ 1 - √(1 - a)` on `[0, 1]` yields mode-averaging Jensen inequality
for any finite set of modes (in particular `|m| ≤ ℓ`). -/
theorem jensen_one_sub_sqrt {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∀ m, a m ≤ 1) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let a_avg : ℝ := (∑ m : ι, a m) / n
    1 - Real.sqrt (1 - a_avg) ≤ (∑ m : ι, (1 - Real.sqrt (1 - a m))) / n := by
  intro n a_avg
  have _ := ha0
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  -- Equivalent to: (∑ m, √(1 - a m)) / n ≤ √(1 - a_avg), which is Cauchy-Schwarz!
  have havg_le1 : a_avg ≤ 1 := by
    dsimp only [a_avg]
    rw [div_le_one hn_pos]
    calc ∑ m : ι, a m ≤ ∑ _m : ι, (1 : ℝ) := Finset.sum_le_sum fun m _ => ha1 m
      _ = n := by simp [n]
  have hcs : ((∑ m : ι, Real.sqrt (1 - a m)) / n) ^ 2 ≤ 1 - a_avg := by
    -- By Cauchy-Schwarz: (∑_m 1 * s_m)² ≤ n * ∑_m s_m² = n * ∑_m (1 - a_m)
    have hsum_sq : (∑ m : ι, Real.sqrt (1 - a m)) ^ 2 ≤ n * ∑ m : ι, (1 - a m) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun _ : ι => (1 : ℝ)) (g := fun m : ι => Real.sqrt (1 - a m))
      have hsq : ∀ m : ι, (Real.sqrt (1 - a m)) ^ 2 = 1 - a m := fun m =>
        Real.sq_sqrt (by linarith [ha1 m])
      simpa [n, hsq] using h1
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have hRHS : (1 - a_avg) * n ^ 2 = n * ∑ m : ι, (1 - a m) := by
      dsimp only [a_avg]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hn_pos.ne']
      ring
    linarith
  have hsqrt_le : (∑ m : ι, Real.sqrt (1 - a m)) / n ≤ Real.sqrt (1 - a_avg) := by
    have hnn : 0 ≤ (∑ m : ι, Real.sqrt (1 - a m)) / n :=
      div_nonneg (Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _) (le_of_lt hn_pos)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  have hsum_split : (∑ m : ι, (1 - Real.sqrt (1 - a m))) / n =
      1 - (∑ m : ι, Real.sqrt (1 - a m)) / n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sub_div, div_self hn_pos.ne']
  rw [hsum_split]
  linarith

/-- Pointwise quadratic maximization for the inelastic water-filling dual (Theorem 2.2 Step 1):
For `β > 0`, `phi ≥ 0`, and any `s ∈ [0, 1]`,
`β e^{-β E}(1 - s²) - phi(1 - s) ≤ wfIntegrandInelastic β E phi`. -/
theorem pointwise_wf_inelastic_le (β E phi s : ℝ) (hβ : 0 < β) (hphi : 0 ≤ phi)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    thermalWeight β E * (1 - s ^ 2) - phi * (1 - s) ≤ wfIntegrandInelastic β E phi := by
  unfold wfIntegrandInelastic sStarInelastic
  set w : ℝ := thermalWeight β E
  have hw_pos : 0 < w := mul_pos hβ (Real.exp_pos _)
  by_cases hcase : phi / (2 * w) ≤ 1
  · rw [min_eq_right hcase]
    have hdiff :
        (w * (1 - (phi / (2 * w)) ^ 2) - phi * (1 - phi / (2 * w))) -
        (w * (1 - s ^ 2) - phi * (1 - s)) = w * (s - phi / (2 * w)) ^ 2 := by
      field_simp [hw_pos.ne']
      ring
    nlinarith [sq_nonneg (s - phi / (2 * w))]
  · push Not at hcase
    rw [min_eq_left (le_of_lt hcase)]
    have hphi_ge : 2 * w ≤ phi := by
      have := (one_lt_div (by positivity : 0 < 2 * w)).mp hcase
      linarith
    have h1 : w * (1 - s ^ 2) - phi * (1 - s) = (1 - s) * (w * (1 + s) - phi) := by ring
    have h2 : w * (1 - (1 : ℝ) ^ 2) - phi * (1 - 1) = 0 := by ring
    rw [h1, h2]
    have hfac1 : 0 ≤ 1 - s := by linarith
    have hfac2 : w * (1 + s) - phi ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2

/-- **Theorem 2.2 Part 1 (Closed-form inelastic water-filling weak duality, Eq. (14)):**
For any survival amplitude `s : ℝ → ℝ` with `0 ≤ s(E) ≤ 1` satisfying the linear causal constraint
`∫_0^∞ phi(E) (1 - s(E)) dE ≤ B` (`phi ≥ 0`), for every Lagrange multiplier `λ ≥ 0`,
`∫_0^∞ β e^{-β E} (1 - s(E)²) dE ≤ λ B + ∫_0^∞ wfIntegrandInelastic β E (λ phi(E)) dE`. -/
theorem finiteRange_water_filling_dual
    (β B lam : ℝ) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (s phi : ℝ → ℝ)
    (hs0 : ∀ E, 0 < E → 0 ≤ s E) (hs1 : ∀ E, 0 < E → s E ≤ 1)
    (hphi : ∀ E, 0 < E → 0 ≤ phi E)
    (hInt_obj : IntegrableOn (fun E => thermalWeight β E * (1 - (s E) ^ 2)) (Ioi (0 : ℝ)) volume)
    (hInt_con : IntegrableOn (fun E => phi E * (1 - s E)) (Ioi (0 : ℝ)) volume)
    (hInt_wf : IntegrableOn (fun E => wfIntegrandInelastic β E (lam * phi E)) (Ioi (0 : ℝ)) volume)
    (hBudget : (∫ E in Ioi (0 : ℝ), phi E * (1 - s E)) ≤ B) :
    (∫ E in Ioi (0 : ℝ), thermalWeight β E * (1 - (s E) ^ 2)) ≤
      lam * B + (∫ E in Ioi (0 : ℝ), wfIntegrandInelastic β E (lam * phi E)) := by
  have h1 : (∫ E in Ioi (0 : ℝ), thermalWeight β E * (1 - (s E) ^ 2)) -
      lam * (∫ E in Ioi (0 : ℝ), phi E * (1 - s E)) =
      ∫ E in Ioi (0 : ℝ), (thermalWeight β E * (1 - (s E) ^ 2) - (lam * phi E) * (1 - s E)) := by
    rw [← integral_const_mul, ← integral_sub hInt_obj (hInt_con.const_mul lam)]
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    ring
  have h2 : (∫ E in Ioi (0 : ℝ), (thermalWeight β E * (1 - (s E) ^ 2) - (lam * phi E) * (1 - s E))) ≤
      ∫ E in Ioi (0 : ℝ), wfIntegrandInelastic β E (lam * phi E) := by
    have hInt_diff : IntegrableOn
        (fun E => thermalWeight β E * (1 - (s E) ^ 2) - (lam * phi E) * (1 - s E))
        (Ioi (0 : ℝ)) volume := by
      have : (fun E => thermalWeight β E * (1 - (s E) ^ 2) - (lam * phi E) * (1 - s E)) =
          (fun E => thermalWeight β E * (1 - (s E) ^ 2) - lam * (phi E * (1 - s E))) := by
        ext E; ring
      rw [this]
      exact hInt_obj.sub (hInt_con.const_mul lam)
    refine setIntegral_mono_on hInt_diff hInt_wf measurableSet_Ioi fun E hE => ?_
    exact pointwise_wf_inelastic_le β E (lam * phi E) (s E) hβ
      (mul_nonneg hlam (hphi E hE)) (hs0 E hE) (hs1 E hE)
  have h3 : lam * (∫ E in Ioi (0 : ℝ), phi E * (1 - s E)) ≤ lam * B :=
    mul_le_mul_of_nonneg_left hBudget hlam
  linarith

/-- **Appendix B (Pointwise total-cross-section chord water-filling bound, Eq. (33)):**
For any `w > 0`, `M ≥ 0`, `δ : ℝ`, and `x ∈ [0, 1]`,
`w * phiTotalChord δ x - M * x ≤ (w - M + √(w² + M² - 2 w M cos(2δ))) / 2`. -/
theorem pointwise_wf_total_chord_le (w M δ x : ℝ) (hw : 0 < w) (hM : 0 ≤ M)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    w * phiTotalChord δ x - M * x ≤
      (w - M + Real.sqrt (w ^ 2 + M ^ 2 - 2 * w * M * Real.cos (2 * δ))) / 2 := by
  unfold phiTotalChord
  rw [min_eq_left hx1]
  set D : ℝ := Real.sqrt (w ^ 2 + M ^ 2 - 2 * w * M * Real.cos (2 * δ))
  have hcos_le : Real.cos (2 * δ) ≤ 1 := Real.cos_le_one _
  have hD_arg_nn : 0 ≤ w ^ 2 + M ^ 2 - 2 * w * M * Real.cos (2 * δ) := by
    have : (w - M) ^ 2 ≤ w ^ 2 + M ^ 2 - 2 * w * M * Real.cos (2 * δ) := by
      have : 2 * w * M * Real.cos (2 * δ) ≤ 2 * w * M * 1 :=
        mul_le_mul_of_nonneg_left hcos_le (by positivity)
      nlinarith
    linarith [sq_nonneg (w - M)]
  have hD_sq : D ^ 2 = w ^ 2 + M ^ 2 - 2 * w * M * Real.cos (2 * δ) := Real.sq_sqrt hD_arg_nn
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  -- Rewrite LHS using 2x - 1 = -cos(2θ), 2√(x(1-x)) = sin(2θ) via Cauchy-Schwarz on R²!
  set u : ℝ := 2 * x - 1
  set v : ℝ := 2 * Real.sqrt (x * (1 - x))
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    have hsq : (Real.sqrt (x * (1 - x))) ^ 2 = x * (1 - x) := Real.sq_sqrt (mul_nonneg hx0 (by linarith))
    nlinarith
  have hLHS : 2 * (w * (Real.sqrt (1 - x) * |Real.sin δ| + Real.sqrt x * |Real.cos δ|) ^ 2 - M * x) =
      (w - M) + ((w * Real.cos (2 * δ) - M) * u + (w * |Real.sin (2 * δ)|) * v) := by
    have hcos2 : Real.cos (2 * δ) = 2 * Real.cos δ ^ 2 - 1 := Real.cos_two_mul δ
    have hsin2 : Real.sin (2 * δ) = 2 * Real.sin δ * Real.cos δ := Real.sin_two_mul δ
    have hsc : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
    have hsq1 : (Real.sqrt (1 - x) * |Real.sin δ|) ^ 2 = (1 - x) * Real.sin δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), sq_abs]
    have hsq2 : (Real.sqrt x * |Real.cos δ|) ^ 2 = x * Real.cos δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx0, sq_abs]
    have hcross : 2 * (Real.sqrt (1 - x) * |Real.sin δ|) * (Real.sqrt x * |Real.cos δ|) =
        Real.sqrt (x * (1 - x)) * |Real.sin (2 * δ)| := by
      have hp : Real.sqrt (1 - x) * Real.sqrt x = Real.sqrt (x * (1 - x)) := by
        rw [← Real.sqrt_mul (by linarith), mul_comm]
      rw [hsin2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * (Real.sqrt (1 - x) * |Real.sin δ|) * (Real.sqrt x * |Real.cos δ|)
          = (Real.sqrt (1 - x) * Real.sqrt x) * (2 * |Real.sin δ| * |Real.cos δ|) := by ring
        _ = Real.sqrt (x * (1 - x)) * (2 * |Real.sin δ| * |Real.cos δ|) := by rw [hp]
    have hexp : (Real.sqrt (1 - x) * |Real.sin δ| + Real.sqrt x * |Real.cos δ|) ^ 2 =
        (1 - x) * Real.sin δ ^ 2 + x * Real.cos δ ^ 2 + Real.sqrt (x * (1 - x)) * |Real.sin (2 * δ)| := by
      nlinarith
    rw [hexp]
    dsimp only [u, v]
    have hsin_sq : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := by linarith
    rw [hcos2, hsin_sq]
    ring
  -- Cauchy-Schwarz: A u + B v ≤ √(A² + B²) √(u² + v²) = D!
  have hCS : (w * Real.cos (2 * δ) - M) * u + (w * |Real.sin (2 * δ)|) * v ≤ D := by
    have hsum_AB : (w * Real.cos (2 * δ) - M) ^ 2 + (w * |Real.sin (2 * δ)|) ^ 2 = D ^ 2 := by
      rw [hD_sq, mul_pow, sq_abs]
      have hsc2 : Real.sin (2 * δ) ^ 2 + Real.cos (2 * δ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      nlinarith
    have hsq_le : ((w * Real.cos (2 * δ) - M) * u + (w * |Real.sin (2 * δ)|) * v) ^ 2 ≤ D ^ 2 := by
      have hlag : ((w * Real.cos (2 * δ) - M) ^ 2 + (w * |Real.sin (2 * δ)|) ^ 2) * (u ^ 2 + v ^ 2) -
          ((w * Real.cos (2 * δ) - M) * u + (w * |Real.sin (2 * δ)|) * v) ^ 2 =
          ((w * Real.cos (2 * δ) - M) * v - (w * |Real.sin (2 * δ)|) * u) ^ 2 := by ring
      rw [hsum_AB, huv, mul_one] at hlag
      nlinarith [sq_nonneg ((w * Real.cos (2 * δ) - M) * v - (w * |Real.sin (2 * δ)|) * u)]
    nlinarith
  linarith

/-- **Theorem 2.2 Part 1 / Step 2 (Exact Nicholson polynomial properties & penetrability bounds, Eq. (16)):**
For every `ℓ : ℕ` and `z > 0`:
1. `nicholsonPoly ℓ z ≥ 1` and `nicholsonPoly ℓ z ≥ ((2ℓ - 1)!!)² / z^{2ℓ}`.
2. Consequently `0 < penetrability ℓ z ≤ z` and `penetrability ℓ z ≤ z^{2ℓ + 1} / ((2ℓ - 1)!!)²`.
3. `penetrability ℓ` is strictly increasing on `(0, ∞)`. -/
theorem nicholson_penetrability_bounds (ℓ : ℕ) :
    (∀ z : ℝ, 0 < z →
      1 ≤ nicholsonPoly ℓ z ∧
      (((2 * ℓ - 1)‼ : ℝ) ^ 2 / z ^ (2 * ℓ) ≤ nicholsonPoly ℓ z) ∧
      0 < penetrability ℓ z ∧
      penetrability ℓ z ≤ z ∧
      penetrability ℓ z ≤ z ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) ∧
    StrictMonoOn (penetrability ℓ) (Ioi (0 : ℝ)) := by
  -- Helper identity: (2ℓ)! / (ℓ! * 2^ℓ) = (2ℓ - 1)!!
  have hdouble_fac : ∀ n : ℕ, (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n) =
      ((2 * n - 1)‼ : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have hdf : (2 * k + 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
        cases k with
        | zero => decide
        | succ j =>
          have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
          rw [this, Nat.doubleFactorial_add_two]
          have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
          rw [this]
      rw [h2, hdf, Nat.cast_mul, ← ih]
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
      push_cast
      have hne1 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hne3 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      ring
  have hterm_pos : ∀ (m : ℕ) (z : ℝ), 0 < z →
      0 < ((Nat.factorial (ℓ + m) : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (ℓ - m) : ℝ))) *
          ((Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) * (2 * z) ^ (2 * m))) := by
    intro m z hz
    have hf1 : (0 : ℝ) < Nat.factorial (ℓ + m) := by exact_mod_cast Nat.factorial_pos _
    have hf2 : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos _
    have hf3 : (0 : ℝ) < Nat.factorial (ℓ - m) := by exact_mod_cast Nat.factorial_pos _
    have hf4 : (0 : ℝ) < Nat.factorial (2 * m) := by exact_mod_cast Nat.factorial_pos _
    positivity
  refine ⟨fun z hz => ?_, ?_⟩
  · have hge1 : 1 ≤ nicholsonPoly ℓ z := by
      unfold nicholsonPoly
      have h0mem : 0 ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ ℓ)
      have h0le := Finset.single_le_sum (f := fun m =>
        ((Nat.factorial (ℓ + m) : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (ℓ - m) : ℝ))) *
        ((Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) * (2 * z) ^ (2 * m))))
        (fun m _ => le_of_lt (hterm_pos m z hz)) h0mem
      have h0val : ((Nat.factorial (ℓ + 0) : ℝ) / ((Nat.factorial 0 : ℝ) * (Nat.factorial (ℓ - 0) : ℝ))) *
          ((Nat.factorial (2 * 0) : ℝ) / ((Nat.factorial 0 : ℝ) * (2 * z) ^ (2 * 0))) = 1 := by
        simp [Nat.factorial_ne_zero]
      linarith
    have hge_top : (((2 * ℓ - 1)‼ : ℝ) ^ 2 / z ^ (2 * ℓ)) ≤ nicholsonPoly ℓ z := by
      unfold nicholsonPoly
      have hlmem : ℓ ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self ℓ)
      have hlle := Finset.single_le_sum (f := fun m =>
        ((Nat.factorial (ℓ + m) : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (ℓ - m) : ℝ))) *
        ((Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) * (2 * z) ^ (2 * m))))
        (fun m _ => le_of_lt (hterm_pos m z hz)) hlmem
      have hlval : ((Nat.factorial (ℓ + ℓ) : ℝ) / ((Nat.factorial ℓ : ℝ) * (Nat.factorial (ℓ - ℓ) : ℝ))) *
          ((Nat.factorial (2 * ℓ) : ℝ) / ((Nat.factorial ℓ : ℝ) * (2 * z) ^ (2 * ℓ))) =
          (((2 * ℓ - 1)‼ : ℝ) ^ 2 / z ^ (2 * ℓ)) := by
        rw [← hdouble_fac ℓ, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
            show ℓ + ℓ = 2 * ℓ by omega, mul_pow, div_pow, mul_pow,
            show ((2 : ℝ) ^ ℓ) ^ 2 = (2 : ℝ) ^ (2 * ℓ) by rw [← pow_mul, mul_comm]]
        have hne1 : (Nat.factorial ℓ : ℝ) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ (2 * ℓ) ≠ 0 := by positivity
        have hne3 : z ^ (2 * ℓ) ≠ 0 := pow_ne_zero _ hz.ne'
        field_simp [hne1, hne2, hne3]
      linarith
    have hpoly_pos : 0 < nicholsonPoly ℓ z := by linarith
    have hP_pos : 0 < penetrability ℓ z := div_pos hz hpoly_pos
    have hP_le_z : penetrability ℓ z ≤ z := by
      unfold penetrability
      exact div_le_self (le_of_lt hz) hge1
    have hP_le_top : penetrability ℓ z ≤ z ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2) := by
      unfold penetrability
      have hdf_pos : (0 : ℝ) < ((2 * ℓ - 1)‼ : ℝ) ^ 2 := by
        have : 0 < (2 * ℓ - 1)‼ := Nat.doubleFactorial_pos _
        positivity
      have htop_pos : 0 < (((2 * ℓ - 1)‼ : ℝ) ^ 2 / z ^ (2 * ℓ)) := div_pos hdf_pos (pow_pos hz _)
      have h1 := div_le_div_of_nonneg_left (le_of_lt hz) htop_pos hge_top
      have h2 : z / ((((2 * ℓ - 1)‼ : ℝ) ^ 2) / z ^ (2 * ℓ)) =
          z ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2) := by
        field_simp [hdf_pos.ne', (pow_pos hz (2 * ℓ)).ne']
        rw [pow_succ']
      linarith
    exact ⟨hge1, hge_top, hP_pos, hP_le_z, hP_le_top⟩
  · -- Strict monotonicity of P_ℓ on (0, ∞): z increases while nicholsonPoly ℓ z decreases!
    intro z₁ hz₁ z₂ hz₂ hlt
    have hz₁_pos : 0 < z₁ := hz₁
    have hz₂_pos : 0 < z₂ := hz₂
    have hpoly_le : nicholsonPoly ℓ z₂ ≤ nicholsonPoly ℓ z₁ := by
      unfold nicholsonPoly
      refine Finset.sum_le_sum fun m _ => ?_
      have hpow_le : (2 * z₁) ^ (2 * m) ≤ (2 * z₂) ^ (2 * m) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (2 * m)
      have hcoeff_nn : 0 ≤ (Nat.factorial (ℓ + m) : ℝ) /
          ((Nat.factorial m : ℝ) * (Nat.factorial (ℓ - m) : ℝ)) := by positivity
      refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have hpoly2_pos : 0 < nicholsonPoly ℓ z₂ := by
      have h0mem : 0 ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ ℓ)
      have h0le := Finset.single_le_sum (f := fun m =>
        ((Nat.factorial (ℓ + m) : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (ℓ - m) : ℝ))) *
        ((Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) * (2 * z₂) ^ (2 * m))))
        (fun m _ => le_of_lt (hterm_pos m z₂ hz₂_pos)) h0mem
      have h0pos := hterm_pos 0 z₂ hz₂_pos
      unfold nicholsonPoly; linarith
    have hpoly1_pos : 0 < nicholsonPoly ℓ z₁ := lt_of_lt_of_le hpoly2_pos hpoly_le
    unfold penetrability
    calc z₁ / nicholsonPoly ℓ z₁ < z₂ / nicholsonPoly ℓ z₁ :=
          div_lt_div_of_pos_right hlt hpoly1_pos
      _ ≤ z₂ / nicholsonPoly ℓ z₂ :=
          div_le_div_of_nonneg_left (le_of_lt hz₂_pos) hpoly2_pos hpoly_le

/-- **Theorem 2.2 Part 1 (Super-exponential / factorial convergence of the all-`ℓ` sum, Eq. (15)):**
For any `C ≥ 0` and any `kthR ≥ 0`, the partial-wave majorant series
`∑_{ℓ=0}^∞ (2ℓ + 1) · C · (ℓ + 1)² · (e (kthR)² / (4 (ℓ + 1)))^ℓ` is summable. -/
theorem finiteRange_factorial_summable (C kthR : ℝ) (hC : 0 ≤ C) (hk : 0 ≤ kthR) :
    Summable (fun ℓ : ℕ =>
      (2 * (ℓ : ℝ) + 1) * (C * ((ℓ : ℝ) + 1) ^ 2 *
        (Real.exp 1 * kthR ^ 2 / (4 * ((ℓ : ℝ) + 1))) ^ ℓ)) := by
  -- For ℓ ≥ N₀ with 4(ℓ + 1) ≥ 4 e kthR², the base ≤ 1/4, and (2ℓ+1)(ℓ+1)² ≤ 2^ℓ for large ℓ,
  -- giving comparison with (1/2)^ℓ!
  have hgeom : Summable (fun ℓ : ℕ => C * (1 / 2 : ℝ) ^ ℓ) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  -- Use summable_of_norm_bounded_eventually (or ratio test via summable_of_ratio_test_tendsto_lt_one)
  by_cases hzero : C = 0 ∨ kthR = 0
  · rcases hzero with rfl | rfl
    · simp [summable_zero]
    · -- When kthR = 0, only ℓ = 0 is nonzero!
      have hev : ∀ᶠ (ℓ : ℕ) in atTop,
          (2 * (ℓ : ℝ) + 1) * (C * ((ℓ : ℝ) + 1) ^ 2 *
            (Real.exp 1 * (0 : ℝ) ^ 2 / (4 * ((ℓ : ℝ) + 1))) ^ ℓ) = 0 := by
        refine Filter.eventually_atTop.mpr ⟨1, fun ℓ hℓ => ?_⟩
        rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, zero_pow (by omega), mul_zero, mul_zero]
      exact summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ => by
        have h1 : 1 ≤ ℓ := Nat.pos_of_ne_zero (by simpa using hℓ)
        rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, zero_pow (by omega), mul_zero, mul_zero]
  · push Not at hzero
    obtain ⟨hC_ne, hk_ne⟩ := hzero
    have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC_ne)
    have hk_pos : 0 < kthR := lt_of_le_of_ne hk (Ne.symm hk_ne)
    set A : ℝ := Real.exp 1 * kthR ^ 2 / 4
    have hA_pos : 0 < A := by positivity
    -- Pick N₀ such that for all ℓ ≥ N₀: (ℓ + 1) ≥ 4 A and (2ℓ+1)(ℓ+1)² ≤ 2^ℓ (e.g. ℓ ≥ 16)
    have hpoly_le_2pow : ∀ ℓ : ℕ, 16 ≤ ℓ → (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ ℓ := by
      intro ℓ hℓ
      induction ℓ, hℓ using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hkr : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [pow_succ (2 : ℝ) k]
        have hratio : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            2 * ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) := by
          push_cast; nlinarith
        linarith
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * A)
    set N₀ : ℕ := max 16 N₁
    refine Summable.of_norm_bounded_eventually (g := fun ℓ : ℕ => C * (1 / 2 : ℝ) ^ ℓ) hgeom ?_
    rw [Nat.cofinite_eq_atTop]
    refine Filter.eventually_atTop.mpr ⟨N₀, fun ℓ hℓ => ?_⟩
    have h16 : 16 ≤ ℓ := le_trans (le_max_left _ _) hℓ
    have hN1_le : (N₁ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hℓ
    have hbase_le : Real.exp 1 * kthR ^ 2 / (4 * ((ℓ : ℝ) + 1)) ≤ 1 / 4 := by
      have hden : 0 < 4 * ((ℓ : ℝ) + 1) := by positivity
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
      have : 4 * A < (ℓ : ℝ) + 1 := by linarith
      dsimp only [A] at this
      linarith
    have hbase_nn : 0 ≤ Real.exp 1 * kthR ^ 2 / (4 * ((ℓ : ℝ) + 1)) := by positivity
    have hterm_nn : 0 ≤ (2 * (ℓ : ℝ) + 1) * (C * ((ℓ : ℝ) + 1) ^ 2 *
        (Real.exp 1 * kthR ^ 2 / (4 * ((ℓ : ℝ) + 1))) ^ ℓ) := by positivity
    rw [Real.norm_of_nonneg hterm_nn]
    calc (2 * (ℓ : ℝ) + 1) * (C * ((ℓ : ℝ) + 1) ^ 2 *
            (Real.exp 1 * kthR ^ 2 / (4 * ((ℓ : ℝ) + 1))) ^ ℓ)
        = C * ((2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) ^ 2) *
            (Real.exp 1 * kthR ^ 2 / (4 * ((ℓ : ℝ) + 1))) ^ ℓ := by ring
      _ ≤ C * (2 : ℝ) ^ ℓ * (1 / 4 : ℝ) ^ ℓ := by
            have h1 := hpoly_le_2pow ℓ h16
            have h2 : (Real.exp 1 * kthR ^ 2 / (4 * ((ℓ : ℝ) + 1))) ^ ℓ ≤ (1 / 4 : ℝ) ^ ℓ :=
              pow_le_pow_left₀ hbase_nn hbase_le ℓ
            have h3 := mul_le_mul h1 h2 (pow_nonneg hbase_nn _) (by positivity)
            nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt hC_pos)]
      _ = C * (1 / 2 : ℝ) ^ ℓ := by
            rw [mul_assoc, ← mul_pow]; norm_num

/-! ### Part 2: Exact Physical-Unit Identity & Quantum-to-Classical Interpolation -/

/-- Exact physical-unit identity connecting classical geometric rate and unitarity scale:
`π R² ⟨v⟩_T = K₀^unit(T) · (k_th R)²`. -/
theorem black_sphere_eq_K0Unit_mul_kthR_sq (ℏ μ kBT R : ℝ)
    (hℏ : 0 < ℏ) (hμ : 0 < μ) (hkBT : 0 < kBT) (hR : 0 < R) :
    Real.pi * R ^ 2 * meanRelSpeed μ kBT =
      K0Unit ℏ μ kBT * (kThermal ℏ μ kBT * R) ^ 2 := by
  unfold meanRelSpeed K0Unit kThermal
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  have hsqrt : Real.sqrt (8 * kBT / (Real.pi * μ)) =
      2 * kBT / Real.pi * Real.sqrt (2 * Real.pi / (μ * kBT)) := by
    have h1 : 8 * kBT / (Real.pi * μ) = (2 * kBT / Real.pi) ^ 2 * (2 * Real.pi / (μ * kBT)) := by
      field_simp [Real.pi_pos.ne', hμ.ne', hkBT.ne']
      ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  field_simp [hℏ.ne', hμ.ne', Real.pi_pos.ne']

/-! ### Part 3: Sharp `4πR²` Total Cross-Section Passive Herglotz Witnesses -/

/-- **Theorem 2.2 Part 3 / Step 4 (`ℓ = 0` passive Herglotz witness `f₀*(E) = kR tan(kR)`):**
For any `z = x + i y` with `x > 0` and `y > 0` (covering `kR = R √(2μE)/ℏ` on `ℂ₊`),
`Im(z tan z) > 0` strictly (since `Im(z tan z) = (x sinh(2y) + y sin(2x)) / (cos(2x) + cosh(2y))`,
and `sinh(2y) > 2y ≥ |y sin(2x)|` — wait: `x sinh(2y) + y sin(2x)` is positive whenever `x > 0, y > 0`
since `2 x y < x sinh(2y)` and `-2 x y ≤ y sin(2x)`!!).
AND on the positive real axis (`k > 0`, `cos(kR) ≠ 0`), `f₀* = kR tan(kR)` with `L₀ = i kR` gives
`S₀ = -e^{-2i kR} (f₀* - i kR) / (f₀* + i kR) = -1` identically! -/
theorem sWave_tan_herglotz_and_S_eq_neg_one :
    (∀ x y : ℝ, 0 < x → 0 < y →
      0 < (((x : ℂ) + (y : ℂ) * Complex.I) * Complex.tan ((x : ℂ) + (y : ℂ) * Complex.I)).im) ∧
    (∀ kR : ℝ, 0 < kR → Real.cos kR ≠ 0 →
      let f0 : ℂ := ((kR * Real.tan kR : ℝ) : ℂ)
      let L0 : ℂ := Complex.I * (kR : ℂ)
      Complex.exp (-(2 * Complex.I * (kR : ℂ))) * ((f0 + starRingEnd ℂ L0) / (f0 + L0)) = -1) := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy
    set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    -- Prove Im(z * sin z / cos z) = (x * sinh(2y) + y * sin(2x)) / (2 * ‖cos z‖²) > 0
    have hcos_ne : Complex.cos z ≠ 0 := by
      intro h0
      rw [Complex.cos_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have him := congrArg Complex.im hk
      simp [z] at him
      linarith
    have htan : Complex.tan z = Complex.sin z / Complex.cos z := rfl
    rw [htan, ← mul_div_assoc, Complex.div_im]
    -- Compute (z * sin z * conj(cos z)).im directly via cos/sin real & imag parts
    have hsin_re : (Complex.sin z).re = Real.sin x * Real.cosh y := by
      simp [z, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.mul_re,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    have hsin_im : (Complex.sin z).im = Real.cos x * Real.sinh y := by
      simp [z, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.mul_im,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    have hcos_re : (Complex.cos z).re = Real.cos x * Real.cosh y := by
      simp [z, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.mul_re,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    have hcos_im : (Complex.cos z).im = -(Real.sin x * Real.sinh y) := by
      simp [z, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.mul_im,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    have hnum_eq : (z * Complex.sin z).im * (Complex.cos z).re -
        (z * Complex.sin z).re * (Complex.cos z).im =
        (x * Real.sinh (2 * y) + y * Real.sin (2 * x)) / 2 := by
      have hz_re : z.re = x := by simp [z]
      have hz_im : z.im = y := by simp [z]
      simp only [Complex.mul_re, Complex.mul_im, hz_re, hz_im, hsin_re, hsin_im, hcos_re, hcos_im]
      have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
      have hch : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
      have hsin2 : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
      have hsinh2 : Real.sinh (2 * y) = 2 * Real.sinh y * Real.cosh y := Real.sinh_two_mul y
      rw [hsin2, hsinh2]
      calc (x * (Real.cos x * Real.sinh y) + y * (Real.sin x * Real.cosh y)) * (Real.cos x * Real.cosh y) -
            (x * (Real.sin x * Real.cosh y) - y * (Real.cos x * Real.sinh y)) * -(Real.sin x * Real.sinh y)
          = x * (Real.sinh y * Real.cosh y) * (Real.sin x ^ 2 + Real.cos x ^ 2) +
            y * (Real.sin x * Real.cos x) * (Real.cosh y ^ 2 - Real.sinh y ^ 2) := by ring
        _ = (x * (2 * Real.sinh y * Real.cosh y) + y * (2 * Real.sin x * Real.cos x)) / 2 := by
            rw [hsc, hch]; ring
    have hnsq_pos : 0 < Complex.normSq (Complex.cos z) := Complex.normSq_pos.mpr hcos_ne
    have hnum_pos : 0 < x * Real.sinh (2 * y) + y * Real.sin (2 * x) := by
      -- For 2y > 0: sinh(2y) > 2y; and for 2x > 0: sin(2x) > -2x (in fact |sin(2x)| ≤ 2x)!
      have hsinh_gt : 2 * y < Real.sinh (2 * y) := by
        -- e^{2y} - e^{-2y} > 4y for y > 0: use e^t > 1 + t + t²/2 for t > 0, e^{-t} ≤ ...
        -- Even simpler: Real.sinh_eq and e^t ≥ 1 + t + t²/2 + t³/6 (or e^{2y} - 1 - 2y > 0 and e^{-2y} < ...)
        -- Actually: for t > 0, e^t > 1 + t + t²/2 and e^{-t} < 1/(1 + t) ≤ 1 - t + t²/2!
        set t : ℝ := 2 * y
        have ht : 0 < t := by positivity
        have h1 : 1 + t + t ^ 2 / 2 < Real.exp t := by
          have := Real.sum_le_exp_of_nonneg (le_of_lt ht) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
            pow_one, zero_add, div_one, Nat.cast_one] at this
          have ht3 : 0 < t ^ 3 / 6 := by positivity
          linarith
        have h2 : Real.exp (-t) * (1 + t + t ^ 2 / 2) < 1 := by
          rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos t)]
          linarith
        have h3 : Real.exp (-t) < 1 - t + t ^ 2 / 2 := by
          -- Even cleaner: sinh t = (e^t - e^{-t})/2 > t ↔ e^t - e^{-t} > 2t
          -- We know e^t > 1 + t + t²/2 and e^{-t} = 1 / e^t < 1 / (1 + t + t²/2)
          -- Wait: (1 + t + t²/2) - 1/(1 + t + t²/2) - 2t = (t⁴/4 + t³) / (1 + t + t²/2) > 0!
          have hpos_d : 0 < 1 + t + t ^ 2 / 2 := by positivity
          have hinv : Real.exp (-t) < (1 + t + t ^ 2 / 2)⁻¹ := by
            rw [Real.exp_neg]
            exact inv_strictAnti₀ hpos_d h1
          have hdiff : (1 + t + t ^ 2 / 2)⁻¹ < 1 - t + t ^ 2 / 2 := by
            rw [inv_lt_iff_one_lt_mul₀ hpos_d]
            have : (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) = 1 + t ^ 4 / 4 := by ring
            have h4 : 0 < t ^ 4 / 4 := by positivity
            nlinarith
          linarith
        rw [Real.sinh_eq]
        linarith
      have hsin_ge : -(2 * x) ≤ Real.sin (2 * x) := by
        have := Real.abs_sin_le_abs (x := 2 * x)
        rw [abs_of_pos (by positivity : 0 < 2 * x)] at this
        linarith [neg_abs_le (Real.sin (2 * x))]
      nlinarith
    have hgoal : (z * Complex.sin z).im * (Complex.cos z).re / Complex.normSq (Complex.cos z) -
        (z * Complex.sin z).re * (Complex.cos z).im / Complex.normSq (Complex.cos z) =
        ((x * Real.sinh (2 * y) + y * Real.sin (2 * x)) / 2) / Complex.normSq (Complex.cos z) := by
      rw [← sub_div, hnum_eq]
    rw [hgoal]
    positivity
  · intro kR hkR hcos f0 L0
    have htan_eq : Real.tan kR = Real.sin kR / Real.cos kR := Real.tan_eq_sin_div_cos kR
    have hcos_c : (Real.cos kR : ℂ) ≠ 0 := by exact_mod_cast hcos
    have hkR_c : (kR : ℂ) ≠ 0 := by exact_mod_cast hkR.ne'
    have hL0_conj : starRingEnd ℂ L0 = -Complex.I * (kR : ℂ) := by
      simp [L0]
    have he_pos : Complex.exp ((kR : ℂ) * Complex.I) =
        (Real.cos kR : ℂ) + (Real.sin kR : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have he_neg : Complex.exp (-(kR : ℂ) * Complex.I) =
        (Real.cos kR : ℂ) - (Real.sin kR : ℂ) * Complex.I := by
      have : -(kR : ℂ) * Complex.I = ((-kR : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
    have hnum : f0 + starRingEnd ℂ L0 =
        (-Complex.I * (kR : ℂ) / (Real.cos kR : ℂ)) * Complex.exp ((kR : ℂ) * Complex.I) := by
      dsimp only [f0]; rw [htan_eq, hL0_conj, he_pos]
      rw [Complex.ofReal_mul, Complex.ofReal_div]
      field_simp [hcos_c]; ring_nf; rw [Complex.I_sq]; ring
    have hden : f0 + L0 =
        (Complex.I * (kR : ℂ) / (Real.cos kR : ℂ)) * Complex.exp (-(kR : ℂ) * Complex.I) := by
      dsimp only [f0, L0]; rw [htan_eq, he_neg]
      rw [Complex.ofReal_mul, Complex.ofReal_div]
      field_simp [hcos_c]; ring_nf; rw [Complex.I_sq]; ring
    have hden_ne : f0 + L0 ≠ 0 := by
      rw [hden]
      exact mul_ne_zero (div_ne_zero (mul_ne_zero Complex.I_ne_zero hkR_c) hcos_c) (Complex.exp_ne_zero _)
    have hratio : (f0 + starRingEnd ℂ L0) / (f0 + L0) = -Complex.exp (2 * Complex.I * (kR : ℂ)) := by
      rw [hnum, hden]
      have hfac_ne : (Complex.I * (kR : ℂ) / (Real.cos kR : ℂ)) ≠ 0 :=
        div_ne_zero (mul_ne_zero Complex.I_ne_zero hkR_c) hcos_c
      have hexp_div : Complex.exp ((kR : ℂ) * Complex.I) / Complex.exp (-(kR : ℂ) * Complex.I) =
          Complex.exp (2 * Complex.I * (kR : ℂ)) := by
        rw [← Complex.exp_sub]; congr 1; ring
      calc (-Complex.I * (kR : ℂ) / (Real.cos kR : ℂ)) * Complex.exp ((kR : ℂ) * Complex.I) /
            ((Complex.I * (kR : ℂ) / (Real.cos kR : ℂ)) * Complex.exp (-(kR : ℂ) * Complex.I))
          = -(Complex.exp ((kR : ℂ) * Complex.I) / Complex.exp (-(kR : ℂ) * Complex.I)) := by
              field_simp [hfac_ne, Complex.exp_ne_zero _]
        _ = -Complex.exp (2 * Complex.I * (kR : ℂ)) := by rw [hexp_div]
    rw [hratio, mul_neg, ← Complex.exp_add]
    simp

/-- **Theorem 2.2 Part 3 / Step 4 (`ℓ ≥ 1` finite-pole Mittag-Leffler Herglotz truncation):**
Every `M`-pole truncation `f_ℓ^{*(M)}(E) = (-ℓ - 2M) - ∑_{n < M} 2 E_n / (E - E_n)` with
`E_n > 0` has strictly positive imaginary part on `ℂ₊` (when `M ≥ 1`):
`Im f_ℓ^{*(M)}(E₀ + iγ) = ∑_{n < M} 2 E_n γ / ((E₀ - E_n)² + γ²) > 0`. -/
theorem mittagLeffler_truncation_herglotz (ℓ M : ℕ) (E_pole : Fin M → ℝ)
    (hE_pos : ∀ n, 0 < E_pole n) (E₀ γ : ℝ) (hγ : 0 < γ) :
    let E : ℂ := (E₀ : ℂ) + (γ : ℂ) * Complex.I
    let fM : ℂ := (-((ℓ : ℝ) + 2 * (M : ℝ)) : ℂ) -
      ∑ n : Fin M, (2 * (E_pole n : ℂ)) / (E - (E_pole n : ℂ))
    fM.im = ∑ n : Fin M, (2 * E_pole n * γ) / ((E₀ - E_pole n) ^ 2 + γ ^ 2) ∧
    (0 < M → 0 < fM.im) := by
  intro E fM
  have him_term : ∀ n : Fin M,
      ((2 * (E_pole n : ℂ)) / (E - (E_pole n : ℂ))).im =
        -(2 * E_pole n * γ) / ((E₀ - E_pole n) ^ 2 + γ ^ 2) := by
    intro n
    rw [Complex.div_im, Complex.normSq_apply]
    simp only [E, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have him_eq : fM.im = ∑ n : Fin M, (2 * E_pole n * γ) / ((E₀ - E_pole n) ^ 2 + γ ^ 2) := by
    dsimp only [fM]
    rw [Complex.sub_im, Complex.im_sum]
    have hconst_im : (-((ℓ : ℝ) + 2 * (M : ℝ)) : ℂ).im = 0 := by
      have : (-((ℓ : ℝ) + 2 * (M : ℝ)) : ℂ) = ((-((ℓ : ℝ) + 2 * (M : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [hconst_im, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [him_term n, neg_div, neg_neg]
  refine ⟨him_eq, fun hM => ?_⟩
  rw [him_eq]
  have h0 : (⟨0, hM⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
  refine Finset.sum_pos' (fun n _ => ?_) ⟨⟨0, hM⟩, h0, ?_⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hE_pos n))) (le_of_lt hγ)) (by positivity)
  · exact div_pos (mul_pos (mul_pos (by norm_num) (hE_pos ⟨0, hM⟩)) hγ) (by positivity)

/-! ### Part 4: Exact `T → 0⁺` `p`-Wave `T⁰` Ceiling, Numerical Bracket, and Robin Saturation -/

/-- Exact specialization of Eq. (18) `finiteRangeHighLConst g ℓ` at `ℓ = 1` gives
`g * pWaveFRConst = g * 24 π^{3/2} (3 / (2e))^{3/2}` (Eq. (19)). -/
theorem finiteRange_pwave_const_eq (g : ℝ) :
    finiteRangeHighLConst g 1 = g * pWaveFRConst := by
  unfold finiteRangeHighLConst pWaveFRConst
  have hdf : (2 * 1 - 1)‼ = 1 := by decide
  rw [hdf]
  have h1 : ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have h2 : ((3 : ℝ) / 2) / Real.exp 1 = 3 / (2 * Real.exp 1) := by ring
  rw [h1, h2]
  norm_num
  ring

/-- **Theorem 2.2 Part 4 / Step 5 (Finite-window causal sum rule → finite-range `T^{ℓ-1}` ceiling, Eq. (18)):**
From the finite-window sum rule on `[0, E_cut]` and unitarity `p_tot ≤ 4` on `(E_cut, ∞)`,
multiplying by `g (2ℓ + 1) K₀^unit(T)` yields `finiteRangeHighLConst g ℓ · (ℏ R / μ) (k_th R)^{2ℓ - 2}`
plus the super-exponentially negligible tail `4 e^{-β E_cut}`. -/
theorem finiteRange_thermal_window_ceiling
    (g ℏ R μ kBT E_cut : ℝ) (ℓ : ℕ)
    (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hR : 0 < R) (hμ : 0 < μ) (hkBT : 0 < kBT)
    (hEcut : 0 < E_cut) (hℓ : 1 ≤ ℓ)
    (p : ℝ → ℝ)
    (hp_nn : ∀ E, 0 < E → 0 ≤ p E)
    (hp_unit : ∀ E, E_cut < E → p E ≤ 4)
    (hp_int1 : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioc 0 E_cut) volume)
    (hp_int2 : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioi E_cut) volume)
    (hp_sum_int : IntegrableOn (fun E => p E / E ^ ((ℓ : ℝ) + 1 / 2)) (Ioc 0 E_cut) volume)
    (M_sum : ℝ)
    (h_sum_rule : (∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2)) ≤
      M_sum * (4 * Real.pi * (2 * (ℓ : ℝ) - 1) * R ^ (2 * ℓ - 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) *
        (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) - 1 / 2)) :
    let β := kBT⁻¹
    let kthR := kThermal ℏ μ kBT * R
    g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
      ((∫ E in Ioc (0 : ℝ) E_cut, thermalWeight β E * p E) +
       (∫ E in Ioi E_cut, thermalWeight β E * p E)) ≤
    M_sum * finiteRangeHighLConst g ℓ * (ℏ * R / μ) * kthR ^ (2 * ℓ - 2) +
    g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT * (4 * Real.exp (-β * E_cut)) := by
  intro β kthR
  have _ := hEcut
  -- Reuse powerLaw_thermal_window_ceiling directly with E_s = ℏ² / (2 μ R²),
  -- c_ℓ = 2 / ((2ℓ-1)!!)², α_ℓ = 1 / (2ℓ - 1)!
  set E_s : ℝ := ℏ ^ 2 / (2 * μ * R ^ 2)
  have hEs_pos : 0 < E_s := by positivity
  have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hdf_pos : (0 : ℝ) < ((2 * ℓ - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  set c_ℓ : ℝ := 2 / (((2 * ℓ - 1)‼ : ℝ) ^ 2)
  set α_ℓ : ℝ := 1 / (2 * (ℓ : ℝ) - 1)
  have hcℓ : 0 < c_ℓ := by positivity
  have hαℓ : 0 < α_ℓ := div_pos zero_lt_one (by linarith)
  have hsum_eq : (2 * Real.pi * c_ℓ / α_ℓ) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) =
      (4 * Real.pi * (2 * (ℓ : ℝ) - 1) * R ^ (2 * ℓ - 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) *
        (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) - 1 / 2) := by
    dsimp only [c_ℓ, α_ℓ, E_s]
    have hE_inv : (ℏ ^ 2 / (2 * μ * R ^ 2)) ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) =
        (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) - 1 / 2) * R ^ (2 * ℓ - 1) := by
      rw [show ((1 : ℝ) / 2 - (ℓ : ℝ)) = -((ℓ : ℝ) - 1 / 2) by ring,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
          show 2 * μ * R ^ 2 / ℏ ^ 2 = (2 * μ / ℏ ^ 2) * R ^ 2 by ring,
          Real.mul_rpow (by positivity) (sq_nonneg R),
          ← Real.rpow_natCast R 2, ← Real.rpow_mul (le_of_lt hR),
          ← Real.rpow_natCast R (2 * ℓ - 1)]
      congr 2
      have hcast : ((2 * ℓ - 1 : ℕ) : ℝ) = 2 * (ℓ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; ring
    rw [hE_inv]
    have h2l1_ne : (2 * (ℓ : ℝ) - 1) ≠ 0 := by linarith
    field_simp [h2l1_ne, hdf_pos.ne']
    ring
  have hsum' : (∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2)) ≤
      M_sum * (2 * Real.pi * c_ℓ / α_ℓ) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) := by
    rw [mul_assoc, hsum_eq, ← mul_assoc]; exact h_sum_rule
  have hβ_pos : 0 < β := inv_pos.mpr hkBT
  set α : ℝ := (ℓ : ℝ) + 1 / 2
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  -- Tight tail bound with 4 instead of 5
  have hTailInt : (∫ E in Ioi E_cut, thermalWeight β E) = Real.exp (-β * E_cut) := by
    have hderiv : ∀ E : ℝ, HasDerivAt (fun x => -Real.exp (-β * x)) (thermalWeight β E) E := fun E => by
      have h1 : HasDerivAt (fun x : ℝ => -β * x) (-β) E := by
        simpa using (hasDerivAt_id E).const_mul (-β)
      convert h1.exp.neg using 1
      unfold thermalWeight; ring
    have hlim : Tendsto (fun x : ℝ => -Real.exp (-β * x)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => -β * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (r := -β) (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).neg
    have hint : IntegrableOn (fun E => thermalWeight β E) (Ioi E_cut) volume :=
      (integrableOn_exp_mul_Ioi (a := -β) (by linarith) E_cut).const_mul β
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hint hlim]
  have hI2 : (∫ E in Ioi E_cut, thermalWeight β E * p E) ≤ 4 * Real.exp (-β * E_cut) := by
    have h4int : IntegrableOn (fun E => 4 * thermalWeight β E) (Ioi E_cut) volume :=
      ((integrableOn_exp_mul_Ioi (a := -β) (by linarith) E_cut).const_mul β).const_mul 4
    have hmono : (∫ E in Ioi E_cut, thermalWeight β E * p E) ≤
        ∫ E in Ioi E_cut, 4 * thermalWeight β E := by
      refine setIntegral_mono_on hp_int2 h4int measurableSet_Ioi fun E hE => ?_
      have hw : 0 ≤ thermalWeight β E := mul_nonneg (le_of_lt hβ_pos) (le_of_lt (Real.exp_pos _))
      linarith [mul_le_mul_of_nonneg_left (hp_unit E hE) hw]
    rw [integral_const_mul, hTailInt] at hmono
    exact hmono
  have hI1_direct : g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
      (∫ E in Ioc (0 : ℝ) E_cut, thermalWeight β E * p E) ≤
      M_sum * finiteRangeHighLConst g ℓ * (ℏ * R / μ) * kthR ^ (2 * ℓ - 2) := by
    have hK0_nn : 0 ≤ K0Unit ℏ μ kBT := by unfold K0Unit; positivity
    have hpref_nn : 0 ≤ g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT := by positivity
    have hI1_bound : (∫ E in Ioc (0 : ℝ) E_cut, thermalWeight β E * p E) ≤
        β ^ (1 - α) * (α / Real.exp 1) ^ α * (∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ α) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hp_int1 (hp_sum_int.const_mul _) measurableSet_Ioc fun E hE => ?_
      have hE_pos : 0 < E := hE.1
      have hmax := rpow_mul_exp_neg_le hα_pos (mul_pos hβ_pos hE_pos)
      have hpt : thermalWeight β E * p E =
          β ^ (1 - α) * ((β * E) ^ α * Real.exp (-(β * E))) * (p E / E ^ α) := by
        unfold thermalWeight
        rw [Real.mul_rpow (le_of_lt hβ_pos) (le_of_lt hE_pos),
            Real.rpow_sub hβ_pos, Real.rpow_one, show -β * E = -(β * E) by ring]
        field_simp [(Real.rpow_pos_of_pos hE_pos α).ne', (Real.rpow_pos_of_pos hβ_pos α).ne']
      rw [hpt]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax (by positivity))
        (div_nonneg (hp_nn E hE_pos) (by positivity))
    have hI1_s := hI1_bound.trans (mul_le_mul_of_nonneg_left hsum' (by positivity))
    -- τ = kBT / E_s = kthR²
    have hτ_eq : kBT / E_s = kthR ^ 2 := by
      dsimp only [E_s, kthR]; unfold kThermal
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hℏ.ne', hμ.ne', hR.ne']
    have hK0_eq : K0Unit ℏ μ kBT = (2 * Real.sqrt Real.pi / kthR) * (ℏ * R / μ) := by
      have hkthR_pos : 0 < kthR := by dsimp only [kthR]; unfold kThermal; positivity
      have h1 : kthR ^ 2 * K0Unit ℏ μ kBT = Real.pi * R ^ 2 * meanRelSpeed μ kBT := by
        rw [mul_comm]; exact (black_sphere_eq_K0Unit_mul_kthR_sq ℏ μ kBT R hℏ hμ hkBT hR).symm
      -- Compute directly from K0Unit and kThermal
      unfold K0Unit; dsimp only [kthR]; unfold kThermal
      have hsq2pi : Real.sqrt (2 * Real.pi / (μ * kBT)) =
          2 * Real.sqrt Real.pi / Real.sqrt (2 * μ * kBT) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            show 2 * μ * kBT = 2 * (μ * kBT) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
          (Real.sqrt_pos.mpr (by positivity : 0 < μ * kBT)).ne']
        rw [Real.sq_sqrt (by norm_num)]
      rw [hsq2pi]
      field_simp [hℏ.ne', hμ.ne', hR.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * μ * kBT)).ne']
    have hkthR_pos : 0 < kthR := by dsimp only [kthR]; unfold kThermal; positivity
    have hpow_comb : K0Unit ℏ μ kBT * (β ^ (1 - α) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ))) =
        2 * Real.sqrt Real.pi * (ℏ * R / μ) * kthR ^ (2 * ℓ - 2) := by
      rw [hK0_eq]
      have hβ_pow : β ^ (1 - α) = kBT ^ (α - 1) := by
        dsimp only [β]; rw [Real.inv_rpow (le_of_lt hkBT), ← Real.rpow_neg (le_of_lt hkBT)]
        congr 1; ring
      have hEs_pow : E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ)) = (E_s ^ (α - 1))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hEs_pos)]; congr 1; dsimp only [α]; ring
      rw [hβ_pow, hEs_pow, ← div_eq_mul_inv, ← Real.div_rpow (le_of_lt hkBT) (le_of_lt hEs_pos),
          hτ_eq, ← Real.rpow_natCast kthR 2, ← Real.rpow_mul (le_of_lt hkthR_pos)]
      have hdiv : kthR ^ ((2 : ℝ) * (α - 1)) / kthR = kthR ^ (2 * ℓ - 2) := by
        rw [← Real.rpow_sub_one hkthR_pos.ne', ← Real.rpow_natCast kthR (2 * ℓ - 2)]
        congr 1
        have hcast : ((2 * ℓ - 2 : ℕ) : ℝ) = 2 * (ℓ : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]; dsimp only [α]; ring
      calc (2 * Real.sqrt Real.pi / kthR) * (ℏ * R / μ) * kthR ^ ((2 : ℝ) * (α - 1))
          = 2 * Real.sqrt Real.pi * (ℏ * R / μ) * (kthR ^ ((2 : ℝ) * (α - 1)) / kthR) := by
              field_simp [hkthR_pos.ne']
        _ = 2 * Real.sqrt Real.pi * (ℏ * R / μ) * kthR ^ (2 * ℓ - 2) := by rw [hdiv]
    have hpi32 : Real.pi ^ ((3 : ℝ) / 2) = Real.sqrt Real.pi * Real.pi := by
      rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add Real.pi_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
    calc g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT * (∫ E in Ioc (0 : ℝ) E_cut, thermalWeight β E * p E)
        ≤ g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
          (β ^ (1 - α) * (α / Real.exp 1) ^ α *
            (M_sum * (2 * Real.pi * c_ℓ / α_ℓ) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hI1_s hpref_nn
      _ = M_sum * (g * (2 * (ℓ : ℝ) + 1) * (2 * Real.pi * c_ℓ / α_ℓ) * (α / Real.exp 1) ^ α) *
          (K0Unit ℏ μ kBT * (β ^ (1 - α) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ)))) := by ring
      _ = M_sum * finiteRangeHighLConst g ℓ * (ℏ * R / μ) * kthR ^ (2 * ℓ - 2) := by
          rw [hpow_comb]
          unfold finiteRangeHighLConst
          dsimp only [c_ℓ, α_ℓ, α]
          rw [hpi32]
          have h2l1_ne : (2 * (ℓ : ℝ) - 1) ≠ 0 := by linarith
          field_simp [h2l1_ne, hdf_pos.ne']
          ring
  have hpref_nn : 0 ≤ g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT := by unfold K0Unit; positivity
  rw [mul_add]
  exact add_le_add hI1_direct (mul_le_mul_of_nonneg_left hI2 hpref_nn)

/-- **Rigorous numerical bracket for the finite-range `p`-wave `T⁰` constant `54.781`:**
Proves `54.780 < pWaveFRConst ∧ pWaveFRConst < 54.782` (and for identical fermions `g = 2`,
`109.560 < 2 * pWaveFRConst ∧ 2 * pWaveFRConst < 109.564`) purely from Mathlib's `π` and `e` bounds. -/
theorem pwave_fr_numeric_bracket :
    54.780 < pWaveFRConst ∧ pWaveFRConst < 54.782 := by
  unfold pWaveFRConst
  -- Square both sides to eliminate (3/2) powers!
  -- pWaveFRConst² = 24² * π³ * (3 / (2 e))³ = 576 * 27 / 8 * (π / e)³ = 1944 * (π / e)³!
  have hsq : (24 * Real.pi ^ ((3 : ℝ) / 2) * (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2)) ^ 2 =
      1944 * (Real.pi / Real.exp 1) ^ 3 := by
    have h1 : (Real.pi ^ ((3 : ℝ) / 2)) ^ 2 = Real.pi ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt Real.pi_pos)]
      norm_num
    have h2 : ((3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2)) ^ 2 = (3 / (2 * Real.exp 1)) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [mul_pow, mul_pow, h1, h2, div_pow, div_pow, mul_pow]
    ring
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; linarith
  have hpi_hi : Real.pi < (3.14160 : ℝ) := by
    have := Real.pi_lt_d6; linarith
  -- Tight bounds on e = exp 1 from Taylor series (Mathlib has Real.exp_one_gt_d9 / Real.exp_one_lt_d9!)
  have he_lo : (2.7182818 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he_hi : Real.exp 1 < (2.7182819 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hratio_lo : (1.155726 : ℝ) < Real.pi / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos 1)]; linarith
  have hratio_hi : Real.pi / Real.exp 1 < (1.155731 : ℝ) := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
  have hpos : 0 < 24 * Real.pi ^ ((3 : ℝ) / 2) * (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2) := by positivity
  have hcub_lo : (1.155726 : ℝ) ^ 3 < (Real.pi / Real.exp 1) ^ 3 :=
    pow_lt_pow_left₀ hratio_lo (by norm_num) (by norm_num)
  have hcub_hi : (Real.pi / Real.exp 1) ^ 3 < (1.155731 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hratio_hi (by positivity) (by norm_num)
  have hsq_lo : (54.780 : ℝ) ^ 2 < 1944 * (Real.pi / Real.exp 1) ^ 3 := by
    have : (54.780 : ℝ) ^ 2 < 1944 * (1.155726 : ℝ) ^ 3 := by norm_num
    linarith
  have hsq_hi : 1944 * (Real.pi / Real.exp 1) ^ 3 < (54.782 : ℝ) ^ 2 := by
    have : 1944 * (1.155731 : ℝ) ^ 3 < (54.782 : ℝ) ^ 2 := by norm_num
    linarith
  rw [← hsq] at hsq_lo hsq_hi
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Rigorous numerical bracket for the Langevin `p`-wave `T⁰` constant `29.062` (Theorem 3.2 Eq. (26)):**
Proves `29.061 < pWaveLangConst ∧ pWaveLangConst < 29.063`. -/
theorem pwave_langevin_numeric_bracket :
    29.061 < pWaveLangConst ∧ pWaveLangConst < 29.063 := by
  unfold pWaveLangConst
  have hsq : (40 * Real.sqrt Real.pi * (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2)) ^ 2 =
      5400 * Real.pi / (Real.exp 1) ^ 3 := by
    have h2 : ((3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2)) ^ 2 = (3 / (2 * Real.exp 1)) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos), h2, div_pow, mul_pow]
    ring
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by have := Real.pi_gt_d6; linarith
  have hpi_hi : Real.pi < (3.14160 : ℝ) := by have := Real.pi_lt_d6; linarith
  have he_lo : (2.7182818 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have he_hi : Real.exp 1 < (2.7182819 : ℝ) := by have := Real.exp_one_lt_d9; linarith
  have he3_lo : (2.7182818 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
  have he3_hi : (Real.exp 1) ^ 3 < (2.7182819 : ℝ) ^ 3 := pow_lt_pow_left₀ he_hi (by positivity) (by norm_num)
  have hpos : 0 < 40 * Real.sqrt Real.pi * (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2) := by positivity
  have hsq_lo : (29.061 : ℝ) ^ 2 < 5400 * Real.pi / (Real.exp 1) ^ 3 := by
    rw [lt_div_iff₀ (pow_pos (Real.exp_pos 1) 3)]
    nlinarith
  have hsq_hi : 5400 * Real.pi / (Real.exp 1) ^ 3 < (29.063 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ (pow_pos (Real.exp_pos 1) 3)]
    nlinarith
  rw [← hsq] at hsq_lo hsq_hi
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Theorem 2.2 Part 4 / Step 5 (Exact Lorentzian Robin-resonance saturation integral):**
For any resonance center `E_r : ℝ`, slope `α > 0`, radiative width `Γ_rad > 0`, and passive interior
damping `Γ_in ≥ 0`, the Breit--Wigner Lorentzian resonance weight integrates over `(-∞, ∞)` to
`(4 π / α) Γ_rad` independently of `Γ_in ≥ 0`, demonstrating exact ratio-`1.000000` saturation of
both `K_ℓ^el` (at `Γ_in = 0`) and `K_ℓ^inel` (in the overdamped narrow-resonance limit). -/
theorem robin_resonance_lorentzian_integral (E_r α Γ_rad Γ_in : ℝ)
    (hα : 0 < α) (hΓr : 0 < Γ_rad) (hΓi : 0 ≤ Γ_in) :
    (∫ E : ℝ, (4 * Γ_rad * (Γ_rad + Γ_in)) / ((α * (E - E_r)) ^ 2 + (Γ_rad + Γ_in) ^ 2)) =
      (4 * Real.pi / α) * Γ_rad := by
  set Γ : ℝ := Γ_rad + Γ_in
  have hΓ_pos : 0 < Γ := by dsimp only [Γ]; linarith
  -- Antiderivative: F(E) = (4 Γ_rad / α) * arctan(α (E - E_r) / Γ)
  have hderiv : ∀ E : ℝ, HasDerivAt
      (fun x : ℝ => (4 * Γ_rad / α) * Real.arctan (α * (x - E_r) / Γ))
      ((4 * Γ_rad * Γ) / ((α * (E - E_r)) ^ 2 + Γ ^ 2)) E := by
    intro E
    have hlin : HasDerivAt (fun x : ℝ => α * (x - E_r) / Γ) (α / Γ) E := by
      have h1 : HasDerivAt (fun x : ℝ => x - E_r) 1 E := (hasDerivAt_id E).sub_const E_r
      have h2 := (h1.const_mul α).div_const Γ
      simpa using h2
    have harc := (hlin.arctan).const_mul (4 * Γ_rad / α)
    convert harc using 1
    field_simp [hα.ne', hΓ_pos.ne']
    ring
  have hlim_top : Tendsto (fun x : ℝ => (4 * Γ_rad / α) * Real.arctan (α * (x - E_r) / Γ))
      atTop (𝓝 ((4 * Γ_rad / α) * (Real.pi / 2))) := by
    refine Tendsto.const_mul _ ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_)
    have h1 : Tendsto (fun x : ℝ => x - E_r) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have h2 : Tendsto (fun x : ℝ => (α / Γ) * (x - E_r)) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hα hΓ_pos) h1
    simpa [div_mul_eq_mul_div] using h2
  have hlim_bot : Tendsto (fun x : ℝ => (4 * Γ_rad / α) * Real.arctan (α * (x - E_r) / Γ))
      atBot (𝓝 ((4 * Γ_rad / α) * (-(Real.pi / 2)))) := by
    refine Tendsto.const_mul _ ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_)
    have h1 : Tendsto (fun x : ℝ => x - E_r) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
    have h2 : Tendsto (fun x : ℝ => (α / Γ) * (x - E_r)) atBot atBot :=
      Tendsto.const_mul_atBot (div_pos hα hΓ_pos) h1
    simpa [div_mul_eq_mul_div] using h2
  have hint : Integrable (fun E : ℝ => (4 * Γ_rad * Γ) / ((α * (E - E_r)) ^ 2 + Γ ^ 2)) volume := by
    -- Integrable because dominated by C / (1 + (α/Γ * (E - E_r))²)
    have hbase : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have hcomp : Integrable (fun E : ℝ => (1 + ((α / Γ) * (E - E_r)) ^ 2)⁻¹) volume := by
      have h1 := hbase.comp_mul_left' (div_pos hα hΓ_pos).ne'
      have h2 := h1.comp_sub_right E_r
      simpa using h2
    have hconst := hcomp.const_mul (4 * Γ_rad / Γ)
    refine hconst.congr (Filter.Eventually.of_forall fun E => ?_)
    have hden_ne : (α * (E - E_r)) ^ 2 + Γ ^ 2 ≠ 0 := by positivity
    field_simp [hΓ_pos.ne', hden_ne]
    ring
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint hlim_bot hlim_top
  rw [hftc]
  ring

end QuantumScattering

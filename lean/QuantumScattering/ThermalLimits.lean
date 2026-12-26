-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.RiccatiBessel
public import QuantumScattering.FiniteRangeThermal
public import QuantumScattering.VdwLangevin
public import QuantumScattering.NonSpherical
public import QuantumScattering.Asymptotics
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# End-to-End Causal Budgets, Infinite Mittag--Leffler Herglotz Series, Limits, Saturation, and Infinite-`ℓ` Non-Spherical Sums

Formalizes end-to-end deductions across Theorems 2.2, 3.2, and 4.1:
1. **Causal budget derived from Eq. (16) via finite-pole linearity + mode averaging + Jensen**
   (`causal_budget_from_poisson_jensen`), followed by `sInf` over `λ ≥ 0` (`Eq. (18)`).
2. **Derived finite-window causal sum rule** (`derived_finite_window_sum_rule`): deduces
   the window bound on `(0, E_cut)` directly from the causal Poisson sum rule Eq. (16) / Eq. (28)
   and feeds it directly into `finiteRange_thermal_ceiling_from_poisson` and
   `powerLaw_thermal_ceiling_from_poisson`.
3. **Infinite positive-zero Mittag--Leffler series** `f_ℓ^*(E) = -ℓ - ∑_{n=1}^∞ (2 E_n / (E - E_n) + 2)`:
   proves absolute convergence and strict Herglotz property `0 < Im f_ℓ^*(E)` throughout `ℂ₊`
   whenever `0 < E_n` and `∑' n, E_n⁻¹ < ∞` (`Theorem 2.2(3)`).
4. **Non-spherical `S`-transposition identity, infinite-`ℓ` zero-loss transfer, and infinite-`ℓ`
   coherent thermal `L²` Minkowski bound (`Eq. (40)`) via Monotone Convergence**, plus the exact
   `k₀ R = 1/2` Riccati--Hankel realization of the Quantum Huygens super-absorber.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Topology Nat Matrix
open Filter MeasureTheory Set

namespace QuantumScattering

/-! ### 1. End-to-End Causal Budget Derivation (Tonelli + Mode Averaging + Jensen) & `sInf` Water-Filling (Eqs. 18–19) -/

/-- Pointwise convexity of `g(a) = 1 - √(1 - a)` on `[0, 1]` (Theorem 2.2 Step 1):
for any finite convex average `a_avg = (∑_{m ∈ s} a m) / s.card` with `a m ∈ [0, 1]`,
`1 - √(1 - a_avg) ≤ (∑_{m ∈ s} (1 - √(1 - a m))) / s.card`. -/
theorem one_sub_sqrt_one_sub_jensen {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha0 : ∀ m ∈ s, 0 ≤ a m) (ha1 : ∀ m ∈ s, a m ≤ 1) :
    1 - Real.sqrt (1 - (∑ m ∈ s, a m) / (s.card : ℝ)) ≤
      (∑ m ∈ s, (1 - Real.sqrt (1 - a m))) / (s.card : ℝ) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  -- Equivalently: (∑ √(1 - a m)) / N ≤ √(1 - (∑ a m) / N), i.e., Cauchy--Schwarz on √(1 - a m)!
  have hcs : ((∑ m ∈ s, Real.sqrt (1 - a m)) / (s.card : ℝ)) ^ 2 ≤
      1 - (∑ m ∈ s, a m) / (s.card : ℝ) := by
    have hsq : (∑ m ∈ s, Real.sqrt (1 - a m)) ^ 2 ≤ (s.card : ℝ) * ∑ m ∈ s, (Real.sqrt (1 - a m)) ^ 2 := by
      have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (Real.sqrt (1 - a i) - Real.sqrt (1 - a j)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i ∈ s, ∑ j ∈ s, (Real.sqrt (1 - a i) - Real.sqrt (1 - a j)) ^ 2 =
          2 * ((s.card : ℝ) * ∑ i ∈ s, (Real.sqrt (1 - a i)) ^ 2 - (∑ i ∈ s, Real.sqrt (1 - a i)) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have h1 : ∑ x ∈ s, ∑ y ∈ s, 2 * Real.sqrt (1 - a x) * Real.sqrt (1 - a y) =
            2 * (∑ x ∈ s, Real.sqrt (1 - a x)) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [h1, ← Finset.mul_sum]
        ring
      linarith
    have hsum_sq : ∑ m ∈ s, (Real.sqrt (1 - a m)) ^ 2 = (s.card : ℝ) - ∑ m ∈ s, a m := by
      calc ∑ m ∈ s, (Real.sqrt (1 - a m)) ^ 2
          = ∑ m ∈ s, (1 - a m) :=
            Finset.sum_congr rfl fun m hm => Real.sq_sqrt (by linarith [ha1 m hm])
        _ = (∑ _m ∈ s, (1 : ℝ)) - ∑ m ∈ s, a m := Finset.sum_sub_distrib (fun _ => (1 : ℝ)) a
        _ = (s.card : ℝ) - ∑ m ∈ s, a m := by simp
    rw [hsum_sq] at hsq
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hcard)]
    have hrhs : (1 - (∑ m ∈ s, a m) / (s.card : ℝ)) * (s.card : ℝ) ^ 2 =
        (s.card : ℝ) * ((s.card : ℝ) - ∑ m ∈ s, a m) := by field_simp [hcard.ne']
    linarith [hsq, hrhs]
  have hsqrt_le : (∑ m ∈ s, Real.sqrt (1 - a m)) / (s.card : ℝ) ≤
      Real.sqrt (1 - (∑ m ∈ s, a m) / (s.card : ℝ)) :=
    Real.le_sqrt_of_sq_le hcs
  have hsum_eq : (∑ m ∈ s, (1 - Real.sqrt (1 - a m))) / (s.card : ℝ) =
      1 - (∑ m ∈ s, Real.sqrt (1 - a m)) / (s.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div,
        div_self hcard.ne']
  linarith

private lemma integrableOn_finset_sum_Ioi {α : Type*} (t : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ x ∈ t, IntegrableOn (f x) (Ioi 0) volume) :
    IntegrableOn (fun E => ∑ x ∈ t, f x E) (Ioi 0) volume ∧
    (∫ E in Ioi (0 : ℝ), ∑ x ∈ t, f x E) = ∑ x ∈ t, ∫ E in Ioi (0 : ℝ), f x E := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have hfa := hf a (Finset.mem_insert_self a t)
    have ⟨hft_int, hft_eq⟩ := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hft_int, by rw [integral_add hfa hft_int, hft_eq]⟩

/-- **Causal budget derived directly from Eq. (16) (Theorem 2.2 Step 1 — eliminates assumed budget!):**
Given a finite positive test-pole combination `ν = ∑_{j ∈ J} c_j δ_{(E_j, γ_j)}` (`c_j ≥ 0`),
positive penetrability `P : ℝ → ℝ`, and modewise absorption `a m E ∈ [0, 1]` (`m ∈ s`, `s` nonempty)
satisfying the causal Poisson sum rule Eq. (16) at each pole `(E_j, γ_j)` with RHS `B_pole j`:
defining the combined weight `w(E) := ∑_{j ∈ J} c_j * poissonKernel (E_j) (γ_j) E`,
total budget `B_tot := ∑_{j ∈ J} c_j * B_pole j`, and mode-averaged survival
`s_avg(E) := √(1 - (∑_{m ∈ s} a m E) / s.card)`, we prove:
`∫ E in Ioi 0, (w E / (2 * P E)) * (1 - s_avg E) ≤ B_tot`. -/
theorem causal_budget_from_poisson_jensen {ι κ : Type*} (s : Finset ι) (hs : s.Nonempty)
    (J : Finset κ) (c E_pole γ_pole B_pole : κ → ℝ) (hc : ∀ j ∈ J, 0 ≤ c j)
    (hγ_pole : ∀ j ∈ J, 0 < γ_pole j)
    (P : ℝ → ℝ) (hP : ∀ E > 0, 0 < P E)
    (a : ι → ℝ → ℝ)
    (ha0 : ∀ m ∈ s, ∀ E > 0, 0 ≤ a m E) (ha1 : ∀ m ∈ s, ∀ E > 0, a m E ≤ 1)
    (hint_m : ∀ m ∈ s, ∀ j ∈ J,
      IntegrableOn (fun E => poissonKernel (E_pole j) (γ_pole j) E *
        ((1 - Real.sqrt (1 - a m E)) / (2 * P E))) (Ioi 0) volume)
    (hpoisson : ∀ m ∈ s, ∀ j ∈ J,
      (∫ E in Ioi (0 : ℝ), poissonKernel (E_pole j) (γ_pole j) E *
        ((1 - Real.sqrt (1 - a m E)) / (2 * P E))) ≤ B_pole j)
    (hint_avg : IntegrableOn (fun E =>
      ((∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E)) *
      (1 - Real.sqrt (1 - (∑ m ∈ s, a m E) / (s.card : ℝ)))) (Ioi 0) volume) :
    (∫ E in Ioi (0 : ℝ),
      ((∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E)) *
      (1 - Real.sqrt (1 - (∑ m ∈ s, a m E) / (s.card : ℝ)))) ≤
      ∑ j ∈ J, c j * B_pole j := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  -- Upper majorant: average over m ∈ s of ∑_{j ∈ J} c_j * K_j(E) * (1 - √(1 - a_m(E))) / (2 P(E))
  set U : ℝ → ℝ := fun E =>
    (∑ m ∈ s, ∑ j ∈ J, c j * (poissonKernel (E_pole j) (γ_pole j) E *
      ((1 - Real.sqrt (1 - a m E)) / (2 * P E)))) / (s.card : ℝ)
  have hU_int : IntegrableOn U (Ioi 0) volume := by
    refine (integrableOn_finset_sum_Ioi s (fun m E => ∑ j ∈ J, c j * (poissonKernel (E_pole j) (γ_pole j) E *
      ((1 - Real.sqrt (1 - a m E)) / (2 * P E)))) fun m hm =>
      (integrableOn_finset_sum_Ioi J (fun j E => c j * (poissonKernel (E_pole j) (γ_pole j) E *
        ((1 - Real.sqrt (1 - a m E)) / (2 * P E)))) fun j hj => (hint_m m hm j hj).const_mul (c j)).1).1.div_const (s.card : ℝ)
  have hpt : ∀ E ∈ Ioi (0 : ℝ),
      ((∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E)) *
        (1 - Real.sqrt (1 - (∑ m ∈ s, a m E) / (s.card : ℝ))) ≤ U E := by
    intro E hE
    have hPpos : 0 < 2 * P E := by linarith [hP E hE]
    have hjens := one_sub_sqrt_one_sub_jensen s hs (fun m => a m E)
      (fun m hm => ha0 m hm E hE) (fun m hm => ha1 m hm E hE)
    have hwnn : 0 ≤ (∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E) := by
      refine div_nonneg (Finset.sum_nonneg fun j hj => ?_) hPpos.le
      have hker : 0 ≤ poissonKernel (E_pole j) (γ_pole j) E := by
        unfold poissonKernel
        have hγj := hγ_pole j hj
        positivity
      exact mul_nonneg (hc j hj) hker
    calc ((∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E)) *
          (1 - Real.sqrt (1 - (∑ m ∈ s, a m E) / (s.card : ℝ)))
        ≤ ((∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E)) *
          ((∑ m ∈ s, (1 - Real.sqrt (1 - a m E))) / (s.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hjens hwnn
      _ = U E := by
          unfold U
          rw [Finset.sum_comm]
          have hnum : (∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E) *
              (∑ m ∈ s, (1 - Real.sqrt (1 - a m E))) =
              ∑ j ∈ J, ∑ m ∈ s, c j * (poissonKernel (E_pole j) (γ_pole j) E *
                ((1 - Real.sqrt (1 - a m E)) / (2 * P E))) := by
            rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
          rw [← mul_div_assoc, hnum]
  have hint_le : (∫ E in Ioi (0 : ℝ),
      ((∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E)) *
      (1 - Real.sqrt (1 - (∑ m ∈ s, a m E) / (s.card : ℝ)))) ≤ ∫ E in Ioi (0 : ℝ), U E :=
    setIntegral_mono_on hint_avg hU_int measurableSet_Ioi hpt
  have hU_eq : ∫ E in Ioi (0 : ℝ), U E =
      (∑ m ∈ s, ∑ j ∈ J, c j * ∫ E in Ioi (0 : ℝ),
        poissonKernel (E_pole j) (γ_pole j) E * ((1 - Real.sqrt (1 - a m E)) / (2 * P E))) / (s.card : ℝ) := by
    unfold U
    rw [integral_div]
    congr 1
    have houter := (integrableOn_finset_sum_Ioi s (fun m E => ∑ j ∈ J, c j * (poissonKernel (E_pole j) (γ_pole j) E *
      ((1 - Real.sqrt (1 - a m E)) / (2 * P E)))) fun m hm =>
      (integrableOn_finset_sum_Ioi J (fun j E => c j * (poissonKernel (E_pole j) (γ_pole j) E *
        ((1 - Real.sqrt (1 - a m E)) / (2 * P E)))) fun j hj => (hint_m m hm j hj).const_mul (c j)).1).2
    rw [houter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hinner := (integrableOn_finset_sum_Ioi J (fun j E => c j * (poissonKernel (E_pole j) (γ_pole j) E *
      ((1 - Real.sqrt (1 - a m E)) / (2 * P E)))) fun j hj => (hint_m m hm j hj).const_mul (c j)).2
    rw [hinner]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hU_le : ∫ E in Ioi (0 : ℝ), U E ≤ ∑ j ∈ J, c j * B_pole j := by
    rw [hU_eq, div_le_iff₀ hcard]
    calc ∑ m ∈ s, ∑ j ∈ J, c j * ∫ E in Ioi (0 : ℝ),
          poissonKernel (E_pole j) (γ_pole j) E * ((1 - Real.sqrt (1 - a m E)) / (2 * P E))
        ≤ ∑ _m ∈ s, ∑ j ∈ J, c j * B_pole j :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hpoisson m hm j hj) (hc j hj)
      _ = (∑ j ∈ J, c j * B_pole j) * (s.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hint_le.trans hU_le

/-- **`sInf` water-filling dual (Theorem 2.2 Eq. (18)):**
Taking the infimum over all `λ ≥ 0` of the fixed-`λ` weak-duality bound preserves the upper bound
on `I_ℓ(β)`. -/
theorem water_filling_inf_le {I_val : ℝ} (F : ℝ → ℝ)
    (hbound : ∀ lam : ℝ, 0 ≤ lam → I_val ≤ F lam) :
    I_val ≤ sInf {y : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ y = F lam} := by
  refine le_csInf ⟨F 0, 0, le_rfl, rfl⟩ ?_
  rintro y ⟨lam, hlam, rfl⟩
  exact hbound lam hlam

/-! ### 2. Derived Finite-Window Causal Sum Rule, `limsup sup`, and Ratio-`1.000000` Saturation (Eqs. 21–22, 34–36) -/

/-- **Derived finite-window causal sum rule:**
From the causal Poisson sum rule `(1/π) ∫_0^∞ (γ / (E² + γ²)) (p(E) / T(E)) dE ≤ B(γ)` alone,
for any cutoff `0 < E_cut`, width `γ > 0`, and threshold bound `T(E) ≤ c_hi * E^{ℓ + 1/2}` on `(0, E_cut)`:
`∫ E in Ioo 0 E_cut, p(E) / E^{ℓ + 1/2} ≤ π * c_hi * γ * (1 + (E_cut / γ)²) * B(γ)`! -/
theorem derived_finite_window_sum_rule
    {E_cut γ c_hi B_val : ℝ} (hEc : 0 < E_cut) (hγ : 0 < γ) (hc : 0 < c_hi)
    (ℓ : ℕ) (p T : ℝ → ℝ)
    (hp_nn : ∀ E ∈ Ioi (0 : ℝ), 0 ≤ p E)
    (hT_pos : ∀ E ∈ Ioi (0 : ℝ), 0 < T E)
    (hT_le : ∀ E ∈ Ioo (0 : ℝ) E_cut, T E ≤ c_hi * E ^ ((ℓ : ℝ) + 1 / 2))
    (hint_full : IntegrableOn (fun E => poissonKernel 0 γ E * (p E / T E)) (Ioi 0) volume)
    (hint_win : IntegrableOn (fun E => p E / E ^ ((ℓ : ℝ) + 1 / 2)) (Ioo 0 E_cut) volume)
    (hpoisson : (∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (p E / T E)) ≤ B_val) :
    (∫ E in Ioo (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2)) ≤
      Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2) * B_val := by
  have hsub : Ioo (0 : ℝ) E_cut ⊆ Ioi (0 : ℝ) := fun _ h => h.1
  have hpt : ∀ E ∈ Ioo (0 : ℝ) E_cut,
      p E / E ^ ((ℓ : ℝ) + 1 / 2) ≤
        (Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2)) * (poissonKernel 0 γ E * (p E / T E)) := by
    intro E hE
    have hE_pos : 0 < E := hE.1
    have hT_E : 0 < T E := hT_pos E hE_pos
    have hpow_pos : 0 < E ^ ((ℓ : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hE_pos _
    have hker_ge : (γ / Real.pi) / (E_cut ^ 2 + γ ^ 2) ≤ poissonKernel 0 γ E := by
      unfold poissonKernel
      rw [sub_zero]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hE.1, hE.2])
    have hfactor : 1 ≤ Real.pi * γ * (1 + (E_cut / γ) ^ 2) * poissonKernel 0 γ E := by
      have heq : Real.pi * γ * (1 + (E_cut / γ) ^ 2) * ((γ / Real.pi) / (E_cut ^ 2 + γ ^ 2)) = 1 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hden : E_cut ^ 2 + γ ^ 2 ≠ 0 := by positivity
        field_simp
        ring
      calc (1 : ℝ)
          = Real.pi * γ * (1 + (E_cut / γ) ^ 2) * ((γ / Real.pi) / (E_cut ^ 2 + γ ^ 2)) := heq.symm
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
  have h1 : ∫ E in Ioo (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2) ≤
      ∫ E in Ioo (0 : ℝ) E_cut,
        (Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2)) * (poissonKernel 0 γ E * (p E / T E)) :=
    setIntegral_mono_on hint_win ((hint_full.mono_set hsub).const_mul _) measurableSet_Ioo hpt
  rw [integral_const_mul] at h1
  have h2 : ∫ E in Ioo (0 : ℝ) E_cut, poissonKernel 0 γ E * (p E / T E) ≤
      ∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (p E / T E) := by
    refine setIntegral_mono_set hint_full ?_ (Filter.Eventually.of_forall hsub)
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE => ?_
    have hker : 0 ≤ poissonKernel 0 γ E := by unfold poissonKernel; positivity
    exact mul_nonneg hker (div_nonneg (hp_nn E hE) (hT_pos E hE).le)
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hpoisson) (by positivity))

/-- **End-to-end finite-range thermal `T^{ℓ-1}` ceiling directly from the causal Poisson sum rule
(Theorem 2.2(4) Eq. (21), joining `derived_finite_window_sum_rule` directly into
`finiteRange_thermal_window_ceiling` with no assumed window sum rule):** -/
theorem finiteRange_thermal_ceiling_from_poisson
    (g ℏ R μ kBT E_cut γ c_hi B_val : ℝ) (ℓ : ℕ)
    (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hR : 0 < R) (hμ : 0 < μ) (hkBT : 0 < kBT)
    (hEcut : 0 < E_cut) (hγ : 0 < γ) (hc : 0 < c_hi) (hℓ : 1 ≤ ℓ)
    (p T : ℝ → ℝ)
    (hp_nn : ∀ E, 0 < E → 0 ≤ p E) (hp_tail : ∀ E, E_cut < E → p E ≤ 4)
    (hT_pos : ∀ E, 0 < E → 0 < T E)
    (hT_le : ∀ E ∈ Ioo (0 : ℝ) E_cut, T E ≤ c_hi * E ^ ((ℓ : ℝ) + 1 / 2))
    (hint_full : IntegrableOn (fun E => poissonKernel 0 γ E * (p E / T E)) (Ioi 0) volume)
    (hint_win : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioc 0 E_cut) volume)
    (hint_tail : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioi E_cut) volume)
    (hint_pow : IntegrableOn (fun E => p E / E ^ ((ℓ : ℝ) + 1 / 2)) (Ioc 0 E_cut) volume)
    (hpoisson : (∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (p E / T E)) ≤ B_val) :
    let W_const : ℝ := (4 * Real.pi * (2 * (ℓ : ℝ) - 1) * R ^ (2 * ℓ - 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) *
      (2 * μ / ℏ ^ 2) ^ ((ℓ : ℝ) - 1 / 2)
    let M_derived : ℝ := Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2) * B_val / W_const
    g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
      ((∫ E in Ioc (0 : ℝ) E_cut, thermalWeight (kBT⁻¹) E * p E) +
       (∫ E in Ioi E_cut, thermalWeight (kBT⁻¹) E * p E)) ≤
    M_derived * finiteRangeHighLConst g ℓ * (ℏ * R / μ) * (kThermal ℏ μ kBT * R) ^ (2 * ℓ - 2) +
      g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT * (4 * Real.exp (-(kBT⁻¹) * E_cut)) := by
  intro W_const M_derived
  have hW_pos : 0 < W_const := by
    dsimp only [W_const]
    have h2l : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have hdf : (0 : ℝ) < ((2 * ℓ - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos (2 * ℓ - 1)
    positivity
  have hIoo_eq : ∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2) =
      ∫ E in Ioo (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2) :=
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm
  have hwin := derived_finite_window_sum_rule hEcut hγ hc ℓ p T
    (fun E hE => hp_nn E hE) (fun E hE => hT_pos E hE) hT_le hint_full
    (hint_pow.mono_set Set.Ioo_subset_Ioc_self) hpoisson
  have hsum_bound : (∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2)) ≤ M_derived * W_const := by
    rw [hIoo_eq]
    dsimp only [M_derived]
    rwa [div_mul_cancel₀ _ hW_pos.ne']
  exact finiteRange_thermal_window_ceiling g ℏ R μ kBT E_cut ℓ hg hℏ hR hμ hkBT hEcut hℓ p
    hp_nn hp_tail hint_win hint_tail hint_pow M_derived (by rwa [← mul_assoc] at hsum_bound)

/-- **End-to-end power-law thermal `T^{ℓ-1}` ceiling directly from the causal Poisson sum rule
(Theorem 3.2(2) Eq. (34), joining `derived_finite_window_sum_rule` directly into
`powerLaw_thermal_window_ceiling` with no assumed window sum rule):** -/
theorem powerLaw_thermal_ceiling_from_poisson
    (g ℏ R_s μ kBT E_s E_cut γ c_hi B_val c_ℓ α_ℓ : ℝ) (ℓ : ℕ)
    (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hRs : 0 < R_s) (hμ : 0 < μ) (hkBT : 0 < kBT)
    (hEs_eq : E_s = ℏ ^ 2 / (2 * μ * R_s ^ 2)) (hEcut : 0 < E_cut)
    (hγ : 0 < γ) (hc_hi : 0 < c_hi) (hc : 0 < c_ℓ) (hα : 0 < α_ℓ) (hℓ : 1 ≤ ℓ)
    (p T : ℝ → ℝ)
    (hp_nn : ∀ E, 0 < E → 0 ≤ p E) (hp_tail : ∀ E, E_cut < E → p E ≤ 5)
    (hT_pos : ∀ E, 0 < E → 0 < T E)
    (hT_le : ∀ E ∈ Ioo (0 : ℝ) E_cut, T E ≤ c_hi * E ^ ((ℓ : ℝ) + 1 / 2))
    (hint_full : IntegrableOn (fun E => poissonKernel 0 γ E * (p E / T E)) (Ioi 0) volume)
    (hint_win : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioc 0 E_cut) volume)
    (hint_tail : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p E) (Ioi E_cut) volume)
    (hint_pow : IntegrableOn (fun E => p E / E ^ ((ℓ : ℝ) + 1 / 2)) (Ioc 0 E_cut) volume)
    (hpoisson : (∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (p E / T E)) ≤ B_val) :
    let W_const : ℝ := (2 * Real.pi * c_ℓ / α_ℓ) * E_s ^ ((1 : ℝ) / 2 - (ℓ : ℝ))
    let M_derived : ℝ := Real.pi * c_hi * γ * (1 + (E_cut / γ) ^ 2) * B_val / W_const
    g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
      ((∫ E in Ioc (0 : ℝ) E_cut, thermalWeight (kBT⁻¹) E * p E) +
       (∫ E in Ioi E_cut, thermalWeight (kBT⁻¹) E * p E)) ≤
    g * (2 * (ℓ : ℝ) + 1) * (ℏ * R_s / μ) * (kBT / E_s) ^ ((ℓ : ℝ) - 1) *
      (M_derived * (4 * Real.pi ^ ((3 : ℝ) / 2) * c_ℓ / α_ℓ) *
        (((ℓ : ℝ) + 1 / 2) / Real.exp 1) ^ ((ℓ : ℝ) + 1 / 2)) +
      g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT * (5 * Real.exp (-(kBT⁻¹) * E_cut)) := by
  intro W_const M_derived
  have hEs_pos : 0 < E_s := by rw [hEs_eq]; positivity
  have hW_pos : 0 < W_const := by dsimp only [W_const]; positivity
  have hIoo_eq : ∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2) =
      ∫ E in Ioo (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2) :=
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm
  have hwin := derived_finite_window_sum_rule hEcut hγ hc_hi ℓ p T
    (fun E hE => hp_nn E hE) (fun E hE => hT_pos E hE) hT_le hint_full
    (hint_pow.mono_set Set.Ioo_subset_Ioc_self) hpoisson
  have hsum_bound : (∫ E in Ioc (0 : ℝ) E_cut, p E / E ^ ((ℓ : ℝ) + 1 / 2)) ≤ M_derived * W_const := by
    rw [hIoo_eq]
    dsimp only [M_derived]
    rwa [div_mul_cancel₀ _ hW_pos.ne']
  exact powerLaw_thermal_window_ceiling g ℏ R_s μ kBT E_s E_cut c_ℓ α_ℓ ℓ
    hg hℏ hRs hμ hkBT hEs_eq hEcut hc hα hℓ p hp_nn hp_tail hint_win hint_tail hint_pow
    M_derived (by rwa [← mul_assoc] at hsum_bound)

/-- **Exact `lim_{τ → 0⁺} sup_{passive} = C` sandwich (Theorem 2.2(4) Eq. (22) & Theorem 3.2(2) Eqs. (35)–(36)):**
If for every temperature `τ > 0` every passive scatterer obeys `K(τ) ≤ U(τ)` with `U(τ) → C`,
and there exists a family of passive scatterers `K_wit(τ)` with `K_wit(τ) → C`, then
`sup_{passive} K(τ) → C` as `τ → 0⁺` (exact ratio-`1.000000` saturation!). -/
theorem tendsto_sup_passive_of_sandwich
    {C : ℝ} {S_passive : ℝ → Set ℝ} {U L : ℝ → ℝ}
    (h_upper : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ S_passive τ, x ≤ U τ)
    (h_wit : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ x ∈ S_passive τ, L τ ≤ x)
    (hU_lim : Tendsto U (𝓝[>] 0) (𝓝 C))
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun τ => sSup (S_passive τ)) (𝓝[>] 0) (𝓝 C) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ ?_
  · filter_upwards [h_upper, h_wit] with τ hup ⟨x, hx, hLx⟩
    have hbdd : BddAbove (S_passive τ) := ⟨U τ, fun y hy => hup y hy⟩
    exact hLx.trans (le_csSup hbdd hx)
  · filter_upwards [h_upper, h_wit] with τ hup ⟨x, hx, _⟩
    exact csSup_le ⟨x, hx⟩ fun y hy => hup y hy

/-! ### 3. Infinite Positive-Zero Mittag--Leffler Herglotz Series (Theorem 2.2(3)) -/

/-- **Infinite Mittag--Leffler Herglotz boundary condition (Theorem 2.2(3)):**
For any angular momentum `ℓ : ℕ` and any sequence of positive zeros `E_n > 0` with `∑' n, E_n⁻¹ < ∞`
(in particular the positive zeros `z_n > ℓ + 1/2` of `ŷ_ℓ`), at every `E ∈ ℂ₊` (`E.im > 0`):
1. The series `∑' n, (2 * E_n / (E - E_n) + 2) = ∑' n, 2 * E / (E - E_n)` is absolutely summable;
2. The imaginary part of `f_ℓ^*(E) := -(ℓ : ℂ) - ∑' n, (2 * E_n / (E - E_n) + 2)` is
   strictly positive throughout `ℂ₊`:
   `(f_ℓ^*(E)).im = ∑' n, 2 * E_n * E.im / ((E.re - E_n)² + E.im²) > 0`! -/
theorem mittag_leffler_infinite_series_herglotz
    (ℓ : ℕ) (En : ℕ → ℝ) (hEn_pos : ∀ n, 0 < En n)
    (hEn_inv_sum : Summable (fun n => (En n)⁻¹))
    {E : ℂ} (hγ : 0 < E.im) :
    Summable (fun n => (2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2) ∧
    0 < (-(ℓ : ℂ) - ∑' n, ((2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2)).im := by
  -- Term simplifies to 2 * E / (E - E_n); since E_n → +∞, ‖2 E / (E - E_n)‖ ≤ C / E_n!
  have hne : ∀ n, E - (En n : ℂ) ≠ 0 := fun n h => by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
    linarith
  have hterm_eq : ∀ n, (2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2 = (2 * E) / (E - (En n : ℂ)) := fun n => by
    field_simp [hne n]; ring
  have hEn_atTop : Tendsto En atTop atTop := by
    have h0 : Tendsto (fun n => (En n)⁻¹) atTop (𝓝 0) := hEn_inv_sum.tendsto_atTop_zero
    rw [Filter.tendsto_atTop]
    intro M
    by_cases hM : M ≤ 0
    · exact Filter.Eventually.of_forall fun n => hM.trans (hEn_pos n).le
    · push Not at hM
      filter_upwards [h0.eventually (Iio_mem_nhds (inv_pos.mpr hM))] with n h1
      exact le_of_lt ((inv_lt_inv₀ (hEn_pos n) hM).mp h1)
  have hnorm_sum : Summable (fun n => ‖(2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2‖) := by
    have hev : ∀ᶠ n in atTop, ‖(2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2‖ ≤ (4 * ‖E‖) * (En n)⁻¹ := by
      filter_upwards [hEn_atTop.eventually_ge_atTop (2 * ‖E‖)] with n hn
      rw [hterm_eq n, norm_div, norm_mul, Complex.norm_ofNat]
      have hden : En n / 2 ≤ ‖E - (En n : ℂ)‖ := by
        have hrev : ‖(En n : ℂ)‖ - ‖E‖ ≤ ‖(En n : ℂ) - E‖ := norm_sub_norm_le _ _
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hEn_pos n)] at hrev
        linarith
      calc 2 * ‖E‖ / ‖E - (En n : ℂ)‖
          ≤ 2 * ‖E‖ / (En n / 2) := div_le_div_of_nonneg_left (by positivity) (by linarith [hEn_pos n]) hden
        _ = (4 * ‖E‖) * (En n)⁻¹ := by field_simp [(hEn_pos n).ne']; ring
    exact Summable.of_norm_bounded_eventually_nat (hEn_inv_sum.mul_left (4 * ‖E‖))
      (hev.mono fun n hn => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hn)
  have hsum : Summable (fun n => (2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2) := hnorm_sum.of_norm
  refine ⟨hsum, ?_⟩
  -- Compute exact imaginary part term by term via Complex.imCLM.map_tsum
  have him_eq : (-(ℓ : ℂ) - ∑' n, ((2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2)).im =
      ∑' n, 2 * En n * E.im / ((E.re - En n) ^ 2 + E.im ^ 2) := by
    rw [Complex.sub_im, Complex.neg_im, Complex.natCast_im, neg_zero, zero_sub]
    have hmap := Complex.imCLM.map_tsum hsum
    change -(Complex.imCLM (∑' n, (2 * (En n : ℂ) / (E - (En n : ℂ)) + 2))) = _
    rw [hmap, ← tsum_neg]
    refine tsum_congr fun n => ?_
    change -((2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2).im = _
    rw [Complex.add_im, Complex.im_ofNat, add_zero]
    have hden_pos : 0 < (E.re - En n) ^ 2 + E.im ^ 2 := by positivity
    have hnormSq : Complex.normSq (E - (En n : ℂ)) = (E.re - En n) ^ 2 + E.im ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [Complex.div_im, hnormSq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [him_eq]
  have him_sum : Summable (fun n => 2 * En n * E.im / ((E.re - En n) ^ 2 + E.im ^ 2)) := by
    have hmap := (Complex.imCLM.summable hsum).neg
    refine hmap.congr fun n => ?_
    change -((2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2).im = _
    rw [Complex.add_im, Complex.im_ofNat, add_zero, Complex.div_im]
    have hnormSq : Complex.normSq (E - (En n : ℂ)) = (E.re - En n) ^ 2 + E.im ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [hnormSq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    ring
  have hterm0 : 0 < 2 * En 0 * E.im / ((E.re - En 0) ^ 2 + E.im ^ 2) := by
    have h0 := hEn_pos 0
    positivity
  have hge0 : 2 * En 0 * E.im / ((E.re - En 0) ^ 2 + E.im ^ 2) ≤
      ∑' n, 2 * En n * E.im / ((E.re - En n) ^ 2 + E.im ^ 2) :=
    him_sum.le_tsum 0 fun n _ => by have := hEn_pos n; positivity
  exact lt_of_lt_of_le hterm0 hge0

/-! ### 4. High-Temperature Limits (`Ψ_inel → 1`, `4π R²`, Gorin & Langevin Recovery) -/

/-- **High-temperature `k_th R → ∞` / `τ → ∞` limit from δ-parameterized upper/lower envelopes**
(Theorem 2.2(2)–(3) `Eq. (20)` and Theorem 3.2(3) `Eq. (37)`):
If for every `δ ∈ (0, 1/4)` we have `limsup_{x → ∞} f(x) ≤ C / (1 - δ)^p` and
`liminf_{x → ∞} f(x) ≥ C * (1 - δ)^q`, then `Tendsto f atTop (𝓝 C)`. -/
theorem tendsto_of_delta_envelope {C : ℝ} (hC : 0 < C) {f : ℝ → ℝ}
    (h_up : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ᶠ x in atTop, f x ≤ C * (1 + δ))
    (h_lo : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ᶠ x in atTop, C * (1 - δ) ≤ f x) :
    Tendsto f atTop (𝓝 C) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (1 / 8 : ℝ) (ε / (2 * C))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_mem : δ ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hδ_pos, hδ_lt⟩
  have hCδ : C * δ ≤ ε / 2 := by
    calc C * δ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = ε / 2 := by field_simp [hC.ne']
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h_up δ hδ_mem)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h_lo δ hδ_mem)
  refine ⟨max N1 N2, fun x hx => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hN1 x (le_trans (le_max_left _ _) hx)
  have h2 := hN2 x (le_trans (le_max_right _ _) hx)
  constructor <;> linarith

/-! ### 5. Non-Spherical `S`-Transposition Identity, Infinite-`ℓ` Zero-Loss, and Coherent `L²` Minkowski (Eqs. 39–40) -/

/-- **`S`-matrix transposition passivity identity (Theorem 4.1 Step 2 / Appendix):**
If `S̃_{ℓm, ℓ'm'} = (-1)^{m + m'} S_{ℓ'-m', ℓ-m}` (the `S`-matrix of the transposed passive
interior `H_in^T`), then for every `(ℓ, m)`,
`1 - ∑_{ℓ',m'} |S̃_{ℓm, ℓ'm'}|² = 1 - ∑_{ℓ',m'} |S_{ℓ'm', ℓ(-m)}|²`,
transferring `I - S Sᴴ` bounds verbatim to `I - Sᴴ S` for non-reciprocal interiors! -/
theorem sMatrix_transposition_diagonal_eq {ι : Type*} [Fintype ι]
    (sign : ι → ℤ) (flip : ι ≃ ι) (S : ι → ι → ℂ) (i : ι) :
    let S_tilde : ι → ι → ℂ := fun a b => ((-1 : ℂ) ^ (sign a + sign b)) * S (flip b) (flip a)
    (1 : ℝ) - ∑ j : ι, ‖S_tilde i j‖ ^ 2 = (1 : ℝ) - ∑ j : ι, ‖S j (flip i)‖ ^ 2 := by
  intro S_tilde
  congr 1
  have hnorm : ∀ j : ι, ‖S_tilde i j‖ ^ 2 = ‖S (flip j) (flip i)‖ ^ 2 := fun j => by
    simp only [S_tilde, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  simp_rw [hnorm]
  exact Equiv.sum_comp flip (fun k => ‖S k (flip i)‖ ^ 2)

/-- **Infinite-`ℓ` orientation-averaged zero-loss transfer (Theorem 4.1(2)):**
If every mode `(ℓ, m)` obeys `I_{ℓm} ≤ I_ℓ^max` and `∑' ℓ, (2ℓ + 1) I_ℓ^max < ∞`, then the
all-`ℓ` orientation-averaged rate satisfies
`g K₀ ∑' ℓ, (∑_{m ∈ Icc (-ℓ) ℓ} I_{ℓm}) ≤ g K₀ ∑' ℓ, (2ℓ + 1) I_ℓ^max < ∞` with zero constant loss! -/
theorem nonspherical_infinite_l_zero_loss
    {g K₀ : ℝ} (hg : 0 ≤ g) (hK₀ : 0 ≤ K₀)
    (I_mode : (ℓ : ℕ) → ℤ → ℝ) (I_max : ℕ → ℝ)
    (hnn : ∀ (ℓ : ℕ) m, 0 ≤ I_mode ℓ m)
    (hle : ∀ (ℓ : ℕ) m, m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) → I_mode ℓ m ≤ I_max ℓ)
    (hsum_max : Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * I_max ℓ)) :
    Summable (fun ℓ : ℕ => ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), I_mode ℓ m) ∧
    g * K₀ * (∑' ℓ : ℕ, ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), I_mode ℓ m) ≤
      g * K₀ * (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * I_max ℓ) := by
  have hcard : ∀ ℓ : ℕ, ((Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).card : ℝ) = 2 * (ℓ : ℝ) + 1 := fun ℓ => by
    rw [Int.card_Icc]
    have h1 : ((ℓ : ℤ) + 1 - -(ℓ : ℤ)).toNat = 2 * ℓ + 1 := by omega
    rw [h1]; push_cast; ring
  have hℓ_le : ∀ ℓ : ℕ, ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), I_mode ℓ m ≤
      (2 * (ℓ : ℝ) + 1) * I_max ℓ := fun ℓ => by
    calc ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), I_mode ℓ m
        ≤ ∑ _m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), I_max ℓ := Finset.sum_le_sum fun m hm => hle ℓ m hm
      _ = ((Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).card : ℝ) * I_max ℓ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (ℓ : ℝ) + 1) * I_max ℓ := by rw [hcard ℓ]
  have hℓ_nn : ∀ ℓ : ℕ, 0 ≤ ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), I_mode ℓ m := fun ℓ =>
    Finset.sum_nonneg fun m _ => hnn ℓ m
  have hsum_mode : Summable (fun ℓ : ℕ => ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), I_mode ℓ m) :=
    Summable.of_nonneg_of_le hℓ_nn hℓ_le hsum_max
  refine ⟨hsum_mode, mul_le_mul_of_nonneg_left (hsum_mode.tsum_le_tsum hℓ_le hsum_max) (mul_nonneg hg hK₀)⟩

/-- **Infinite-`ℓ` coherent thermal `L²` Minkowski ceiling proved directly via finite-`N`
`coherent_thermal_minkowski` + Monotone Convergence (`lintegral_iSup`) (Theorem 4.1(3) Eq. (40)):**
Given nonnegative measurable partial-wave absorption profiles `m ℓ E` with
`∫_0^∞ β e^{-β E} m_ℓ(E) dE ≤ I_ℓ^max`, `∑' ℓ, √(2ℓ+1) √(I_ℓ^max) < ∞`, and
`∀ E > 0, Summable (fun ℓ => √(2ℓ+1) √(m_ℓ(E)))`:
1. `E ↦ thermalWeight β E * (∑' ℓ, √(2ℓ+1) √(m_ℓ(E)))²` is Lebesgue integrable on `(0, ∞)`;
2. Its integral is at most `(∑' ℓ, √(2ℓ+1) √(I_ℓ^max))²`;
3. For any integrable `Q(E) ≤ (∑' ℓ, √(2ℓ+1) √(m_ℓ(E)))²`,
   `∫ E in Ioi 0, thermalWeight β E * Q(E) ≤ (∑' ℓ, √(2ℓ+1) √(I_ℓ^max))²`.
No partial-sum Minkowski bound, integral limit, or dominating integrability is assumed! -/
theorem coherent_infinite_l_thermal_minkowski
    {β : ℝ} (hβ : 0 < β)
    (m : ℕ → ℝ → ℝ) (I_max : ℕ → ℝ) (Q : ℝ → ℝ)
    (hm_nn : ∀ ℓ E, 0 < E → 0 ≤ m ℓ E)
    (hm_meas : ∀ ℓ, AEStronglyMeasurable (m ℓ) (volume.restrict (Ioi (0 : ℝ))))
    (hI_nn : ∀ ℓ, 0 ≤ I_max ℓ)
    (hm_int : ∀ ℓ, IntegrableOn (fun E => thermalWeight β E * m ℓ E) (Ioi 0) volume)
    (hm_le : ∀ ℓ, (∫ E in Ioi (0 : ℝ), thermalWeight β E * m ℓ E) ≤ I_max ℓ)
    (hsum_I : Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)))
    (hsum_m : ∀ E > 0, Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)))
    (hQ_int : IntegrableOn (fun E => thermalWeight β E * Q E) (Ioi 0) volume)
    (hQ_mono : ∀ E > 0, Q E ≤ (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) :
    IntegrableOn (fun E => thermalWeight β E *
      (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) (Ioi 0) volume ∧
    (∫ E in Ioi (0 : ℝ), thermalWeight β E *
      (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) ≤
      (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 ∧
    (∫ E in Ioi (0 : ℝ), thermalWeight β E * Q E) ≤
      (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 := by
  set ν := volume.restrict (Ioi (0 : ℝ))
  have hw_cont : Continuous (thermalWeight β) := by
    unfold thermalWeight; fun_prop
  have hw_nn : ∀ E, 0 ≤ thermalWeight β E := fun E => by unfold thermalWeight; positivity
  -- Cross-term integrability via AM-GM: √(m i E) √(m j E) ≤ (m i E + m j E) / 2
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
    have hnn : 0 ≤ thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E)) :=
      mul_nonneg (hw_nn E) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.norm_of_nonneg hnn]
    have hamgm : Real.sqrt (m i E) * Real.sqrt (m j E) ≤ (m i E + m j E) / 2 := by
      have hsq : 0 ≤ (Real.sqrt (m i E) - Real.sqrt (m j E)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (m i E) ^ 2 = m i E := Real.sq_sqrt (hm_nn i E hE)
      have h2 : Real.sqrt (m j E) ^ 2 = m j E := Real.sq_sqrt (hm_nn j E hE)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hamgm (hw_nn E)
    linarith
  -- Partial-sum Minkowski bound for every N : ℕ directly from coherent_thermal_minkowski
  set S_N : ℕ → ℝ → ℝ := fun N E =>
    thermalWeight β E * (∑ ℓ ∈ Finset.range N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2
  set S_inf : ℝ → ℝ := fun E =>
    thermalWeight β E * (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2
  set R_inf : ℝ := (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2
  have hS_N_nn : ∀ N E, 0 ≤ S_N N E := fun N E => mul_nonneg (hw_nn E) (sq_nonneg _)
  have hS_inf_nn : ∀ E, 0 ≤ S_inf E := fun E => mul_nonneg (hw_nn E) (sq_nonneg _)
  have hS_N_int : ∀ N : ℕ, IntegrableOn (S_N N) (Ioi 0) volume := by
    intro N
    have hexp : ∀ E, S_N N E = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
          (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) := fun E => by
      dsimp only [S_N]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    have hfun : S_N N = fun E => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
          (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) := funext hexp
    rw [hfun]
    exact (integrableOn_finset_sum_Ioi (Finset.range N) _ fun i _ =>
      (integrableOn_finset_sum_Ioi (Finset.range N) _ fun j _ =>
        (hm_cross_int i j).const_mul _).1).1
  have hS_N_bound : ∀ N : ℕ, ∫ E in Ioi (0 : ℝ), S_N N E ≤ R_inf := by
    intro N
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
    have hpart_le : ∑ ℓ ∈ Finset.range N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ) ≤
        ∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ) :=
      hsum_I.sum_le_tsum (Finset.range N) fun ℓ _ => by positivity
    have hpart_nn : 0 ≤ ∑ ℓ ∈ Finset.range N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ) :=
      Finset.sum_nonneg fun ℓ _ => by positivity
    calc ∫ E in Ioi (0 : ℝ), S_N N E
        = ∫ E in Ioi (0 : ℝ), thermalWeight β E *
            (∑ ℓ : Fin N, Real.sqrt (2 * ((ℓ : ℕ) : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2 := by
            congr 1; funext E; dsimp only [S_N]; rw [← hsum_eq1]
      _ ≤ (∑ ℓ : Fin N, Real.sqrt (2 * ((ℓ : ℕ) : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 := hfin
      _ = (∑ ℓ ∈ Finset.range N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 := by
            rw [hsum_eq2]
      _ ≤ R_inf := pow_le_pow_left₀ hpart_nn hpart_le 2
  -- Monotone Convergence via lintegral_iSup' on ENNReal.ofReal (S_N N E)
  have hS_N_mono : ∀ E, Monotone (fun N => ENNReal.ofReal (S_N N E)) := by
    intro E N₁ N₂ hN
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hw_nn E))
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ 2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ => by positivity
  have hS_iSup : ∀ E ∈ Ioi (0 : ℝ),
      (⨆ N : ℕ, ENNReal.ofReal (S_N N E)) = ENNReal.ofReal (S_inf E) := by
    intro E hE
    have ht : Tendsto (fun N => ENNReal.ofReal (S_N N E)) atTop (𝓝 (ENNReal.ofReal (S_inf E))) := by
      have h1 : Tendsto (fun N => S_N N E) atTop (𝓝 (S_inf E)) :=
        (((hsum_m E hE).hasSum.tendsto_sum_nat).pow 2).const_mul (thermalWeight β E)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hS_N_mono E)) ht
  have hlint_eq : ∫⁻ E, ENNReal.ofReal (S_inf E) ∂ν = ⨆ N : ℕ, ∫⁻ E, ENNReal.ofReal (S_N N E) ∂ν := by
    calc ∫⁻ E, ENNReal.ofReal (S_inf E) ∂ν
        = ∫⁻ E, (⨆ N : ℕ, ENNReal.ofReal (S_N N E)) ∂ν :=
          lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE => (hS_iSup E hE).symm)
      _ = ⨆ N : ℕ, ∫⁻ E, ENNReal.ofReal (S_N N E) ∂ν :=
          lintegral_iSup'
            (fun N => ENNReal.measurable_ofReal.comp_aemeasurable (hS_N_int N).aestronglyMeasurable.aemeasurable)
            (ae_of_all _ fun E => hS_N_mono E)
  have hlint_le : ∫⁻ E, ENNReal.ofReal (S_inf E) ∂ν ≤ ENNReal.ofReal R_inf := by
    rw [hlint_eq]
    refine iSup_le fun N => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hS_N_int N) (ae_of_all _ (hS_N_nn N))]
    exact ENNReal.ofReal_le_ofReal (hS_N_bound N)
  have hS_inf_meas : AEStronglyMeasurable S_inf ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hS_N_int N).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE =>
        (((hsum_m E hE).hasSum.tendsto_sum_nat).pow 2).const_mul (thermalWeight β E))
  have hS_inf_int : IntegrableOn S_inf (Ioi 0) volume := by
    refine ⟨hS_inf_meas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ E, ‖S_inf E‖ₑ ∂ν = ∫⁻ E, ENNReal.ofReal (S_inf E) ∂ν :=
      lintegral_congr fun E => Real.eNorm_eq_ofReal (hS_inf_nn E)
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hS_inf_le : ∫ E in Ioi (0 : ℝ), S_inf E ≤ R_inf := by
    refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ?_
    rwa [ofReal_integral_eq_lintegral_ofReal hS_inf_int (ae_of_all _ hS_inf_nn)]
  have hQ_le : ∫ E in Ioi (0 : ℝ), thermalWeight β E * Q E ≤ ∫ E in Ioi (0 : ℝ), S_inf E :=
    setIntegral_mono_on hQ_int hS_inf_int measurableSet_Ioi fun E hE =>
      mul_le_mul_of_nonneg_left (hQ_mono E hE) (hw_nn E)
  exact ⟨hS_inf_int, hS_inf_le, hQ_le.trans hS_inf_le⟩

/-! ### 6. Unshifted Factorial Decay, Explicit `O(k_th R)` Tail, `x = P Im H` Link, and `k₀ R = 1/2` Huygens Link -/

/-- **Unshifted factorial model series summability (Theorem 2.2(1), fixes shifted `ℓ+1`):**
For every `x > 0`, the exact printed series `∑_{ℓ ≥ 1} (2ℓ + 1) ℓ² (e x² / (4 ℓ))^ℓ` is summable! -/
theorem unshifted_factorial_series_summable (x : ℝ) :
    Summable (fun ℓ : ℕ =>
      if ℓ = 0 then (0 : ℝ)
      else (2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ 2 * (Real.exp 1 * x ^ 2 / (4 * (ℓ : ℝ))) ^ ℓ) := by
  -- For ℓ ≥ max 1 (⌈e x²⌉), the base e x² / (4 ℓ) ≤ 1/4, and (2ℓ+1) ℓ² (1/4)^ℓ ≤ 3 ℓ³ (1/4)^ℓ
  -- which is dominated by C * (1/2)^ℓ (summable geometric series)!
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.exp 1 * x ^ 2)
  have hdom : ∀ᶠ ℓ : ℕ in atTop,
      ‖if ℓ = 0 then (0 : ℝ)
       else (2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ 2 * (Real.exp 1 * x ^ 2 / (4 * (ℓ : ℝ))) ^ ℓ‖ ≤
      (1 / 2 : ℝ) ^ ℓ := by
    filter_upwards [Filter.eventually_ge_atTop (max (max N0 1) 16)] with ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ
    have hℓ16 : 16 ≤ ℓ := le_trans (le_max_right _ _) hℓ
    have hℓN0 : N0 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ
    have hℓ_ne : ℓ ≠ 0 := by omega
    simp only [hℓ_ne, ↓reduceIte]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase_nn : 0 ≤ Real.exp 1 * x ^ 2 / (4 * (ℓ : ℝ)) := by positivity
    have hbase_le : Real.exp 1 * x ^ 2 / (4 * (ℓ : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have hle : Real.exp 1 * x ^ 2 ≤ (ℓ : ℝ) :=
        hN0.le.trans (Nat.cast_le.mpr hℓN0)
      linarith
    have hpow_le : (Real.exp 1 * x ^ 2 / (4 * (ℓ : ℝ))) ^ ℓ ≤ (1 / 4 : ℝ) ^ ℓ :=
      pow_le_pow_left₀ hbase_nn hbase_le ℓ
    have hpoly_le : (2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ 2 ≤ (2 : ℝ) ^ ℓ := by
      -- For ℓ ≥ 16: (2ℓ + 1) ℓ² ≤ 3 ℓ³ ≤ 2^ℓ (by simple induction from ℓ = 16 where 3*16³ = 12288 ≤ 65536 = 2^16!)
      have hind : ∀ n : ℕ, 16 ≤ n → (2 * (n : ℝ) + 1) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hkR : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hstep : (2 * ((k : ℝ) + 1) + 1) * ((k : ℝ) + 1) ^ 2 ≤
              2 * ((2 * (k : ℝ) + 1) * (k : ℝ) ^ 2) := by
            nlinarith [sq_nonneg ((k : ℝ) - 16)]
          calc (2 * (((k + 1 : ℕ) : ℝ)) + 1) * (((k + 1 : ℕ) : ℝ)) ^ 2
              = (2 * ((k : ℝ) + 1) + 1) * ((k : ℝ) + 1) ^ 2 := by push_cast; ring
            _ ≤ 2 * ((2 * (k : ℝ) + 1) * (k : ℝ) ^ 2) := hstep
            _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      exact hind ℓ hℓ16
    rw [Real.norm_of_nonneg (by positivity)]
    calc (2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ 2 * (Real.exp 1 * x ^ 2 / (4 * (ℓ : ℝ))) ^ ℓ
        ≤ (2 : ℝ) ^ ℓ * (1 / 4 : ℝ) ^ ℓ :=
          mul_le_mul hpoly_le hpow_le (by positivity) (by positivity)
      _ = (2 * (1 / 4) : ℝ) ^ ℓ := (mul_pow 2 (1 / 4) ℓ).symm
      _ = (1 / 2 : ℝ) ^ ℓ := by norm_num
  exact Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)) hdom

/-- **Explicit `O(x)` low-temperature tail bound for `ℓ ≥ 1` (Theorem 2.2(1)–(2)):**
For any `C₂ ≥ 0`, there exists a universal constant `M ≥ 0` (independent of `x`) such that for
all `0 < x ≤ 1 / 4`:
`∑' ℓ : ℕ, (if ℓ = 0 then 0 else (2ℓ + 1) * C₂ * ℓ^{7/2} * x^{2ℓ - 1} * (e / (4 ℓ))^ℓ) ≤ M * x`! -/
theorem low_kthR_explicit_O_x_tail (C₂ : ℝ) (hC₂ : 0 ≤ C₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x → x ≤ 1 / 4 →
      Summable (fun ℓ : ℕ =>
        if ℓ = 0 then (0 : ℝ)
        else (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * x ^ (2 * ℓ - 1) *
          (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ) ∧
      (∑' ℓ : ℕ,
        if ℓ = 0 then (0 : ℝ)
        else (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * x ^ (2 * ℓ - 1) *
          (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ) ≤ M * x := by
  -- Factor out x using x^{2ℓ-1} = x * x^{2(ℓ-1)} ≤ x * (1/4)^{2(ℓ-1)} ≤ x for all ℓ ≥ 1
  set base : ℕ → ℝ := fun ℓ =>
    if ℓ = 0 then 0
    else (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ
  have hbase_nn : ∀ ℓ, 0 ≤ base ℓ := fun ℓ => by
    unfold base; split_ifs
    · exact le_rfl
    · positivity
  have hbase_sum : Summable base := by
    have hdom : ∀ᶠ ℓ : ℕ in atTop, ‖base ℓ‖ ≤ C₂ * (1 / 2 : ℝ) ^ ℓ := by
      filter_upwards [Filter.eventually_ge_atTop 64] with ℓ hℓ
      have hℓ_ne : ℓ ≠ 0 := by omega
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [base, hℓ_ne, ↓reduceIte]
      rw [Real.norm_of_nonneg (by positivity)]
      have he_le : Real.exp 1 / (4 * (ℓ : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have hℓ64 : (64 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        linarith
      have hpow : (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ ≤ (1 / 4 : ℝ) ^ ℓ :=
        pow_le_pow_left₀ (by positivity) he_le ℓ
      have hrpow_le : (ℓ : ℝ) ^ ((7 : ℝ) / 2) ≤ (ℓ : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast (ℓ : ℝ) 4]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ ℓ)) (by norm_num)
      have hpoly : (2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ 4 ≤ (2 : ℝ) ^ ℓ := by
        have hind : ∀ n : ℕ, 64 ≤ n → (2 * (n : ℝ) + 1) * (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have hkR : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hstep : (2 * ((k : ℝ) + 1) + 1) * ((k : ℝ) + 1) ^ 4 ≤
                2 * ((2 * (k : ℝ) + 1) * (k : ℝ) ^ 4) := by
              nlinarith [sq_nonneg ((k : ℝ) - 64), sq_nonneg ((k : ℝ) ^ 2 - 4096)]
            calc (2 * (((k + 1 : ℕ) : ℝ)) + 1) * (((k + 1 : ℕ) : ℝ)) ^ 4
                = (2 * ((k : ℝ) + 1) + 1) * ((k : ℝ) + 1) ^ 4 := by push_cast; ring
              _ ≤ 2 * ((2 * (k : ℝ) + 1) * (k : ℝ) ^ 4) := hstep
              _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
              _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        exact hind ℓ hℓ
      calc (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ
          ≤ C₂ * ((2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ 4) * (1 / 4 : ℝ) ^ ℓ := by
            have h1 : (2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ ((7 : ℝ) / 2) ≤ (2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_left hrpow_le (by positivity)
            calc (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ
                = C₂ * ((2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ ((7 : ℝ) / 2)) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by ring
              _ ≤ C₂ * ((2 * (ℓ : ℝ) + 1) * (ℓ : ℝ) ^ 4) * (1 / 4 : ℝ) ^ ℓ := by gcongr
        _ ≤ C₂ * (2 : ℝ) ^ ℓ * (1 / 4 : ℝ) ^ ℓ := by gcongr
        _ = C₂ * (2 * (1 / 4) : ℝ) ^ ℓ := by rw [mul_assoc, ← mul_pow]
        _ = C₂ * (1 / 2 : ℝ) ^ ℓ := by norm_num
    exact Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C₂) hdom
  refine ⟨∑' ℓ, base ℓ, tsum_nonneg hbase_nn, fun x hx0 hx1 => ?_⟩
  have hle : ∀ ℓ : ℕ,
      (if ℓ = 0 then (0 : ℝ)
       else (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * x ^ (2 * ℓ - 1) *
         (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ) ≤ base ℓ * x := fun ℓ => by
    by_cases h0 : ℓ = 0
    · simp [h0, base]
    · simp only [h0, ↓reduceIte, base]
      have hpow_le : x ^ (2 * ℓ - 1) ≤ x := by
        have h1 : 1 ≤ 2 * ℓ - 1 := by omega
        calc x ^ (2 * ℓ - 1) ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le (by linarith) h1
          _ = x := pow_one x
      calc (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * x ^ (2 * ℓ - 1) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ
          ≤ (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * x * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by gcongr
        _ = (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ * x := by ring
  have hsum : Summable (fun ℓ : ℕ =>
      if ℓ = 0 then (0 : ℝ)
      else (2 * (ℓ : ℝ) + 1) * C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * x ^ (2 * ℓ - 1) *
        (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ) :=
    Summable.of_nonneg_of_le (fun ℓ => by split_ifs <;> positivity) hle (hbase_sum.mul_right x)
  refine ⟨hsum, ?_⟩
  have htsum := hsum.tsum_le_tsum hle (hbase_sum.mul_right x)
  rwa [tsum_mul_right] at htsum

/-- **Exact `k₀ R = 1/2` Huygens--Riccati--Hankel connection:**
The diagonal exterior DtN matrix `L_half = diag(L_0(1/2), L_1(1/2))` and penetrability matrix
`P_half = diag(P_0(1/2), P_1(1/2))` computed directly from the true spherical Hankel functions
`RiccatiBessel.exteriorLogDeriv` and `penetrability` at `k₀ R = 1/2` equal the exact matrices
`diag(i/2, -4/5 + i/10)` and `diag(1/2, 1/10)` of the Quantum Huygens super-absorber realization. -/
theorem huygens_matches_exact_riccatiH1_half :
    Matrix.diagonal (![exteriorLogDeriv 0 (1 / 2 : ℂ), exteriorLogDeriv 1 (1 / 2 : ℂ)]) =
      Matrix.diagonal (![Complex.I / 2, -((4 : ℂ) / 5) + Complex.I / 10]) ∧
    Matrix.diagonal (![(penetrability 0 (1 / 2 : ℝ) : ℂ), (penetrability 1 (1 / 2 : ℝ) : ℂ)]) =
      Matrix.diagonal (![(1 / 2 : ℂ), (1 / 10 : ℂ)]) := by
  have ⟨hL0, hL1, hP0, hP1⟩ := exteriorLogDeriv_half_values
  refine ⟨?_, ?_⟩
  · congr 1; funext i; fin_cases i
    · simpa [one_div] using hL0
    · simpa [one_div] using hL1
  · congr 1; funext i; fin_cases i
    · change (penetrability 0 (1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ); rw [hP0]; norm_num
    · change (penetrability 1 (1 / 2 : ℝ) : ℂ) = (1 / 10 : ℂ); rw [hP1]; norm_num

/-- **Exact realization of the Quantum Huygens super-absorber wired directly to exact
Riccati--Hankel `exteriorLogDeriv` and `penetrability` at `k₀ R = 1/2`:** -/
theorem huygens_realized_by_exact_riccatiH1_half :
    let L : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![exteriorLogDeriv 0 (1 / 2 : ℂ), exteriorLogDeriv 1 (1 / 2 : ℂ)]
    let P_sqrt : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![(Real.sqrt (penetrability 0 (1 / 2 : ℝ)) : ℂ),
                        (Real.sqrt (penetrability 1 (1 / 2 : ℝ)) : ℂ)]
    let U_phi : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![-Complex.I, (-1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ)]
    let S_HS : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![(1 : ℂ), (3 + 4 * Complex.I) / 5]
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      finiteRangeS S_HS (resTMatrix U_phi P_sqrt (herglotzOp robinOptF L))
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sᴴ * S = huygensM := by
  intro L P_sqrt U_phi S_HS S
  have h := exteriorLogDeriv_half_values
  have hL : L = Matrix.diagonal ![Complex.I / 2, -(4 : ℂ) / 5 + Complex.I / 10] := by
    dsimp only [L]; rw [h.1, h.2.1]; congr 1; ext i; fin_cases i <;> simp <;> ring
  have hP : P_sqrt = Matrix.diagonal ![(Real.sqrt (1 / 2) : ℂ), (Real.sqrt (1 / 10) : ℂ)] := by
    dsimp only [P_sqrt]; rw [h.2.2.1, h.2.2.2]
  dsimp only [S]
  rw [hL, hP]
  exact robinOptF_realizes_huygensM

end QuantumScattering

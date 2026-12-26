-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.MatrixLoewner
public import QuantumScattering.HerglotzPoisson
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Theorem 3.1 (`Theorem 3.1`): Exact Finite-`R₀` Shifted Cayley--Schur and Weyl Limit-Circle Carathéodory Law

Proves all four parts of Theorem 3.1:
1. Exact finite-`R₀` Schur contractivity `‖R_in‖_op ≤ 1` (proved in `MatrixLoewner.lean`),
   strict exterior contractivity `r_ℓ = |ρ_{ext,ℓ}| < 1` for `Im L > 0`, Carathéodory bound
   `0 < Re G_ℓ = (1 - |w|²) / |1 - w|² ≤ (1 + r_ℓ) / (1 - r_ℓ)`, and `a_lin = 0`.
2. Exact Fabry--Pérot identity `(1 - |S_ℓ|²) + |S_ℓ - S_ℓ^univ|² = T_ℓ Re G_ℓ` (Eq. (17)) and
   one-line reverse-triangle nonlinear bound
   `Re G_ℓ ≥ (1 + r_ℓ² - 2 r_ℓ √(1 - a_ℓ)) / (1 - r_ℓ²) = (1 - r_ℓ)/(1 + r_ℓ) + (2 r_ℓ / T_ℓ)(1 - √(1 - a_ℓ))`
   (Eq. (18)), together with exact equality characterization (`w ∈ ℝ` and `w ≤ r_ℓ²`).
3. Exact finite-`R₀` causal Poisson sum rule (Eq. (19)).
4. Weyl limit-circle `R₀ → 0⁺` algebraic cancellation of the `s/4` amplitude-derivative shift,
   phase-absorption contractivity `|e^{2i Φ_s(R₀)} ρ_in| = |ρ_in| ≤ 1`, and strict limit-circle
   inequality `r_ℓ^{(s)}(E) = |c₊^{(s)}(E) / c₋^{(s)}(E)| < 1` from Green's identity.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Topology
open Filter MeasureTheory Set

namespace QuantumScattering

/-! ### Part 1: Strict Exterior Contractivity and Carathéodory Bound -/

/-- **Theorem 3.1 Part 1 / Step 1 (Strict scalar exterior Cayley--Schur contractivity):**
For `Im L > 0`, any real shift `s`, and `c₀ > 0`, the denominator `(L - s/4) + i c₀` is nonzero
and `|ρ_ext| = |((L - s/4) - i c₀) / ((L - s/4) + i c₀)| < 1` strictly. -/
theorem powerLaw_exterior_strict_contraction (L : ℂ) (hL : 0 < L.im) (s : ℝ) {c₀ : ℝ}
    (hc₀ : 0 < c₀) :
    ((L - (s / 4 : ℝ)) + Complex.I * (c₀ : ℂ)) ≠ 0 ∧
    ‖shiftedCayleyExtScalar L s c₀‖ < 1 := by
  set z : ℂ := L - (s / 4 : ℝ)
  have hz_im : 0 < z.im := by simpa [z] using hL
  set den : ℂ := z + Complex.I * (c₀ : ℂ)
  set num : ℂ := z - Complex.I * (c₀ : ℂ)
  have hden_im : 0 < den.im := by
    simp [den]; linarith
  have hden_ne : den ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  refine ⟨hden_ne, ?_⟩
  unfold shiftedCayleyExtScalar
  change ‖num / den‖ < 1
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
  have hsq : ‖num‖ ^ 2 < ‖den‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
    simp only [num, den, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith
  nlinarith [norm_nonneg num, norm_nonneg den]

/-- **Theorem 3.1 Part 1 / Step 2 (Carathéodory real-part identity & upper bound):**
For `|ρ_in| ≤ 1` and `|ρ_ext| = r < 1`, setting `w = ρ_in ρ_ext`, we have `1 - w ≠ 0` and
`0 < Re((1 + w) / (1 - w)) = (1 - |w|²) / |1 - w|² ≤ (1 + r) / (1 - r)`. -/
theorem powerLaw_caratheodory_re_bound (ρ_in ρ_ext : ℂ)
    (hin : ‖ρ_in‖ ≤ 1) (hext : ‖ρ_ext‖ < 1) :
    let w := ρ_in * ρ_ext
    let r := ‖ρ_ext‖
    1 - w ≠ 0 ∧
    (caratheodoryScalar ρ_in ρ_ext).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 ∧
    0 < (caratheodoryScalar ρ_in ρ_ext).re ∧
    (caratheodoryScalar ρ_in ρ_ext).re ≤ (1 + r) / (1 - r) := by
  intro w r
  have hw_le_r : ‖w‖ ≤ r := by
    dsimp only [w, r]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hin
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hw_le_r hext
  have h1mw_ne : 1 - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
    rw [hw1, norm_one] at hw_lt
    exact lt_irrefl 1 hw_lt
  have hre : (caratheodoryScalar ρ_in ρ_ext).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    unfold caratheodoryScalar
    change ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hden_pos : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1mw_ne)
  have hpos : 0 < (caratheodoryScalar ρ_in ρ_ext).re := by
    rw [hre]
    exact div_pos (by nlinarith [norm_nonneg w]) hden_pos
  have hle : (caratheodoryScalar ρ_in ρ_ext).re ≤ (1 + r) / (1 - r) := by
    rw [hre]
    have htri : 1 - ‖w‖ ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      simpa using this
    have h1mw_pos : 0 < 1 - ‖w‖ := by linarith
    have hsq : (1 - ‖w‖) ^ 2 ≤ ‖1 - w‖ ^ 2 := by nlinarith
    have h1 : (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 :=
      div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w]) (sq_pos_of_pos h1mw_pos) hsq
    have h2 : (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 = (1 + ‖w‖) / (1 - ‖w‖) := by
      have hne : (1 - ‖w‖ : ℝ) ≠ 0 := h1mw_pos.ne'
      field_simp [hne]; ring
    have h3 : (1 + ‖w‖) / (1 - ‖w‖) ≤ (1 + r) / (1 - r) := by
      rw [div_le_div_iff₀ h1mw_pos (by linarith)]
      nlinarith
    linarith
  exact ⟨h1mw_ne, hre, hpos, hle⟩

/-! ### Part 2: Exact Fabry--Pérot Identity & Reverse-Triangle Nonlinear Sharpening (Eqs. (17)–(18)) -/

/-- **Theorem 3.1 Step 3 (Deriving Fabry--Pérot `S` directly from scalar DtN matching):**
Given `F, L : ℂ`, `s : ℝ`, `c₀ > 0` with `0 ≤ F.im` and `0 < L.im`, let
`ρ_in = ((F + s/4) - i c₀) / ((F + s/4) + i c₀)` and `ρ_ext = shiftedCayleyExtScalar L s c₀`.
Then `F + L ≠ 0`, `1 - ρ_ext ≠ 0`, `1 - ρ_in * ρ_ext ≠ 0`, `‖(1 - ρ_ext) / (1 - starRingEnd ℂ ρ_ext)‖ = 1`,
and `(F + starRingEnd ℂ L) / (F + L) = fabryPerotS ((1 - ρ_ext) / (1 - starRingEnd ℂ ρ_ext)) ρ_in ρ_ext`. -/
theorem powerLaw_fabry_perot_from_dtn (F L : ℂ) (hF : 0 ≤ F.im) (hL : 0 < L.im)
    (s : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    let ρ_in : ℂ := ((F + (s / 4 : ℝ)) - Complex.I * (c₀ : ℂ)) /
      ((F + (s / 4 : ℝ)) + Complex.I * (c₀ : ℂ))
    let ρ_ext : ℂ := shiftedCayleyExtScalar L s c₀
    let e_phase : ℂ := (1 - ρ_ext) / (1 - starRingEnd ℂ ρ_ext)
    F + L ≠ 0 ∧ 1 - ρ_ext ≠ 0 ∧ 1 - ρ_in * ρ_ext ≠ 0 ∧ ‖e_phase‖ = 1 ∧
    (F + starRingEnd ℂ L) / (F + L) = fabryPerotS e_phase ρ_in ρ_ext := by
  intro ρ_in ρ_ext e_phase
  have hFL_ne : F + L ≠ 0 := by
    intro h0; have := congr_arg Complex.im h0; simp at this; linarith
  have hFin_den : (F + (s / 4 : ℝ)) + Complex.I * (c₀ : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.im h0; simp at this; linarith
  have hExt_den : (L - (s / 4 : ℝ)) + Complex.I * (c₀ : ℂ) ≠ 0 :=
    (powerLaw_exterior_strict_contraction L hL s hc₀).1
  have hr_lt : ‖ρ_ext‖ < 1 := (powerLaw_exterior_strict_contraction L hL s hc₀).2
  have h1mext : 1 - ρ_ext ≠ 0 := by
    intro h0; have h1 : ρ_ext = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hr_lt; linarith
  have hin_le : ‖ρ_in‖ ≤ 1 := by
    dsimp only [ρ_in]
    rw [norm_div, div_le_one (norm_pos_iff.mpr hFin_den)]
    have hsq : ‖(F + (s / 4 : ℝ)) - Complex.I * (c₀ : ℂ)‖ ^ 2 ≤
        ‖(F + (s / 4 : ℝ)) + Complex.I * (c₀ : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, zero_add]
      nlinarith
    nlinarith [norm_nonneg ((F + (s / 4 : ℝ)) - Complex.I * (c₀ : ℂ)),
      norm_nonneg ((F + (s / 4 : ℝ)) + Complex.I * (c₀ : ℂ))]
  have h1mw : 1 - ρ_in * ρ_ext ≠ 0 := (powerLaw_caratheodory_re_bound ρ_in ρ_ext hin_le hr_lt).1
  have he_norm : ‖e_phase‖ = 1 := by
    dsimp only [e_phase]
    rw [norm_div, show 1 - starRingEnd ℂ ρ_ext = starRingEnd ℂ (1 - ρ_ext) by simp,
      Complex.norm_conj, div_self (norm_ne_zero_iff.mpr h1mext)]
  have hconj_den : (starRingEnd ℂ L - (s / 4 : ℝ)) - Complex.I * (c₀ : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.im h0; simp at this; linarith
  have hstar_ext : starRingEnd ℂ ρ_ext =
      ((starRingEnd ℂ L - (s / 4 : ℝ)) + Complex.I * (c₀ : ℂ)) /
        ((starRingEnd ℂ L - (s / 4 : ℝ)) - Complex.I * (c₀ : ℂ)) := by
    dsimp only [ρ_ext, shiftedCayleyExtScalar]
    simp only [map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  refine ⟨hFL_ne, h1mext, h1mw, he_norm, ?_⟩
  have halg : ∀ (a b cb k : ℂ),
      a + b ≠ 0 → a + k ≠ 0 → b + k ≠ 0 → cb - k ≠ 0 → k ≠ 0 →
      (a + cb) / (a + b) =
        ((1 - (b - k) / (b + k)) / (1 - (cb + k) / (cb - k))) *
          (((a - k) / (a + k) - (cb + k) / (cb - k)) /
            (1 - (a - k) / (a + k) * ((b - k) / (b + k)))) := by
    intro a b cb k hab hak hbk hcbk hk
    have h1 : 1 - (cb + k) / (cb - k) = (-2 * k) / (cb - k) := by
      rw [one_sub_div hcbk]; congr 1; ring
    have h2 : 1 - (b - k) / (b + k) = (2 * k) / (b + k) := by
      rw [one_sub_div hbk]; congr 1; ring
    have h3 : (a - k) / (a + k) - (cb + k) / (cb - k) =
        (-2 * k * (a + cb)) / ((a + k) * (cb - k)) := by
      rw [div_sub_div _ _ hak hcbk]; congr 1; ring
    have h4 : 1 - (a - k) / (a + k) * ((b - k) / (b + k)) =
        (2 * k * (a + b)) / ((a + k) * (b + k)) := by
      rw [div_mul_div_comm, one_sub_div (mul_ne_zero hak hbk)]; congr 1; ring
    have h2k : (2 : ℂ) * k ≠ 0 := mul_ne_zero (by norm_num) hk
    have hq1 : ((2 * k) / (b + k)) / ((-2 * k) / (cb - k)) = -((cb - k) / (b + k)) := by
      rw [div_div_div_eq, show -2 * k = -(2 * k) by ring, mul_neg, div_neg,
        mul_comm (2 * k) (cb - k), mul_div_mul_right _ _ h2k]
    have hq2 : ((-2 * k * (a + cb)) / ((a + k) * (cb - k))) /
        ((2 * k * (a + b)) / ((a + k) * (b + k))) =
        -(((a + cb) * (b + k)) / ((cb - k) * (a + b))) := by
      rw [div_div_div_eq,
        show (-2 * k * (a + cb)) * ((a + k) * (b + k)) =
          -(((a + cb) * (b + k)) * ((2 * k) * (a + k))) by ring,
        show ((a + k) * (cb - k)) * (2 * k * (a + b)) =
          ((cb - k) * (a + b)) * ((2 * k) * (a + k)) by ring,
        neg_div, mul_div_mul_right _ _ (mul_ne_zero h2k hak)]
    rw [h1, h2, h3, h4, hq1, hq2, neg_mul_neg, div_mul_div_comm,
      show (cb - k) * ((a + cb) * (b + k)) = (a + cb) * ((cb - k) * (b + k)) by ring,
      show (b + k) * ((cb - k) * (a + b)) = (a + b) * ((cb - k) * (b + k)) by ring,
      mul_div_mul_right _ _ (mul_ne_zero hcbk hbk)]
  have hFL_ab : F + L = (F + ((s / 4 : ℝ) : ℂ)) + (L - ((s / 4 : ℝ) : ℂ)) := by ring
  have hFcb_ab : F + starRingEnd ℂ L =
      (F + ((s / 4 : ℝ) : ℂ)) + (starRingEnd ℂ L - ((s / 4 : ℝ) : ℂ)) := by ring
  have hk_ne : Complex.I * (c₀ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hc₀.ne')
  have hres := halg (F + ((s / 4 : ℝ) : ℂ)) (L - ((s / 4 : ℝ) : ℂ))
    (starRingEnd ℂ L - ((s / 4 : ℝ) : ℂ)) (Complex.I * (c₀ : ℂ))
    (by rwa [← hFL_ab]) hFin_den hExt_den hconj_den hk_ne
  unfold fabryPerotS
  dsimp only [e_phase]
  rw [hstar_ext, hFL_ab, hFcb_ab]
  dsimp only [ρ_in, ρ_ext, shiftedCayleyExtScalar]
  exact hres

/-- **Theorem 3.1 Part 2 / Steps 3–4 (Exact Fabry--Pérot identity Eq. (26) & sharp reverse-triangle
Carathéodory inequality Eq. (27) with full equality characterization):** -/
theorem powerLaw_fabry_perot_and_reverse_triangle
    (e_iθ ρ_in ρ_ext : ℂ) (he : ‖e_iθ‖ = 1) (hin : ‖ρ_in‖ ≤ 1) (hext : ‖ρ_ext‖ < 1) :
    let r := ‖ρ_ext‖
    let T := 1 - r ^ 2
    let S := fabryPerotS e_iθ ρ_in ρ_ext
    let S_u := univS e_iθ ρ_ext
    let a := 1 - ‖S‖ ^ 2
    let G := caratheodoryScalar ρ_in ρ_ext
    1 - ‖S_u‖ ^ 2 = T ∧
    0 ≤ a ∧ a ≤ 1 ∧
    (1 - ‖S‖ ^ 2) + ‖S - S_u‖ ^ 2 = T * G.re ∧
    (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) ≤ G.re ∧
    (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) =
      (1 - r) / (1 + r) + (2 * r / T) * (1 - Real.sqrt (1 - a)) ∧
    (G.re = (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) ↔
      (ρ_in * ρ_ext).im = 0 ∧ (ρ_in * ρ_ext).re ≤ r ^ 2) := by
  intro r T S S_u a G
  set w : ℂ := ρ_in * ρ_ext
  have hT_pos : 0 < T := by
    dsimp only [T, r]; nlinarith [norm_nonneg ρ_ext]
  obtain ⟨h1mw_ne, hGre, _, _⟩ := powerLaw_caratheodory_re_bound ρ_in ρ_ext hin hext
  have hden_pos : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1mw_ne)
  -- 1. 1 - ‖S_u‖² = T
  have hSu_norm : ‖S_u‖ = r := by
    simp [S_u, univS, r, he]
  have hSu_id : 1 - ‖S_u‖ ^ 2 = T := by
    rw [hSu_norm]
  -- Algebraic identities for S - S_u and 1 - ‖S‖²
  have hS_sub_Su : S - S_u = e_iθ * (ρ_in * (T : ℂ) / (1 - w)) := by
    unfold S S_u fabryPerotS univS
    have hconj : ρ_ext * starRingEnd ℂ ρ_ext = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hT_eq : (T : ℂ) = 1 - ρ_ext * starRingEnd ℂ ρ_ext := by
      rw [hconj]; simp [T]
    rw [hT_eq]
    dsimp only [w]
    field_simp [h1mw_ne]
    ring
  have hS_sub_norm_sq : ‖S - S_u‖ ^ 2 = T ^ 2 * ‖ρ_in‖ ^ 2 / ‖1 - w‖ ^ 2 := by
    rw [hS_sub_Su, norm_mul, he, one_mul, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hT_pos), div_pow, mul_pow]
    ring
  -- Key Blaschke identity: ‖1 - w‖² - ‖ρ_in - conj ρ_ext‖² = (1 - r²)(1 - ‖ρ_in‖²)
  have hBlaschke : ‖1 - w‖ ^ 2 - ‖ρ_in - starRingEnd ℂ ρ_ext‖ ^ 2 = T * (1 - ‖ρ_in‖ ^ 2) := by
    have h1 : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖ρ_in‖ ^ 2 * r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hw_nsq : w.re ^ 2 + w.im ^ 2 = ‖ρ_in‖ ^ 2 * r ^ 2 := by
        have := norm_mul ρ_in ρ_ext
        have hsq : ‖w‖ ^ 2 = ‖ρ_in‖ ^ 2 * r ^ 2 := by
          dsimp only [w, r]; rw [norm_mul, mul_pow]
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith
    have h2 : ‖ρ_in - starRingEnd ℂ ρ_ext‖ ^ 2 = ‖ρ_in‖ ^ 2 - 2 * w.re + r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre_w : w.re = ρ_in.re * ρ_ext.re - ρ_in.im * ρ_ext.im := by
        simp [w, Complex.mul_re]
      have hrin : ‖ρ_in‖ ^ 2 = ρ_in.re ^ 2 + ρ_in.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hrext : r ^ 2 = ρ_ext.re ^ 2 + ρ_ext.im ^ 2 := by
        dsimp only [r]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith
    dsimp only [T]; nlinarith
  have h1mS_sq : 1 - ‖S‖ ^ 2 = T * (1 - ‖ρ_in‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    have hS_norm_sq : ‖S‖ ^ 2 = ‖ρ_in - starRingEnd ℂ ρ_ext‖ ^ 2 / ‖1 - w‖ ^ 2 := by
      unfold S fabryPerotS
      rw [norm_mul, he, one_mul, norm_div, div_pow]
    rw [hS_norm_sq, ← hBlaschke, sub_div, div_self hden_pos.ne']
  -- 2. 0 ≤ a ≤ 1
  have ha_ge : 0 ≤ a := by
    change 0 ≤ 1 - ‖S‖ ^ 2
    rw [h1mS_sq]
    exact div_nonneg (mul_nonneg (le_of_lt hT_pos) (by nlinarith [norm_nonneg ρ_in])) (le_of_lt hden_pos)
  have ha_le : a ≤ 1 := by
    change 1 - ‖S‖ ^ 2 ≤ 1
    linarith [sq_nonneg ‖S‖]
  -- 3. Exact Fabry-Perot identity: (1 - ‖S‖²) + ‖S - S_u‖² = T * Re G
  have hFP : (1 - ‖S‖ ^ 2) + ‖S - S_u‖ ^ 2 = T * G.re := by
    rw [h1mS_sq, hS_sub_norm_sq, hGre]
    have hw_sq : ‖ρ_in * ρ_ext‖ ^ 2 = ‖ρ_in‖ ^ 2 * r ^ 2 := by
      dsimp only [r]; rw [norm_mul, mul_pow]
    have hden_eq : ‖1 - ρ_in * ρ_ext‖ ^ 2 = ‖1 - w‖ ^ 2 := rfl
    rw [hw_sq, hden_eq]
    dsimp only [T]
    field_simp [hden_pos.ne']
    ring
  -- 4. One-line reverse triangle inequality
  have hsqrt_1ma : Real.sqrt (1 - a) = ‖S‖ := by
    have : 1 - a = ‖S‖ ^ 2 := by dsimp only [a]; ring
    rw [this, Real.sqrt_sq (norm_nonneg S)]
  have hrev_tri : (‖S‖ - r) ^ 2 ≤ ‖S - S_u‖ ^ 2 := by
    have h1 : |‖S‖ - ‖S_u‖| ≤ ‖S - S_u‖ := abs_norm_sub_norm_le S S_u
    rw [hSu_norm] at h1
    have := sq_le_sq' (by linarith [abs_nonneg (‖S‖ - r), norm_nonneg (S - S_u)]) h1
    simpa [sq_abs] using this
  have hbound : (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) ≤ G.re := by
    rw [hsqrt_1ma, div_le_iff₀ hT_pos]
    have hcalc : 1 + r ^ 2 - 2 * r * ‖S‖ = (1 - ‖S‖ ^ 2) + (‖S‖ - r) ^ 2 := by ring
    rw [hcalc, mul_comm G.re T, ← hFP]
    linarith
  -- Algebraic identity for Eq. (18) RHS
  have halg : (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) =
      (1 - r) / (1 + r) + (2 * r / T) * (1 - Real.sqrt (1 - a)) := by
    have h1pr : (1 + r : ℝ) ≠ 0 := by linarith [norm_nonneg ρ_ext]
    have h1mr : (1 - r : ℝ) ≠ 0 := by linarith
    have hT_ne : (1 - r ^ 2 : ℝ) ≠ 0 := hT_pos.ne'
    dsimp only [T]
    field_simp [h1pr, h1mr, hT_ne]
    ring
  -- 5. Exact equality characterization (for all r ≥ 0, including r = 0)
  have heq_iff :
      G.re = (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) ↔
        w.im = 0 ∧ w.re ≤ r ^ 2 := by
    have hT_ne : T ≠ 0 := hT_pos.ne'
    have h1 : G.re = (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) ↔
        ‖S - S_u‖ ^ 2 = (‖S‖ - r) ^ 2 := by
      rw [hsqrt_1ma, eq_div_iff hT_ne, mul_comm G.re T, ← hFP]
      constructor <;> intro h <;> linarith
    rw [h1]
    -- Expand ‖S - S_u‖² - (‖S‖ - r)² = 2 (r ‖S‖ - Re(S * conj S_u))
    have hS_conj_Su : S * starRingEnd ℂ S_u = (((r ^ 2 : ℝ) : ℂ) - w) / (1 - w) := by
      unfold S S_u fabryPerotS univS
      have he_sq : e_iθ * starRingEnd ℂ e_iθ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
      have hrext_sq : ρ_ext * starRingEnd ℂ ρ_ext = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp only [w]
      have h1 : e_iθ * ((ρ_in - starRingEnd ℂ ρ_ext) / (1 - ρ_in * ρ_ext)) *
            starRingEnd ℂ (-e_iθ * starRingEnd ℂ ρ_ext) =
          (e_iθ * starRingEnd ℂ e_iθ) *
            ((ρ_ext * starRingEnd ℂ ρ_ext - ρ_in * ρ_ext) / (1 - ρ_in * ρ_ext)) := by
        simp only [map_mul, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      rw [h1, he_sq, hrext_sq, one_mul]
    have hexpand : ‖S - S_u‖ ^ 2 = ‖S‖ ^ 2 + r ^ 2 - 2 * (S * starRingEnd ℂ S_u).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      have hre : (S * starRingEnd ℂ S_u).re = S.re * S_u.re + S.im * S_u.im := by
        simp [Complex.mul_re]
      have hSu_nsq : S_u.re ^ 2 + S_u.im ^ 2 = r ^ 2 := by
        rw [← hSu_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith
    have h2 : ‖S - S_u‖ ^ 2 = (‖S‖ - r) ^ 2 ↔
        (S * starRingEnd ℂ S_u).re = ‖S * starRingEnd ℂ S_u‖ := by
      rw [hexpand, norm_mul, Complex.norm_conj, hSu_norm]
      constructor <;> intro h <;> linarith
    rw [h2, hS_conj_Su]
    have hre_eq_norm : ∀ z : ℂ, z.re = ‖z‖ ↔ z.im = 0 ∧ 0 ≤ z.re := fun z => by
      constructor
      · intro h
        have hnn : 0 ≤ z.re := h ▸ norm_nonneg z
        have hsq : z.re ^ 2 = z.re ^ 2 + z.im ^ 2 := by
          have h1 : z.re ^ 2 = ‖z‖ ^ 2 := congrArg (fun t => t ^ 2) h
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
          linarith [show z.re * z.re = z.re ^ 2 by ring, show z.im * z.im = z.im ^ 2 by ring]
        have him0 : z.im ^ 2 = 0 := by linarith
        exact ⟨sq_eq_zero_iff.mp him0, hnn⟩
      · rintro ⟨him, hre⟩
        have hsq : ‖z‖ ^ 2 = z.re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
        have h1 : ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
        rw [h1, hsq, Real.sqrt_sq hre]
    rw [hre_eq_norm]
    have him_eq : ((((r ^ 2 : ℝ) : ℂ) - w) / (1 - w)).im = -(1 - r ^ 2) * w.im / ‖1 - w‖ ^ 2 := by
      rw [Complex.div_im, Complex.normSq_eq_norm_sq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hre_eq : ((((r ^ 2 : ℝ) : ℂ) - w) / (1 - w)).re =
        ((r ^ 2 - w.re) * (1 - w.re) + w.im ^ 2) / ‖1 - w‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hw_re_lt1 : w.re < 1 := by
      have hw_le : ‖w‖ ≤ r := by
        dsimp only [w, r]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hin
      linarith [Complex.re_le_norm w]
    rw [him_eq, hre_eq]
    constructor
    · rintro ⟨him0, hre0⟩
      have hwim : w.im = 0 := by
        rw [div_eq_zero_iff] at him0
        rcases him0 with hnum | hden
        · have : -(1 - r ^ 2) ≠ 0 := by linarith
          exact (mul_eq_zero.mp hnum).resolve_left this
        · exact False.elim (hden_pos.ne' hden)
      rw [hwim, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hre0
      have hnum0 : 0 ≤ (r ^ 2 - w.re) * (1 - w.re) :=
        (div_nonneg_iff.mp hre0).resolve_right (fun h => by linarith) |>.1
      have hwre : w.re ≤ r ^ 2 := by nlinarith
      exact ⟨hwim, hwre⟩
    · rintro ⟨hwim, hwre⟩
      refine ⟨by rw [hwim]; simp, ?_⟩
      rw [hwim, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hden_pos)
  exact ⟨hSu_id, ha_ge, ha_le, hFP, hbound, halg, heq_iff⟩

/-! ### Part 3: Exact Finite-`R₀` Causal Poisson Sum Rule (Eq. (28)) -/

/-- **Theorem 3.1 Part 3 (Exact finite-`R₀` causal Poisson sum rule, Eq. (28), proved directly
from Mathlib via the half-plane Herglotz–Poisson representation):**
Given `G : ℂ → ℂ` holomorphic on `ℂ₊ = {Im z > 0}`, continuous up to the positive real axis
`{Re z > 0, Im z ≥ 0}` (allowing arbitrary bound-state poles/cuts on `(-∞, 0]`), with `Re G ≥ 0`
on `ℂ₊`, `Re G(E₀ + iγ) ≤ (1 + r_c)/(1 - r_c)` with `r_c < 1` and sublinear growth
`((1 + r_c)/(1 - r_c)) / γ → 0` as `γ → +∞`, and real-axis `r_real, a` with `0 ≤ r_real < 1`,
`0 ≤ a ≤ 1`, measurable integrand bounded by `Re G(E)` on `(0, ∞)`:
applying `herglotz_upperHalfPlane_posAxis_poisson_le` to `h(z) = i G(z)` proves Lebesgue
integrability and Eq. (28) for every `E₀ ∈ ℝ` and `γ > 0` (with zero cited external theorems). -/
theorem powerLaw_causal_poisson_sum_rule
    (G : ℂ → ℂ)
    (hholo : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hcont : ContinuousOn G {z : ℂ | 0 < z.re ∧ 0 ≤ z.im})
    (hpos : ∀ z : ℂ, 0 < z.im → 0 ≤ (G z).re)
    (r_c : ℂ → ℝ)
    (hr_c_lt : ∀ E₀ γ : ℝ, 0 < γ → r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I) < 1)
    (hG_le : ∀ E₀ γ : ℝ, 0 < γ →
      (G ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).re ≤
        (1 + r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I)) / (1 - r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I)))
    (h_growth : Tendsto (fun γ : ℝ =>
      ((1 + r_c ((γ : ℂ) * Complex.I)) / (1 - r_c ((γ : ℂ) * Complex.I))) / γ) atTop (𝓝 0))
    (r_real a : ℝ → ℝ)
    (hr_real_range : ∀ E : ℝ, 0 < E → 0 ≤ r_real E ∧ r_real E < 1)
    (ha_range : ∀ E : ℝ, 0 < E → 0 ≤ a E ∧ a E ≤ 1)
    (h_meas : AEStronglyMeasurable (fun E : ℝ =>
      (1 - r_real E) / (1 + r_real E) +
        (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E)))
      (volume.restrict (Ioi (0 : ℝ))))
    (h_bdry : ∀ E : ℝ, 0 < E →
      (1 - r_real E) / (1 + r_real E) +
        (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E)) ≤ (G (E : ℂ)).re) :
    ∀ E₀ γ : ℝ, 0 < γ →
      IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E *
        ((1 - r_real E) / (1 + r_real E) +
          (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E))))
        (Ioi (0 : ℝ)) volume ∧
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E *
        ((1 - r_real E) / (1 + r_real E) +
          (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E)))) ≤
        (1 + r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I)) / (1 - r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I)) := by
  have _ := hr_c_lt
  let h : ℂ → ℂ := fun z => Complex.I * G z
  have hIm : ∀ z : ℂ, (h z).im = (G z).re := fun z => by simp [h, Complex.mul_im]
  have hh_holo : DifferentiableOn ℂ h {z : ℂ | 0 < z.im} :=
    (differentiableOn_const Complex.I).mul hholo
  have hh_cont : ContinuousOn h {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} :=
    continuousOn_const.mul hcont
  have hh_pos : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im := fun z hz => by
    rw [hIm]; exact hpos z hz
  have hh_slope : Tendsto (fun γ : ℝ => (h ((γ : ℂ) * Complex.I)).im / γ) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h_growth
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      exact div_nonneg (hh_pos _ (by simpa [Complex.mul_im] using hγ)) hγ.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      rw [hIm]
      have hbd := hG_le 0 γ hγ
      simp only [Complex.ofReal_zero, zero_add] at hbd
      exact div_le_div_of_nonneg_right hbd hγ.le
  obtain ⟨_, hInt_h, hLe_h⟩ :=
    herglotz_upperHalfPlane_posAxis_poisson_le hh_holo hh_cont hh_pos hh_slope
  simp_rw [hIm] at hInt_h hLe_h
  intro E₀ γ hγ
  have hpk_cont : Continuous (fun E : ℝ => poissonKernel E₀ γ E) :=
    continuous_const.div (by fun_prop) fun E => by positivity
  have hpk_nn : ∀ E : ℝ, 0 ≤ poissonKernel E₀ γ E := fun E => by
    unfold poissonKernel
    exact div_nonneg (div_nonneg hγ.le Real.pi_pos.le) (by positivity)
  have hf_nn : ∀ E : ℝ, 0 < E →
      0 ≤ (1 - r_real E) / (1 + r_real E) +
        (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E)) := fun E hE => by
    have hrr := hr_real_range E hE
    have ha := ha_range E hE
    have h1 : 0 ≤ (1 - r_real E) / (1 + r_real E) := div_nonneg (by linarith) (by linarith)
    have hsq : Real.sqrt (1 - a E) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have h2 : 0 ≤ (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E)) :=
      mul_nonneg (div_nonneg (by linarith) (by nlinarith)) (by linarith)
    linarith
  have hInt_f : IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E *
      ((1 - r_real E) / (1 + r_real E) +
        (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E))))
      (Ioi (0 : ℝ)) volume := by
    refine (hInt_h E₀ γ hγ).mono' (hpk_cont.aestronglyMeasurable.mul h_meas) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hpk_nn E) (hf_nn E hE))]
    exact mul_le_mul_of_nonneg_left (h_bdry E hE) (hpk_nn E)
  have h1 :
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E *
        ((1 - r_real E) / (1 + r_real E) +
          (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E)))) ≤
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (G (E : ℂ)).re) :=
    setIntegral_mono_on hInt_f (hInt_h E₀ γ hγ) measurableSet_Ioi fun E hE =>
      mul_le_mul_of_nonneg_left (h_bdry E hE) (hpk_nn E)
  exact ⟨hInt_f, (h1.trans (hLe_h E₀ γ hγ)).trans (hG_le E₀ γ hγ)⟩

/-! ### Part 4: Weyl Limit-Circle `s/4` Cancellation, Phase Absorption, and Strict `r_ℓ^{(s)} < 1` -/

/-- **Theorem 3.1 Part 4 / Step 5 (Exact `s/4` Liouville--Green cancellation, phase absorption,
and strict limit-circle contractivity):**
1. For `s > 2`, `α > 0`, `r > 0`, the Liouville--Green basis functions
   `w_±(r) = α^{-1/4} r^{s/4} exp(± i Φ_s(r))` with `Φ_s(r) = 2 √α / ((s - 2) r^{(s-2)/2})`
   satisfy `r w_±'(r) / w_±(r) - s/4 = ∓ i √α r^{1 - s/2}`, cancelling the amplitude-derivative
   error identically.
2. Absorbing the real WKB phase `e^{2i Φ_s(R₀)}` into `ρ_in` preserves contractivity:
   `‖e^{2i Φ_s(R₀)} ρ_in‖ = ‖ρ_in‖ ≤ 1`.
3. Passing `R₀ → 0⁺` in Green's identity `‖c₋‖² - ‖c₊‖² = γ ∫_0^∞ ‖u‖² dr > 0` proves
   `c₋ ≠ 0` and strictly `‖-c₊ / c₋‖ < 1`. -/
theorem powerLaw_limit_circle_properties
    (s α R₀ : ℝ) (hs : 2 < s) (hα : 0 < α) (hR₀ : 0 < R₀)
    (ρ_in : ℂ) (hin : ‖ρ_in‖ ≤ 1)
    (c_minus c_plus : ℂ) (γ I_L2 : ℝ) (hγ : 0 < γ) (hI : 0 < I_L2)
    (hGreen : ‖c_minus‖ ^ 2 - ‖c_plus‖ ^ 2 = γ * I_L2) :
    let Φ : ℝ → ℝ := fun r => 2 * Real.sqrt α / ((s - 2) * r ^ ((s - 2) / 2))
    let w_plus : ℝ → ℂ := fun r => ((α ^ (-(1 : ℝ) / 4) * r ^ (s / 4) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Φ r : ℂ))
    let c₀ : ℝ := Real.sqrt α * R₀ ^ (1 - s / 2)
    (HasDerivAt w_plus
      ((((s / 4 : ℝ) : ℂ) - Complex.I * (c₀ : ℂ)) / (R₀ : ℂ) * w_plus R₀) R₀) ∧
    ‖Complex.exp (2 * Complex.I * (Φ R₀ : ℂ)) * ρ_in‖ ≤ 1 ∧
    c_minus ≠ 0 ∧
    ‖-(c_plus / c_minus)‖ < 1 := by
  intro Φ w_plus c₀
  -- 1. Derivative of w_plus at R₀: Φ'(R₀) = -√α * R₀^{-s/2} = -c₀ / R₀
  have hΦ_deriv : HasDerivAt Φ (-c₀ / R₀) R₀ := by
    have hsm2 : s - 2 ≠ 0 := by linarith
    have hpow : HasDerivAt (fun r : ℝ => r ^ (-(s - 2) / 2))
        ((-(s - 2) / 2) * R₀ ^ (-(s - 2) / 2 - 1)) R₀ :=
      Real.hasDerivAt_rpow_const (Or.inl hR₀.ne')
    have hΦ_ev : Φ =ᶠ[𝓝 R₀] (fun r : ℝ => (2 * Real.sqrt α / (s - 2)) * r ^ (-(s - 2) / 2)) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds hR₀) fun r hr => ?_
      dsimp only [Φ]
      rw [show -(s - 2) / 2 = -((s - 2) / 2) by ring, Real.rpow_neg (le_of_lt hr)]
      field_simp [hsm2, (Real.rpow_pos_of_pos hr ((s - 2) / 2)).ne']
    refine (hpow.const_mul (2 * Real.sqrt α / (s - 2))).congr_of_eventuallyEq hΦ_ev |>.congr_deriv ?_
    have hexp : R₀ ^ (1 - s / 2) / R₀ = R₀ ^ (-(s - 2) / 2 - 1) := by
      rw [← Real.rpow_sub_one hR₀.ne']
      congr 1; ring
    calc 2 * Real.sqrt α / (s - 2) * (-(s - 2) / 2 * R₀ ^ (-(s - 2) / 2 - 1))
        = -(Real.sqrt α * R₀ ^ (-(s - 2) / 2 - 1)) := by field_simp [hsm2]
      _ = -(Real.sqrt α * (R₀ ^ (1 - s / 2) / R₀)) := by rw [hexp]
      _ = -c₀ / R₀ := by dsimp only [c₀]; ring
  have hamp_deriv : HasDerivAt (fun r : ℝ => α ^ (-(1 : ℝ) / 4) * r ^ (s / 4))
      ((s / 4) / R₀ * (α ^ (-(1 : ℝ) / 4) * R₀ ^ (s / 4))) R₀ := by
    have hpow : HasDerivAt (fun r : ℝ => r ^ (s / 4)) ((s / 4) * R₀ ^ (s / 4 - 1)) R₀ :=
      Real.hasDerivAt_rpow_const (Or.inl hR₀.ne')
    convert hpow.const_mul (α ^ (-(1 : ℝ) / 4)) using 1
    rw [Real.rpow_sub_one hR₀.ne']
    ring
  have hw_deriv : HasDerivAt w_plus
      ((((s / 4 : ℝ) : ℂ) - Complex.I * (c₀ : ℂ)) / (R₀ : ℂ) * w_plus R₀) R₀ := by
    have h1 : HasDerivAt (fun r : ℝ => ((α ^ (-(1 : ℝ) / 4) * r ^ (s / 4) : ℝ) : ℂ))
        ((((s / 4) / R₀ * (α ^ (-(1 : ℝ) / 4) * R₀ ^ (s / 4)) : ℝ) : ℂ)) R₀ :=
      hamp_deriv.ofReal_comp
    have h2 : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (Φ r : ℂ)))
        (Complex.exp (Complex.I * (Φ R₀ : ℂ)) * (Complex.I * ((-c₀ / R₀ : ℝ) : ℂ))) R₀ := by
      have hinner : HasDerivAt (fun r : ℝ => Complex.I * (Φ r : ℂ))
          (Complex.I * ((-c₀ / R₀ : ℝ) : ℂ)) R₀ :=
        hΦ_deriv.ofReal_comp.const_mul Complex.I
      exact hinner.cexp
    convert h1.mul h2 using 1
    dsimp only [w_plus]
    have hR₀c : (R₀ : ℂ) ≠ 0 := by exact_mod_cast hR₀.ne'
    push_cast
    field_simp [hR₀c]
    ring
  -- 2. Phase absorption preserves contractivity
  have hphase : ‖Complex.exp (2 * Complex.I * (Φ R₀ : ℂ)) * ρ_in‖ ≤ 1 := by
    have he1 : ‖Complex.exp (2 * Complex.I * (Φ R₀ : ℂ))‖ = 1 := by
      have : 2 * Complex.I * (Φ R₀ : ℂ) = ((2 * Φ R₀ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, he1, one_mul]
    exact hin
  -- 3. Strict limit-circle inequality from Green's identity
  have hpos : 0 < ‖c_minus‖ ^ 2 - ‖c_plus‖ ^ 2 := by
    rw [hGreen]; exact mul_pos hγ hI
  have hcm_ne : c_minus ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by norm_num)] at hpos
    nlinarith [sq_nonneg ‖c_plus‖]
  have hr_lt : ‖-(c_plus / c_minus)‖ < 1 := by
    rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.mpr hcm_ne)]
    nlinarith [norm_nonneg c_plus, norm_nonneg c_minus]
  exact ⟨hw_deriv, hphase, hcm_ne, hr_lt⟩

end QuantumScattering

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.MatrixLoewner
public import QuantumScattering.HerglotzPoisson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Theorem 2.1 (`Theorem 2.1`): Finite-Range Operator-Herglotz Law and Exact Nonlinear Absorption Identity

Proves all three parts of Theorem 2.1:
1. Exterior Green's identity `Im L_ℓ(E) = (2 μ γ R / (ℏ² |u_ℓ(R)|²)) ∫_R^∞ |u_ℓ(r)|² dr > 0`
   (Eq. (8)) and operator-Herglotz Löwner bound `0 < Im H ≤ (Im F + Im L)⁻¹ ≤ (Im L)⁻¹` (Eq. (9),
   combined with Schur-complement passivity from `MatrixLoewner.lean`).
2. Exact finite-range `S`-matrix identities `S S_HSᴴ = I + 2i T_res` and
   `¼(I - S Sᴴ) + ¼(S - S_HS)(S - S_HS)ᴴ = Im T_res` (Eq. (10)), sharp nonlinear absorption bound
   `a_{ℓm} ≤ 4 x_{ℓm}(1 - x_{ℓm}) ≤ ψ(x_{ℓm})` and `½(1 - √(1 - a_{ℓm})) ≤ x_{ℓm}` (Eq. (11)),
   concavity and monotonicity of `ψ`, exact diagonal mode identity
   `x_{ℓm} = ½(1 - Re(e^{-2i δ_ℓ^HS} s_{ℓm}))`, and sharp concave chord bound (Eq. (12)).
3. Bound-state-independent causal Poisson sum rule (Eq. (13)), proving `a_lin = 0` from
   `Im L_ℓ(iγ) → ∞` and dropping the nonnegative bound-state measure on `(-∞, 0]`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder Topology
open Filter MeasureTheory Set

namespace QuantumScattering

/-! ### Part 1: Exterior Green's Identity (Eq. (8)) -/

/-- **Exterior Green's identity for any real exterior potential `V : ℝ → ℝ`** (covers both
finite-range `V ≡ 0` in Theorem 2.1 Eq. (11) and power-law `V(r) = -C_s / r^s` in Theorem 3.1 Step 1):
For any `R, μ, ℏ > 0`, `ℓ : ℕ`, `E : ℂ` with `E.im > 0`, real potential `V : ℝ → ℝ`, and `C²`
outgoing radial solution `u, u'` on `[R, ∞)` of `-u'' + (ℓ(ℓ+1)/r² + V(r) - 2μE/ℏ²) u = 0` with
`u(R) ≠ 0`, `u` continuous on `[R, ∞)`, `∫_R^∞ ‖u(r)‖² dr` convergent and strictly positive, and
vanishing boundary flux `Im(conj(u(M)) u'(M)) → 0` as `M → ∞`:
`Im(R u'(R) / u(R)) = (2 μ Im(E) R / (ℏ² ‖u(R)‖²)) ∫_R^∞ ‖u(r)‖² dr > 0`. -/
theorem exterior_green_identity_real_potential
    (R μ ℏ : ℝ) (hR : 0 < R) (hμ : 0 < μ) (hℏ : 0 < ℏ)
    (ℓ : ℕ) (V : ℝ → ℝ) (E : ℂ) (hγ : 0 < E.im)
    (u u' : ℝ → ℂ)
    (hu_deriv : ∀ r ∈ Ici R, HasDerivAt u (u' r) r)
    (hu'_deriv : ∀ r ∈ Ici R, HasDerivAt u'
      ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 + V r : ℝ) : ℂ) * u r -
        (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) * u r) r)
    (hu_R : u R ≠ 0)
    (hu_cont : ContinuousOn u (Ici R))
    (hu_L2 : IntegrableOn (fun r : ℝ => ‖u r‖ ^ 2) (Ioi R) volume)
    (hu_L2_pos : 0 < ∫ r in Ioi R, ‖u r‖ ^ 2)
    (h_flux_zero : Tendsto (fun M : ℝ => (starRingEnd ℂ (u M) * u' M).im) atTop (𝓝 0)) :
    ((R : ℂ) * (u' R / u R)).im =
      (2 * μ * E.im * R / (ℏ ^ 2 * ‖u R‖ ^ 2)) * (∫ r in Ioi R, ‖u r‖ ^ 2) ∧
    0 < ((R : ℂ) * (u' R / u R)).im := by
  set f : ℝ → ℝ := fun r => (starRingEnd ℂ (u r) * u' r).im
  set c : ℝ := 2 * μ * E.im / ℏ ^ 2
  have hc_pos : 0 < c := by positivity
  have hf_deriv : ∀ r ∈ Ici R, HasDerivAt f (-c * ‖u r‖ ^ 2) r := by
    intro r hr
    have h1 : HasDerivAt (fun t => starRingEnd ℂ (u t)) (starRingEnd ℂ (u' r)) r :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hu_deriv r hr)
    have h2 := hu'_deriv r hr
    have hprod : HasDerivAt (fun t => starRingEnd ℂ (u t) * u' t)
        (starRingEnd ℂ (u' r) * u' r + starRingEnd ℂ (u r) *
          ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 + V r : ℝ) : ℂ) * u r -
            (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) * u r)) r :=
      h1.mul h2
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hprod
    have hnormsq : ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hreal1 : (starRingEnd ℂ (u' r) * u' r).im = 0 := by
      rw [hnormsq, Complex.ofReal_im]
    have hcalc : (starRingEnd ℂ (u r) *
        ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 + V r : ℝ) : ℂ) * u r -
          (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) * u r)).im = -c * ‖u r‖ ^ 2 := by
      have hrearr : starRingEnd ℂ (u r) *
          ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 + V r : ℝ) : ℂ) * u r -
            (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) * u r) =
          ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 + V r : ℝ) : ℂ) -
            (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E)) *
          (starRingEnd ℂ (u r) * u r) := by ring
      rw [hrearr, hnormsq, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
          Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, zero_sub]
      simp only [c]; ring
    refine him.congr_deriv ?_
    change ((starRingEnd ℂ (u' r) * u' r +
      starRingEnd ℂ (u r) * ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 + V r : ℝ) : ℂ) * u r -
        (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) * u r)).im) = -c * ‖u r‖ ^ 2
    rw [Complex.add_im, hreal1, zero_add, hcalc]
  have hFTC : ∀ M : ℝ, R ≤ M → f M - f R = -c * (∫ r in R..M, ‖u r‖ ^ 2) := by
    intro M hRM
    have hcont : ContinuousOn (fun r => -c * ‖u r‖ ^ 2) (uIcc R M) := by
      rw [Set.uIcc_of_le hRM]
      exact continuousOn_const.mul ((hu_cont.mono Set.Icc_subset_Ici_self).norm.pow 2)
    have hint : IntervalIntegrable (fun r => -c * ‖u r‖ ^ 2) volume R M :=
      hcont.intervalIntegrable
    have hderiv_int : ∀ x ∈ uIcc R M, HasDerivAt f (-c * ‖u x‖ ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le hRM] at hx
      exact hf_deriv x hx.1
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_int hint
    rw [intervalIntegral.integral_const_mul] at hval
    exact hval.symm
  have hIntLim : Tendsto (fun M : ℝ => ∫ r in R..M, ‖u r‖ ^ 2) atTop
      (𝓝 (∫ r in Ioi R, ‖u r‖ ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi R hu_L2 tendsto_id
  have hRHS_lim : Tendsto (fun M : ℝ => -c * (∫ r in R..M, ‖u r‖ ^ 2)) atTop
      (𝓝 (-c * (∫ r in Ioi R, ‖u r‖ ^ 2))) :=
    tendsto_const_nhds.mul hIntLim
  have hLHS_lim : Tendsto (fun M : ℝ => f M - f R) atTop (𝓝 (0 - f R)) :=
    h_flux_zero.sub tendsto_const_nhds
  have hEvEq : (fun M : ℝ => f M - f R) =ᶠ[atTop] (fun M : ℝ => -c * (∫ r in R..M, ‖u r‖ ^ 2)) :=
    Filter.eventually_atTop.mpr ⟨R, hFTC⟩
  have hfR_neg : 0 - f R = -c * (∫ r in Ioi R, ‖u r‖ ^ 2) :=
    tendsto_nhds_unique (hLHS_lim.congr' hEvEq) hRHS_lim
  have hfR : f R = c * (∫ r in Ioi R, ‖u r‖ ^ 2) := by linarith
  have hL_im : ((R : ℂ) * (u' R / u R)).im = R * f R / ‖u R‖ ^ 2 := by
    have hdiv : u' R / u R = (starRingEnd ℂ (u R) * u' R) / ((‖u R‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : (‖u R‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_R)
      have hmul : starRingEnd ℂ (u R) * u R = ((‖u R‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_eq_div_iff hu_R (by exact_mod_cast hnorm)]
      calc u' R * ((‖u R‖ ^ 2 : ℝ) : ℂ)
          = u' R * (starRingEnd ℂ (u R) * u R) := by rw [hmul]
        _ = (starRingEnd ℂ (u R) * u' R) * u R := by ring
    rw [hdiv, ← mul_div_assoc, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
  rw [hL_im, hfR]
  have hnorm_pos : 0 < ‖u R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_R)
  refine ⟨?_, ?_⟩
  · simp only [c]; ring
  · positivity

/-- **Theorem 2.1 Part 1 / Step 3 (Finite-range exterior Green's identity, `V ≡ 0`):** -/
theorem finiteRange_exterior_green_identity
    (R μ ℏ : ℝ) (hR : 0 < R) (hμ : 0 < μ) (hℏ : 0 < ℏ)
    (ℓ : ℕ) (E : ℂ) (hγ : 0 < E.im)
    (u u' : ℝ → ℂ)
    (hu_deriv : ∀ r ∈ Ici R, HasDerivAt u (u' r) r)
    (hu'_deriv : ∀ r ∈ Ici R, HasDerivAt u'
      ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * u r - (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) * u r) r)
    (hu_R : u R ≠ 0)
    (hu_cont : ContinuousOn u (Ici R))
    (hu_L2 : IntegrableOn (fun r : ℝ => ‖u r‖ ^ 2) (Ioi R) volume)
    (hu_L2_pos : 0 < ∫ r in Ioi R, ‖u r‖ ^ 2)
    (h_flux_zero : Tendsto (fun M : ℝ => (starRingEnd ℂ (u M) * u' M).im) atTop (𝓝 0)) :
    ((R : ℂ) * (u' R / u R)).im =
      (2 * μ * E.im * R / (ℏ ^ 2 * ‖u R‖ ^ 2)) * (∫ r in Ioi R, ‖u r‖ ^ 2) ∧
    0 < ((R : ℂ) * (u' R / u R)).im :=
  exterior_green_identity_real_potential R μ ℏ hR hμ hℏ ℓ (fun _ => 0) E hγ u u'
    hu_deriv (by intro r hr; simpa using hu'_deriv r hr) hu_R hu_cont hu_L2 hu_L2_pos h_flux_zero

/-! ### Part 2: Exact S-Matrix Identities, Sharp Nonlinear Absorption, and Concave Chord Bound -/

section OnShellFiniteRange

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 2.1 Part 2 / Step 5 (Exact `S`-matrix matching identity, Eq. (10a)):**
From the boundary matching equation `(F + L) H₁ S = -(F + Lᴴ) H₂` with `L = Δ + i P` (`Δ, P` real
diagonal, `P > 0`), `H₂ = -H₁ S_HS`, and `H₁ = c P^{-1/2} U_φ` (`c ≠ 0`, `U_φ` unitary diagonal),
we obtain `S S_HSᴴ = I + 2i T_res`. -/
theorem finiteRange_S_matching_identity
    {F : Matrix ι ι ℂ} (hF : isPassive F)
    {Δ_diag P_diag : ι → ℝ} (hP : ∀ i, 0 < P_diag i)
    {φ_diag δ_diag : ι → ℝ}
    {c_flux : ℂ} (hc_flux : c_flux ≠ 0)
    (S : Matrix ι ι ℂ)
    (hMatch :
      let L : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Δ_diag i : ℂ) + Complex.I * (P_diag i : ℂ))
      let U_phi : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_diag i : ℂ)))
      let S_HS : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (2 * Complex.I * (δ_diag i : ℂ)))
      let H1 : Matrix ι ι ℂ := c_flux • (Matrix.diagonal (fun i => ((Real.sqrt (P_diag i))⁻¹ : ℂ)) * U_phi)
      let H2 : Matrix ι ι ℂ := -(H1 * S_HS)
      (F + L) * H1 * S = -(F + Lᴴ) * H2) :
    let L : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Δ_diag i : ℂ) + Complex.I * (P_diag i : ℂ))
    let U_phi : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_diag i : ℂ)))
    let S_HS : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (2 * Complex.I * (δ_diag i : ℂ)))
    let P_sqrt : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Real.sqrt (P_diag i) : ℂ))
    let T_res : Matrix ι ι ℂ := resTMatrix U_phi P_sqrt (herglotzOp F L)
    S * S_HSᴴ = 1 + (2 * Complex.I) • T_res := by
  intro L U_phi S_HS P_sqrt T_res
  set P : Matrix ι ι ℂ := Matrix.diagonal (fun i => (P_diag i : ℂ))
  set P_inv_sqrt : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (P_diag i))⁻¹ : ℂ))
  set H1 : Matrix ι ι ℂ := c_flux • (P_inv_sqrt * U_phi)
  -- Check matIm L = P > 0 so F + L is invertible
  have hImL : matIm L = P := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [matIm, L, P, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hI]
      ring
    · simp [matIm, L, P, Matrix.diagonal_apply_ne _ hij]
  have hImL_pos : (matIm L).PosDef := by
    rw [hImL, posDef_iff_re_pos]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [P]
      · simp [P, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    · simp only [dotProduct, P, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply,
        Complex.star_def]
      have hterm : ∀ j, (starRingEnd ℂ (v j) * ((P_diag j : ℂ) * v j)).re =
          P_diag j * ((v j).re ^ 2 + (v j).im ^ 2) := fun j => by
        simp [Complex.mul_re, Complex.mul_im]; ring
      simp_rw [hterm]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hvi_ne : v i ≠ 0 := hi
      have hv2 : 0 < (v i).re ^ 2 + (v i).im ^ 2 := by
        by_contra hle
        have hle' : (v i).re ^ 2 + (v i).im ^ 2 ≤ 0 := le_of_not_gt hle
        exact hvi_ne (Complex.ext (by simp; nlinarith) (by simp; nlinarith))
      exact Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (hP j)) (by positivity))
        ⟨i, Finset.mem_univ i, mul_pos (hP i) hv2⟩
  have hFL_unit : IsUnit (F + L) := (herglotzOp_loewner_bound hF hImL_pos).1
  let _ := hFL_unit.invertible
  -- Unitarity of S_HS and U_phi via diagonal_mul_diagonal
  have hSHS_unit : S_HS * S_HSᴴ = 1 := by
    dsimp only [S_HS]
    rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, ← Complex.exp_add]
      have : 2 * Complex.I * (δ_diag i : ℂ) + 2 * -Complex.I * (δ_diag i : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hUphi_left : U_phiᴴ * U_phi = 1 := by
    dsimp only [U_phi]
    rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have : -Complex.I * (φ_diag i : ℂ) + Complex.I * (φ_diag i : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hPsqrt_inv : P_sqrt * P_inv_sqrt = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [P_sqrt, P_inv_sqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq]
      have hne : (Real.sqrt (P_diag i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hP i)).ne'
      exact mul_inv_cancel₀ hne
    · simp [P_sqrt, P_inv_sqrt, Matrix.diagonal_apply_ne _ hij,
        Matrix.one_apply_ne hij]
  have hP_Pinv : P * P_inv_sqrt = P_sqrt := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [P_inv_sqrt, P, P_sqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      have hreal : P_diag i * (Real.sqrt (P_diag i))⁻¹ = Real.sqrt (P_diag i) := by
        have hsq : Real.sqrt (P_diag i) * Real.sqrt (P_diag i) = P_diag i :=
          Real.mul_self_sqrt (le_of_lt (hP i))
        have hne : Real.sqrt (P_diag i) ≠ 0 := (Real.sqrt_pos.mpr (hP i)).ne'
        calc P_diag i * (Real.sqrt (P_diag i))⁻¹
            = (Real.sqrt (P_diag i) * Real.sqrt (P_diag i)) * (Real.sqrt (P_diag i))⁻¹ := by rw [hsq]
          _ = Real.sqrt (P_diag i) := by field_simp [hne]
      calc (P_diag i : ℂ) * (Real.sqrt (P_diag i) : ℂ)⁻¹
          = ((P_diag i * (Real.sqrt (P_diag i))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        _ = (Real.sqrt (P_diag i) : ℂ) := by rw [hreal]
    · simp [P_inv_sqrt, P, P_sqrt, Matrix.diagonal_apply_ne _ hij]
  -- Lᴴ = L - 2i P
  have hLh : Lᴴ = L - (2 * Complex.I) • P := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [L, P, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · simp [L, P, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  -- From hMatch: (F + L) H1 S = (F + Lᴴ) H1 S_HS = (F + L - 2i P) H1 S_HS
  have hStep : H1 * (S * S_HSᴴ) = (1 - (2 * Complex.I) • ((F + L)⁻¹ * P)) * H1 := by
    have hM1 : (F + L) * H1 * S = (F + L - (2 * Complex.I) • P) * (H1 * S_HS) := by
      have hm : (F + L) * H1 * S = -(F + Lᴴ) * (-(H1 * S_HS)) := hMatch
      rw [neg_mul_neg, hLh, ← add_sub_assoc] at hm
      exact hm
    have hM2 : (F + L) * (H1 * (S * S_HSᴴ)) = (F + L - (2 * Complex.I) • P) * H1 := by
      calc (F + L) * (H1 * (S * S_HSᴴ))
          = ((F + L) * H1 * S) * S_HSᴴ := by simp [Matrix.mul_assoc]
        _ = (F + L - (2 * Complex.I) • P) * (H1 * S_HS) * S_HSᴴ := by rw [hM1]
        _ = (F + L - (2 * Complex.I) • P) * H1 * (S_HS * S_HSᴴ) := by simp [Matrix.mul_assoc]
        _ = (F + L - (2 * Complex.I) • P) * H1 := by rw [hSHS_unit, Matrix.mul_one]
    calc H1 * (S * S_HSᴴ)
        = ((F + L)⁻¹ * (F + L)) * (H1 * (S * S_HSᴴ)) := by
            rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
      _ = (F + L)⁻¹ * ((F + L) * (H1 * (S * S_HSᴴ))) := by rw [Matrix.mul_assoc]
      _ = (F + L)⁻¹ * ((F + L - (2 * Complex.I) • P) * H1) := by rw [hM2]
      _ = ((F + L)⁻¹ * (F + L - (2 * Complex.I) • P)) * H1 := by rw [← Matrix.mul_assoc]
      _ = (1 - (2 * Complex.I) • ((F + L)⁻¹ * P)) * H1 := by
            rw [Matrix.mul_sub, Matrix.inv_mul_of_invertible, Matrix.mul_smul (F + L)⁻¹ (2 * Complex.I) P]
  -- Cancel H1 on the left via H1⁻¹ = c_flux⁻¹ • (U_phiᴴ * P_sqrt)
  set H1_inv : Matrix ι ι ℂ := c_flux⁻¹ • (U_phiᴴ * P_sqrt)
  have hH1_inv_H1 : H1_inv * H1 = 1 := by
    change (c_flux⁻¹ • (U_phiᴴ * P_sqrt)) * (c_flux • (P_inv_sqrt * U_phi)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_flux, one_smul]
    calc U_phiᴴ * P_sqrt * (P_inv_sqrt * U_phi)
        = U_phiᴴ * (P_sqrt * P_inv_sqrt) * U_phi := by simp [Matrix.mul_assoc]
      _ = U_phiᴴ * 1 * U_phi := by rw [hPsqrt_inv]
      _ = 1 := by rw [Matrix.mul_one, hUphi_left]
  have hterm : H1_inv * ((F + L)⁻¹ * P) * H1 = -T_res := by
    change (c_flux⁻¹ • (U_phiᴴ * P_sqrt)) * ((F + L)⁻¹ * P) * (c_flux • (P_inv_sqrt * U_phi)) = -T_res
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hc_flux, one_smul]
    dsimp only [T_res, resTMatrix, herglotzOp]
    have hneg : -(U_phiᴴ * P_sqrt * -(F + L)⁻¹ * P_sqrt * U_phi) =
        U_phiᴴ * P_sqrt * (F + L)⁻¹ * P_sqrt * U_phi := by
      simp
    rw [hneg]
    calc U_phiᴴ * P_sqrt * ((F + L)⁻¹ * P) * (P_inv_sqrt * U_phi)
        = U_phiᴴ * P_sqrt * (F + L)⁻¹ * (P * P_inv_sqrt) * U_phi := by simp [Matrix.mul_assoc]
      _ = U_phiᴴ * P_sqrt * (F + L)⁻¹ * P_sqrt * U_phi := by rw [hP_Pinv]
  have hStep' : H1 * (S * S_HSᴴ) = H1 - (2 * Complex.I) • (((F + L)⁻¹ * P) * H1) := by
    rw [hStep, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  calc S * S_HSᴴ
      = (H1_inv * H1) * (S * S_HSᴴ) := by rw [hH1_inv_H1, Matrix.one_mul]
    _ = H1_inv * (H1 * (S * S_HSᴴ)) := by rw [Matrix.mul_assoc]
    _ = H1_inv * (H1 - (2 * Complex.I) • (((F + L)⁻¹ * P) * H1)) := by rw [hStep']
    _ = H1_inv * H1 - (2 * Complex.I) • (H1_inv * (((F + L)⁻¹ * P) * H1)) := by
          rw [Matrix.mul_sub, Matrix.mul_smul H1_inv (2 * Complex.I) (((F + L)⁻¹ * P) * H1)]
    _ = H1_inv * H1 - (2 * Complex.I) • (H1_inv * ((F + L)⁻¹ * P) * H1) := by
          rw [← Matrix.mul_assoc H1_inv]
    _ = 1 + (2 * Complex.I) • T_res := by rw [hH1_inv_H1, hterm, smul_neg, sub_neg_eq_add]

/-- **Theorem 2.1 Part 2 / Step 6 (Pointwise energy identity, Eq. (10b)):**
Whenever `S S_HSᴴ = I + 2i T_res` with `S_HS` unitary (`S_HS S_HSᴴ = I`),
`I - S Sᴴ = 4 Im T_res - 4 T_res T_resᴴ`,
`(S - S_HS)(S - S_HS)ᴴ = 4 T_res T_resᴴ`, and
`¼ (I - S Sᴴ) + ¼ (S - S_HS)(S - S_HS)ᴴ = Im T_res`. -/
theorem finiteRange_pointwise_energy_identity
    (S S_HS T_res : Matrix ι ι ℂ)
    (hU : S_HS * S_HSᴴ = 1)
    (hU' : S_HSᴴ * S_HS = 1)
    (hST : S * S_HSᴴ = 1 + (2 * Complex.I) • T_res) :
    (1 - S * Sᴴ = (4 : ℂ) • matIm T_res - (4 : ℂ) • (T_res * T_resᴴ)) ∧
    ((S - S_HS) * (S - S_HS)ᴴ = (4 : ℂ) • (T_res * T_resᴴ)) ∧
    (((4 : ℂ)⁻¹) • (1 - S * Sᴴ) + ((4 : ℂ)⁻¹) • ((S - S_HS) * (S - S_HS)ᴴ) = matIm T_res) := by
  have hImT : (2 * Complex.I) • T_res - (2 * Complex.I) • T_resᴴ = -(4 : ℂ) • matIm T_res := by
    ext i j
    simp only [matIm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI]
    ring_nf; rw [Complex.I_sq]; ring
  have hSSh : S * Sᴴ = (1 + (2 * Complex.I) • T_res) * (1 - (2 * Complex.I) • T_resᴴ) := by
    have h1 : (S * S_HSᴴ) * (S * S_HSᴴ)ᴴ = S * Sᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc S * S_HSᴴ * (S_HS * Sᴴ) = S * (S_HSᴴ * S_HS) * Sᴴ := by simp [Matrix.mul_assoc]
        _ = S * 1 * Sᴴ := by rw [hU']
        _ = S * Sᴴ := by rw [Matrix.mul_one]
    rw [← h1, hST, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul]
    have hc : star (2 * Complex.I : ℂ) = -(2 * Complex.I) := by simp
    rw [hc, neg_smul, ← sub_eq_add_neg]
  have hid1 : 1 - S * Sᴴ = (4 : ℂ) • matIm T_res - (4 : ℂ) • (T_res * T_resᴴ) := by
    rw [hSSh]
    have hexp : (1 + (2 * Complex.I) • T_res) * (1 - (2 * Complex.I) • T_resᴴ) =
        1 + ((2 * Complex.I) • T_res - (2 * Complex.I) • T_resᴴ) + (4 : ℂ) • (T_res * T_resᴴ) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hexp, hImT]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hid2 : (S - S_HS) * (S - S_HS)ᴴ = (4 : ℂ) • (T_res * T_resᴴ) := by
    have hdiff : (S - S_HS) * S_HSᴴ = (2 * Complex.I) • T_res := by
      rw [Matrix.sub_mul, hST, hU, add_sub_cancel_left]
    have h1 : ((S - S_HS) * S_HSᴴ) * ((S - S_HS) * S_HSᴴ)ᴴ = (S - S_HS) * (S - S_HS)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (S - S_HS) * S_HSᴴ * (S_HS * (S - S_HS)ᴴ)
          = (S - S_HS) * (S_HSᴴ * S_HS) * (S - S_HS)ᴴ := by simp [Matrix.mul_assoc]
        _ = (S - S_HS) * (S - S_HS)ᴴ := by rw [hU', Matrix.mul_one]
    rw [← h1, hdiff, Matrix.conjTranspose_smul]
    have hc : star (2 * Complex.I : ℂ) = -(2 * Complex.I) := by simp
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h4 : (2 * Complex.I : ℂ) * -(2 * Complex.I) = 4 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h4]
  have hid3 : ((4 : ℂ)⁻¹) • (1 - S * Sᴴ) + ((4 : ℂ)⁻¹) • ((S - S_HS) * (S - S_HS)ᴴ) = matIm T_res := by
    rw [hid1, hid2, ← smul_add, sub_add_cancel, smul_smul]
    have h4 : ((4 : ℂ)⁻¹) * 4 = 1 := by norm_num
    rw [h4, one_smul]
  exact ⟨hid1, hid2, hid3⟩

/-- `psiAbsorption` is monotone non-decreasing on `[0, ∞)`. -/
theorem psiAbsorption_monoOn : MonotoneOn psiAbsorption (Ici 0) := by
  intro x hx y hy hxy
  unfold psiAbsorption
  split_ifs with h1 h2 h2
  · nlinarith
  · nlinarith
  · linarith
  · exact le_rfl

/-- `psiAbsorption` is concave on `[0, ∞)`. -/
theorem psiAbsorption_concaveOn : ConcaveOn ℝ (Ici (0 : ℝ)) psiAbsorption := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold psiAbsorption
  by_cases hxy : a * x + b * y ≤ 1 / 2
  · simp only [hxy, ↓reduceIte]
    have hrepr : ∀ t : ℝ, (if t ≤ 1 / 2 then 4 * t * (1 - t) else 1) =
        1 - (max 0 (1 - 2 * t)) ^ 2 := fun t => by
      split_ifs with h
      · rw [max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith)]; ring
    have hpx := hrepr x
    have hpy := hrepr y
    have hpxy : 4 * (a * x + b * y) * (1 - (a * x + b * y)) =
        1 - (max 0 (1 - 2 * (a * x + b * y))) ^ 2 := by
      rw [max_eq_right (by linarith)]; ring
    rw [hpx, hpy, hpxy]
    set ux := max 0 (1 - 2 * x)
    set uy := max 0 (1 - 2 * y)
    set uxy := max 0 (1 - 2 * (a * x + b * y))
    have huxy_le : uxy ≤ a * ux + b * uy := by
      have h0 : 0 ≤ a * ux + b * uy := by positivity
      have h1 : 1 - 2 * (a * x + b * y) ≤ a * ux + b * uy := by
        have hx1 : 1 - 2 * x ≤ ux := le_max_right _ _
        have hy1 : 1 - 2 * y ≤ uy := le_max_right _ _
        nlinarith
      exact max_le h0 h1
    have hsq : uxy ^ 2 ≤ a * ux ^ 2 + b * uy ^ 2 := by
      have h1 : uxy ^ 2 ≤ (a * ux + b * uy) ^ 2 := by
        have huxy0 : 0 ≤ uxy := le_max_left _ _
        nlinarith
      have h2 : (a * ux + b * uy) ^ 2 ≤ a * ux ^ 2 + b * uy ^ 2 := by
        have hdiff : a * ux ^ 2 + b * uy ^ 2 - (a * ux + b * uy) ^ 2 = a * b * (ux - uy) ^ 2 := by
          have ha1 : a = 1 - b := by linarith
          rw [ha1]; ring
        have hnn : 0 ≤ a * b * (ux - uy) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        linarith
      linarith
    nlinarith
  · simp only [hxy, ↓reduceIte]
    have hx1 : (if x ≤ 1 / 2 then 4 * x * (1 - x) else 1) ≤ 1 := by
      split_ifs <;> nlinarith
    have hy1 : (if y ≤ 1 / 2 then 4 * y * (1 - y) else 1) ≤ 1 := by
      split_ifs <;> nlinarith
    nlinarith

/-- **Theorem 2.1 Part 2 / Steps 6–7 (Nonlinear absorption bound Eq. (11) & sharp chord bound Eq. (12)):**
Under the on-shell identity `S S_HSᴴ = I + 2i T_res` with diagonal unitary `S_HS = diag(e^{2i δ_i})`
and passive `I - S Sᴴ ≥ 0`, every angular mode `i` with
`a_i = Re(I - S Sᴴ)_{ii}`, `x_i = Re(Im T_res)_{ii}`, `s_i = S_{ii}` obeys:
1. `0 ≤ a_i ≤ 1`, `0 ≤ x_i ≤ 1`.
2. Sharp nonlinear absorption bound: `a_i ≤ 4 x_i (1 - x_i) ≤ ψ(x_i)` and `½(1 - √(1 - a_i)) ≤ x_i`.
3. Exact diagonal mode identity: `x_i = ½(1 - Re(e^{-2i δ_i} s_i))`.
4. Sharp concave chord bound (Eq. (12)):
   `½(1 - Re s_i) ≤ (√(1 - min(x_i, 1)) |sin δ_i| + √(min(x_i, 1)) |cos δ_i|)²`. -/
theorem finiteRange_nonlinear_absorption_and_chord
    (S T_res : Matrix ι ι ℂ) (δ_diag : ι → ℝ)
    (hST : S * (Matrix.diagonal (fun i => Complex.exp (2 * Complex.I * (δ_diag i : ℂ))))ᴴ =
      1 + (2 * Complex.I) • T_res)
    (hPassiveS : (1 - S * Sᴴ).PosSemidef) (i : ι) :
    let a := ((1 - S * Sᴴ) i i).re
    let x := ((matIm T_res) i i).re
    let s := S i i
    0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
    a ≤ 4 * x * (1 - x) ∧
    4 * x * (1 - x) ≤ psiAbsorption x ∧
    (1 - Real.sqrt (1 - a)) / 2 ≤ x ∧
    x = (1 - (Complex.exp (-(2 * Complex.I * (δ_diag i : ℂ))) * s).re) / 2 ∧
    (1 - s.re) / 2 ≤ phiTotalChord (δ_diag i) x := by
  intro a x s
  set S_HS : Matrix ι ι ℂ := Matrix.diagonal (fun j => Complex.exp (2 * Complex.I * (δ_diag j : ℂ)))
  have hU : S_HS * S_HSᴴ = 1 := by
    dsimp only [S_HS]
    rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, ← Complex.exp_add]
      have : 2 * Complex.I * (δ_diag j : ℂ) + 2 * -Complex.I * (δ_diag j : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  have hU' : S_HSᴴ * S_HS = 1 := by
    dsimp only [S_HS]
    rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, ← Complex.exp_add]
      have : 2 * -Complex.I * (δ_diag j : ℂ) + 2 * Complex.I * (δ_diag j : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  obtain ⟨hid1, hid2, hid3⟩ := finiteRange_pointwise_energy_identity S S_HS T_res hU hU' hST
  -- Standard basis vector e_i
  set ei : ι → ℂ := Pi.single i 1
  have hdiag_quad : ∀ M : Matrix ι ι ℂ, star ei ⬝ᵥ M *ᵥ ei = M i i := fun M => by
    simp [ei, dotProduct, Matrix.mulVec, Pi.single_apply]
  have ha_ge : 0 ≤ a := by
    have h := (posSemidef_iff_re_nonneg.mp hPassiveS).2 ei
    rwa [hdiag_quad] at h
  have hSSh_diag : (S * Sᴴ) i i = ∑ j : ι, ((‖S i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ha_eq : a = 1 - ∑ j : ι, ‖S i j‖ ^ 2 := by
    change ((1 - S * Sᴴ) i i).re = _
    rw [Matrix.sub_apply, Matrix.one_apply_eq, hSSh_diag, Complex.sub_re, Complex.one_re,
        Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hsum_nonneg : 0 ≤ ∑ j : ι, ‖S i j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have ha_le : a ≤ 1 := by linarith
  have hs_norm_le : ‖s‖ ^ 2 ≤ 1 := by
    have hle : ‖S i i‖ ^ 2 ≤ ∑ j : ι, ‖S i j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hsum_le : ∑ j : ι, ‖S i j‖ ^ 2 ≤ 1 := by linarith
    exact hle.trans hsum_le
  -- Diagonal of hid1: a = 4 x - 4 ∑_j ‖T_res i j‖²
  have hTTh_diag : (T_res * T_resᴴ) i i = ∑ j : ι, ((‖T_res i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ha_from_T : a = 4 * x - 4 * ∑ j : ι, ‖T_res i j‖ ^ 2 := by
    have h := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hid1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hTTh_diag, Complex.re_sum,
      Complex.ofReal_re] at h
    exact h
  -- Cauchy-Schwarz: ∑_j ‖T_res i j‖² ≥ ‖T_res i i‖² ≥ (Im T_res i i)² = x²
  have hx_eq_Tii_im : x = (T_res i i).im := by
    change ((matIm T_res) i i).re = (T_res i i).im
    rw [← hdiag_quad (matIm T_res), dotProduct_mulVec_matIm, hdiag_quad T_res, Complex.ofReal_re]
  have hT_cs : x ^ 2 ≤ ∑ j : ι, ‖T_res i j‖ ^ 2 := by
    have h1 : x ^ 2 ≤ ‖T_res i i‖ ^ 2 := by
      rw [hx_eq_Tii_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    have h2 : ‖T_res i i‖ ^ 2 ≤ ∑ j : ι, ‖T_res i j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖T_res i j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  -- Exact diagonal mode identity: x = ½(1 - Re(e^{-2i δ_i} s))
  set e_neg : ℂ := Complex.exp (-(2 * Complex.I * (δ_diag i : ℂ)))
  have he_neg_norm : ‖e_neg‖ = 1 := by
    have : -(2 * Complex.I * (δ_diag i : ℂ)) = ((-2 * δ_diag i : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show e_neg = Complex.exp (((-2 * δ_diag i : ℝ) : ℂ) * Complex.I) from by simp [e_neg, this]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hST_diag : s * e_neg = 1 + 2 * Complex.I * T_res i i := by
    have h := congrArg (fun M : Matrix ι ι ℂ => M i i) hST
    rw [conjTranspose_diagonal, Matrix.mul_diagonal] at h
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply, Complex.star_def] at h
    have hconj : starRingEnd ℂ (Complex.exp (2 * Complex.I * (δ_diag i : ℂ))) = e_neg := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    simpa [s, hconj] using h
  have hx_diag : x = (1 - (e_neg * s).re) / 2 := by
    have hre := congrArg Complex.re hST_diag
    rw [mul_comm s e_neg, Complex.add_re, Complex.one_re] at hre
    have h2I : (2 * Complex.I * T_res i i).re = -2 * (T_res i i).im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [h2I, ← hx_eq_Tii_im] at hre
    linarith
  have h_es_norm : ‖e_neg * s‖ ≤ 1 := by
    rw [norm_mul, he_neg_norm, one_mul]
    nlinarith [norm_nonneg s]
  have hx_ge : 0 ≤ x := by
    have hre_le : (e_neg * s).re ≤ 1 := (Complex.re_le_norm _).trans h_es_norm
    linarith
  have hx_le : x ≤ 1 := by
    have hre_ge : -1 ≤ (e_neg * s).re := by
      have := Complex.abs_re_le_norm (e_neg * s)
      linarith [neg_abs_le (e_neg * s).re]
    linarith
  -- Nonlinear absorption bound: a ≤ 4 x (1 - x) ≤ ψ(x) and (1 - √(1-a))/2 ≤ x
  have ha_le_4x : a ≤ 4 * x * (1 - x) := by nlinarith
  have h4x_le_psi : 4 * x * (1 - x) ≤ psiAbsorption x := by
    unfold psiAbsorption
    split_ifs with h
    · exact le_rfl
    · nlinarith
  have hsqrt_le : (1 - Real.sqrt (1 - a)) / 2 ≤ x := by
    have h1ma : 1 - a ≥ (1 - 2 * x) ^ 2 := by nlinarith
    have h1ma_sqrt : 1 - 2 * x ≤ Real.sqrt (1 - a) := by
      by_cases h12x : 0 ≤ 1 - 2 * x
      · rw [← Real.sqrt_sq h12x]
        exact Real.sqrt_le_sqrt h1ma
      · linarith [Real.sqrt_nonneg (1 - a)]
    linarith
  -- Step 7: Sharp concave chord bound (Eq. (12))
  have hchord : (1 - s.re) / 2 ≤ phiTotalChord (δ_diag i) x := by
    set w : ℂ := e_neg * s
    have hw_re : w.re = 1 - 2 * x := by linarith
    have hw_im_sq : w.im ^ 2 ≤ 4 * x * (1 - x) := by
      have hw_nsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
        have h1 : ‖w‖ ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (norm_nonneg w) h_es_norm 2
          simpa using this
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
        linarith [show w.re * w.re = w.re ^ 2 by ring, show w.im * w.im = w.im ^ 2 by ring]
      nlinarith
    have hw_im_abs : |w.im| ≤ 2 * Real.sqrt (x * (1 - x)) := by
      have hnn : 0 ≤ x * (1 - x) := mul_nonneg hx_ge (by linarith)
      have hsq : |w.im| ^ 2 ≤ (2 * Real.sqrt (x * (1 - x))) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hnn]; linarith
      nlinarith [abs_nonneg w.im, Real.sqrt_nonneg (x * (1 - x))]
    -- Recover s = e^{2i δ} * w
    have hs_eq : s = Complex.exp (2 * Complex.I * (δ_diag i : ℂ)) * w := by
      have hmul : Complex.exp (2 * Complex.I * (δ_diag i : ℂ)) * e_neg = 1 := by
        simp [e_neg, ← Complex.exp_add]
      calc s = 1 * s := (one_mul s).symm
        _ = (Complex.exp (2 * Complex.I * (δ_diag i : ℂ)) * e_neg) * s := by rw [hmul]
        _ = Complex.exp (2 * Complex.I * (δ_diag i : ℂ)) * w := by rw [mul_assoc]
    have hexp_re_im : Complex.exp (2 * Complex.I * (δ_diag i : ℂ)) =
        (Real.cos (2 * δ_diag i) : ℂ) + (Real.sin (2 * δ_diag i) : ℂ) * Complex.I := by
      have : 2 * Complex.I * (δ_diag i : ℂ) = ((2 * δ_diag i : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hs_re : s.re = w.re * Real.cos (2 * δ_diag i) - w.im * Real.sin (2 * δ_diag i) := by
      rw [hs_eq, hexp_re_im, Complex.mul_re]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hs_re_ge : (1 - 2 * x) * Real.cos (2 * δ_diag i) -
        2 * Real.sqrt (x * (1 - x)) * |Real.sin (2 * δ_diag i)| ≤ s.re := by
      rw [hs_re, hw_re]
      have hprod : w.im * Real.sin (2 * δ_diag i) ≤ 2 * Real.sqrt (x * (1 - x)) * |Real.sin (2 * δ_diag i)| := by
        calc w.im * Real.sin (2 * δ_diag i)
            ≤ |w.im * Real.sin (2 * δ_diag i)| := le_abs_self _
          _ = |w.im| * |Real.sin (2 * δ_diag i)| := abs_mul _ _
          _ ≤ 2 * Real.sqrt (x * (1 - x)) * |Real.sin (2 * δ_diag i)| :=
              mul_le_mul_of_nonneg_right hw_im_abs (abs_nonneg _)
      linarith
    -- Algebraic simplification of phiTotalChord (δ_diag i) x
    unfold phiTotalChord
    rw [min_eq_left hx_le]
    have hcos2 : Real.cos (2 * δ_diag i) = 2 * Real.cos (δ_diag i) ^ 2 - 1 := Real.cos_two_mul _
    have hsin2 : Real.sin (2 * δ_diag i) = 2 * Real.sin (δ_diag i) * Real.cos (δ_diag i) :=
      Real.sin_two_mul _
    have hsc : Real.sin (δ_diag i) ^ 2 + Real.cos (δ_diag i) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hsqrt_prod : Real.sqrt (1 - x) * Real.sqrt x = Real.sqrt (x * (1 - x)) := by
      rw [← Real.sqrt_mul (by linarith), mul_comm]
    have hexp_chord :
        (Real.sqrt (1 - x) * |Real.sin (δ_diag i)| + Real.sqrt x * |Real.cos (δ_diag i)|) ^ 2 =
        (1 - x) * Real.sin (δ_diag i) ^ 2 + x * Real.cos (δ_diag i) ^ 2 +
        Real.sqrt (x * (1 - x)) * |Real.sin (2 * δ_diag i)| := by
      have h1 : (Real.sqrt (1 - x) * |Real.sin (δ_diag i)|) ^ 2 = (1 - x) * Real.sin (δ_diag i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), sq_abs]
      have h2 : (Real.sqrt x * |Real.cos (δ_diag i)|) ^ 2 = x * Real.cos (δ_diag i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx_ge, sq_abs]
      have h3 : 2 * (Real.sqrt (1 - x) * |Real.sin (δ_diag i)|) * (Real.sqrt x * |Real.cos (δ_diag i)|) =
          Real.sqrt (x * (1 - x)) * |Real.sin (2 * δ_diag i)| := by
        rw [hsin2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * (Real.sqrt (1 - x) * |Real.sin (δ_diag i)|) * (Real.sqrt x * |Real.cos (δ_diag i)|)
            = (Real.sqrt (1 - x) * Real.sqrt x) * (2 * |Real.sin (δ_diag i)| * |Real.cos (δ_diag i)|) := by ring
          _ = Real.sqrt (x * (1 - x)) * (2 * |Real.sin (δ_diag i)| * |Real.cos (δ_diag i)|) := by rw [hsqrt_prod]
      nlinarith
    rw [hexp_chord]
    have htr : (1 - ((1 - 2 * x) * Real.cos (2 * δ_diag i) -
        2 * Real.sqrt (x * (1 - x)) * |Real.sin (2 * δ_diag i)|)) / 2 =
        (1 - x) * Real.sin (δ_diag i) ^ 2 + x * Real.cos (δ_diag i) ^ 2 +
        Real.sqrt (x * (1 - x)) * |Real.sin (2 * δ_diag i)| := by
      rw [hcos2]; nlinarith
    linarith
  exact ⟨ha_ge, ha_le, hx_ge, hx_le, ha_le_4x, h4x_le_psi, hsqrt_le, hx_diag, hchord⟩

/-- **Deriving passivity `(I - S Sᴴ) ≥ 0` directly from `isPassive F`:**
Given `isPassive F`, `P_diag > 0`, `L = diag(Δ + i P)`, `U_phi = diag(e^{iφ})`,
`S_HS = diag(e^{2iδ})`, `P_sqrt = diag(√P)`, `T_res = resTMatrix U_phi P_sqrt (herglotzOp F L)`,
and `S S_HSᴴ = I + 2i T_res`: `I - S Sᴴ = 4 B (Im F) Bᴴ ≥ 0` with `B = U_phiᴴ P^{1/2} (F + L)⁻¹`. -/
theorem finiteRange_S_passive_of_F_passive
    {F : Matrix ι ι ℂ} (hF : isPassive F)
    {Δ_diag P_diag : ι → ℝ} (hP : ∀ i, 0 < P_diag i)
    {φ_diag δ_diag : ι → ℝ}
    (S : Matrix ι ι ℂ)
    (hST :
      let L : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Δ_diag i : ℂ) + Complex.I * (P_diag i : ℂ))
      let U_phi : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_diag i : ℂ)))
      let S_HS : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (2 * Complex.I * (δ_diag i : ℂ)))
      let P_sqrt : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Real.sqrt (P_diag i) : ℂ))
      let T_res : Matrix ι ι ℂ := resTMatrix U_phi P_sqrt (herglotzOp F L)
      S * S_HSᴴ = 1 + (2 * Complex.I) • T_res) :
    (1 - S * Sᴴ).PosSemidef := by
  set L : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Δ_diag i : ℂ) + Complex.I * (P_diag i : ℂ))
  set P : Matrix ι ι ℂ := Matrix.diagonal (fun i => (P_diag i : ℂ))
  set U_phi : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_diag i : ℂ)))
  set S_HS : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (2 * Complex.I * (δ_diag i : ℂ)))
  set P_sqrt : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Real.sqrt (P_diag i) : ℂ))
  set H : Matrix ι ι ℂ := herglotzOp F L
  set T_res : Matrix ι ι ℂ := resTMatrix U_phi P_sqrt H
  have hImL : matIm L = P := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [matIm, L, P, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hI]; ring
    · simp [matIm, L, P, Matrix.diagonal_apply_ne _ hij]
  have hImL_pos : (matIm L).PosDef := by
    rw [hImL, posDef_iff_re_pos]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian]; ext i j
      by_cases hij : i = j
      · subst hij; simp [P]
      · simp [P, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    · simp only [dotProduct, P, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply,
        Complex.star_def]
      have hterm : ∀ j, (starRingEnd ℂ (v j) * ((P_diag j : ℂ) * v j)).re =
          P_diag j * ((v j).re ^ 2 + (v j).im ^ 2) := fun j => by
        simp [Complex.mul_re, Complex.mul_im]; ring
      simp_rw [hterm]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hv2 : 0 < (v i).re ^ 2 + (v i).im ^ 2 := by
        by_contra hle
        have hle' : (v i).re ^ 2 + (v i).im ^ 2 ≤ 0 := le_of_not_gt hle
        exact hi (Complex.ext (by simp; nlinarith) (by simp; nlinarith))
      exact Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (hP j)) (by positivity))
        ⟨i, Finset.mem_univ i, mul_pos (hP i) hv2⟩
  have hFL_unit : IsUnit (F + L) := (herglotzOp_loewner_bound hF hImL_pos).1
  have hSHS_u1 : S_HS * S_HSᴴ = 1 := by
    dsimp only [S_HS]; rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, ← Complex.exp_add]
      rw [show 2 * Complex.I * (δ_diag i : ℂ) + 2 * -Complex.I * (δ_diag i : ℂ) = 0 by ring,
        Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hSHS_u2 : S_HSᴴ * S_HS = 1 := by
    dsimp only [S_HS]; rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, ← Complex.exp_add]
      rw [show 2 * -Complex.I * (δ_diag i : ℂ) + 2 * Complex.I * (δ_diag i : ℂ) = 0 by ring,
        Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hUphi_u : U_phi * U_phiᴴ = 1 := by
    dsimp only [U_phi]; rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      rw [show Complex.I * (φ_diag i : ℂ) + -Complex.I * (φ_diag i : ℂ) = 0 by ring,
        Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hPsqrt_H : P_sqrtᴴ = P_sqrt := by
    dsimp only [P_sqrt]; rw [conjTranspose_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hPsqrt_sq : P_sqrt * P_sqrt = P := by
    dsimp only [P_sqrt, P]; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      exact_mod_cast Real.mul_self_sqrt (le_of_lt (hP i))
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hE1 := (finiteRange_pointwise_energy_identity S S_HS T_res hSHS_u1 hSHS_u2 hST).1
  set B : Matrix ι ι ℂ := U_phiᴴ * P_sqrt * (F + L)⁻¹
  have hB_H : Bᴴ = ((F + L)⁻¹)ᴴ * P_sqrt * U_phi := by
    dsimp only [B]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPsqrt_H,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hImT : matIm T_res = B * (matIm F + P) * Bᴴ := by
    have hT_eq : T_res = (U_phiᴴ * P_sqrt) * H * (U_phiᴴ * P_sqrt)ᴴ := by
      dsimp only [T_res, resTMatrix]
      rw [Matrix.conjTranspose_mul, hPsqrt_H, Matrix.conjTranspose_conjTranspose]
      simp [Matrix.mul_assoc]
    rw [hT_eq, matIm_conjTranspose_mul_mul, matIm_herglotzOp hFL_unit, matIm_add, hImL,
      Matrix.conjTranspose_mul, hPsqrt_H, Matrix.conjTranspose_conjTranspose, hB_H]
    dsimp only [B]
    simp [Matrix.mul_assoc]
  have hTT : T_res * T_resᴴ = B * P * Bᴴ := by
    have hH_eq : H = -(F + L)⁻¹ := rfl
    have hTh : T_resᴴ = U_phiᴴ * P_sqrt * Hᴴ * P_sqrt * U_phi := by
      dsimp only [T_res, resTMatrix]
      simp only [Matrix.conjTranspose_mul, hPsqrt_H, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hHH : H * P * Hᴴ = (F + L)⁻¹ * P * ((F + L)⁻¹)ᴴ := by
      simp [hH_eq]
    calc T_res * T_resᴴ
        = U_phiᴴ * P_sqrt * H * P_sqrt * (U_phi * U_phiᴴ) * P_sqrt * Hᴴ * P_sqrt * U_phi := by
            rw [hTh]; dsimp only [T_res, resTMatrix]; simp [Matrix.mul_assoc]
      _ = U_phiᴴ * P_sqrt * (H * (P_sqrt * P_sqrt) * Hᴴ) * P_sqrt * U_phi := by
            rw [hUphi_u, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U_phiᴴ * P_sqrt * ((F + L)⁻¹ * P * ((F + L)⁻¹)ᴴ) * P_sqrt * U_phi := by
            rw [hPsqrt_sq, hHH]
      _ = B * P * Bᴴ := by rw [hB_H]; dsimp only [B]; simp [Matrix.mul_assoc]
  have hdiff : 1 - S * Sᴴ = ((4 : ℝ) : ℂ) • (B * matIm F * Bᴴ) := by
    rw [hE1, hImT, hTT, Matrix.mul_add, Matrix.add_mul, smul_add, add_sub_cancel_right]
    simp
  rw [hdiff]
  exact posSemidef_smul_real (by norm_num : (0 : ℝ) ≤ 4) (posSemidef_mul_conjTranspose B hF)

end OnShellFiniteRange

/-! ### Part 3: Bound-State-Independent Causal Poisson Sum Rule (Eq. (16)) -/

/-- **Theorem 2.1 Part 3 / Step 8 (Bound-state-independent causal Poisson sum rule, Eq. (16),
proved directly from Mathlib via the half-plane Herglotz–Poisson representation):**
Given a scalar function `h : ℂ → ℂ` that is holomorphic on `ℂ₊ = {Im z > 0}`, continuous up to the
positive real axis `{Re z > 0, Im z ≥ 0}` (allowing arbitrary bound-state poles or cuts on
`(-∞, 0]`), Herglotz (`Im h ≥ 0` on `ℂ₊`), and obeys the operator-Herglotz upper bound
`Im h(E₀ + iγ) ≤ (Im L(E₀ + iγ))⁻¹` on `ℂ₊` with `(γ · Im L(iγ))⁻¹ → 0` as `γ → +∞`, together with
real-axis `a, P : ℝ → ℝ` (`P > 0`, `0 ≤ a ≤ 1`, measurable `(1 - √(1 - a)) / (2 P) ≤ Im h` on
`(0, ∞)`):
1. Both `E ↦ poissonKernel E₀ γ E * ((1 - √(1 - a(E))) / (2 P(E)))` and
   `E ↦ poissonKernel E₀ γ E * Im h(E)` are Lebesgue integrable on `(0, ∞)`;
2. The full three-step causal Poisson sum rule Eq. (16) holds for every `E₀ ∈ ℝ` and `γ > 0`
   (with zero cited external theorems). -/
theorem finiteRange_causal_poisson_sum_rule
    (h : ℂ → ℂ)
    (hholo : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hcont : ContinuousOn h {z : ℂ | 0 < z.re ∧ 0 ≤ z.im})
    (hpos : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im)
    (ImL : ℂ → ℝ)
    (hImL_pos : ∀ E₀ γ : ℝ, 0 < γ → 0 < ImL ((E₀ : ℂ) + (γ : ℂ) * Complex.I))
    (hH_le : ∀ E₀ γ : ℝ, 0 < γ →
      (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im ≤ (ImL ((E₀ : ℂ) + (γ : ℂ) * Complex.I))⁻¹)
    (hImL_growth : Tendsto (fun γ : ℝ => (γ * ImL ((γ : ℂ) * Complex.I))⁻¹) atTop (𝓝 0))
    (a P : ℝ → ℝ)
    (hP_pos : ∀ E : ℝ, 0 < E → 0 < P E)
    (ha_range : ∀ E : ℝ, 0 < E → 0 ≤ a E ∧ a E ≤ 1)
    (ha_meas : AEStronglyMeasurable (fun E : ℝ => (1 - Real.sqrt (1 - a E)) / (2 * P E))
      (volume.restrict (Ioi (0 : ℝ))))
    (h_nonlin : ∀ E : ℝ, 0 < E → (1 - Real.sqrt (1 - a E)) / (2 * P E) ≤ (h (E : ℂ)).im) :
    ∀ E₀ γ : ℝ, 0 < γ →
      IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * ((1 - Real.sqrt (1 - a E)) / (2 * P E)))
        (Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * (h (E : ℂ)).im)
        (Ioi (0 : ℝ)) volume ∧
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * ((1 - Real.sqrt (1 - a E)) / (2 * P E))) ≤
        (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (h (E : ℂ)).im) ∧
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (h (E : ℂ)).im) ≤
        (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im ∧
      (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im ≤ (ImL ((E₀ : ℂ) + (γ : ℂ) * Complex.I))⁻¹ := by
  have _ := hImL_pos
  have hslope : Tendsto (fun γ : ℝ => (h ((γ : ℂ) * Complex.I)).im / γ) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hImL_growth
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      exact div_nonneg (hpos _ (by simpa [Complex.mul_im] using hγ)) hγ.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      have hbd := hH_le 0 γ hγ
      simp only [Complex.ofReal_zero, zero_add] at hbd
      rw [mul_inv, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hbd hγ.le
  obtain ⟨hbdry_nn, hInt_h, hLe_h⟩ :=
    herglotz_upperHalfPlane_posAxis_poisson_le hholo hcont hpos hslope
  intro E₀ γ hγ
  have hpk_cont : Continuous (fun E : ℝ => poissonKernel E₀ γ E) :=
    continuous_const.div (by fun_prop) fun E => by positivity
  have hpk_nn : ∀ E : ℝ, 0 ≤ poissonKernel E₀ γ E := fun E => by
    unfold poissonKernel
    exact div_nonneg (div_nonneg hγ.le Real.pi_pos.le) (by positivity)
  have hf_nn : ∀ E : ℝ, 0 < E → 0 ≤ (1 - Real.sqrt (1 - a E)) / (2 * P E) := fun E hE => by
    have ha := ha_range E hE
    have hsq : Real.sqrt (1 - a E) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    exact div_nonneg (by linarith) (by linarith [hP_pos E hE])
  have hInt_a : IntegrableOn
      (fun E : ℝ => poissonKernel E₀ γ E * ((1 - Real.sqrt (1 - a E)) / (2 * P E)))
      (Ioi (0 : ℝ)) volume := by
    refine (hInt_h E₀ γ hγ).mono' (hpk_cont.aestronglyMeasurable.mul ha_meas) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hpk_nn E) (hf_nn E hE))]
    exact mul_le_mul_of_nonneg_left (h_nonlin E hE) (hpk_nn E)
  have hstep1 :
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * ((1 - Real.sqrt (1 - a E)) / (2 * P E))) ≤
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (h (E : ℂ)).im) :=
    setIntegral_mono_on hInt_a (hInt_h E₀ γ hγ) measurableSet_Ioi fun E hE =>
      mul_le_mul_of_nonneg_left (h_nonlin E hE) (hpk_nn E)
  exact ⟨hInt_a, hInt_h E₀ γ hγ, hstep1, hLe_h E₀ γ hγ, hH_le E₀ γ hγ⟩

/-- **Diagonal link `x = P_i (Im H)_{ii}` (Theorem 2.1(2) → Theorem 2.1(3)):**
When `U_phi = diag(e^{i φ_i})` and `P_sqrt = diag(√(P_i))` with `P_i > 0`, the diagonal
imaginary part of `T_res = U_phi P^{1/2} H P^{1/2} U_phiᴴ` equals `P_i (Im H)_{ii}`. -/
theorem resTMatrix_diag_im_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P_diag φ_diag : ι → ℝ} (hP : ∀ i, 0 < P_diag i) (H : Matrix ι ι ℂ) (i : ι) :
    let U_phi : Matrix ι ι ℂ := Matrix.diagonal (fun j => Complex.exp (Complex.I * (φ_diag j : ℂ)))
    let P_sqrt : Matrix ι ι ℂ := Matrix.diagonal (fun j => (Real.sqrt (P_diag j) : ℂ))
    ((matIm (resTMatrix U_phi P_sqrt H)) i i).re = P_diag i * ((matIm H) i i).re := by
  intro U_phi P_sqrt
  have hT_ii : (resTMatrix U_phi P_sqrt H) i i = (P_diag i : ℂ) * H i i := by
    unfold resTMatrix
    simp only [U_phi, P_sqrt, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.mul_apply, Pi.star_apply]
    have hunit : star (Complex.exp (Complex.I * (φ_diag i : ℂ))) *
        Complex.exp (Complex.I * (φ_diag i : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      rw [show starRingEnd ℂ (Complex.I * (φ_diag i : ℂ)) + Complex.I * (φ_diag i : ℂ) = 0 by
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal], Complex.exp_zero]
    have hsq : ((Real.sqrt (P_diag i) : ℂ) * (Real.sqrt (P_diag i) : ℂ)) = (P_diag i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hP i).le]
    calc star (Complex.exp (Complex.I * (φ_diag i : ℂ))) * (Real.sqrt (P_diag i) : ℂ) * H i i *
          (Real.sqrt (P_diag i) : ℂ) * Complex.exp (Complex.I * (φ_diag i : ℂ))
        = (star (Complex.exp (Complex.I * (φ_diag i : ℂ))) * Complex.exp (Complex.I * (φ_diag i : ℂ))) *
          ((Real.sqrt (P_diag i) : ℂ) * (Real.sqrt (P_diag i) : ℂ)) * H i i := by ring
      _ = 1 * (P_diag i : ℂ) * H i i := by rw [hunit, hsq]
      _ = (P_diag i : ℂ) * H i i := by ring
  have him_eq : ∀ (M : Matrix ι ι ℂ), ((matIm M) i i).re = (M i i).im := fun M => by
    unfold matIm
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      Complex.star_def]
    have hsub : M i i - starRingEnd ℂ (M i i) = ((2 * (M i i).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
      ring
    rw [hsub]
    have hcalc : (2 * Complex.I)⁻¹ * (((2 * (M i i).im : ℝ) : ℂ) * Complex.I) = ((M i i).im : ℂ) := by
      field_simp [Complex.I_ne_zero]
      push_cast; ring
    rw [hcalc, Complex.ofReal_re]
  rw [him_eq, him_eq, hT_ii, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

end QuantumScattering

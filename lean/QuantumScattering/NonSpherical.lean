-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.MatrixLoewner
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Theorem 4.1 (`thm:nonspherical`): Exact 3D Non-Spherical Operator-Löwner Law and Coherent Huygens Super-Absorption

Proves all three parts of Theorem 4.1 from Lean's standard foundations:
1. Operator-Löwner bound `Re G_sym ≤ diag((1 + r_i) / (1 - r_i))` (proved in `MatrixLoewner.lean`),
   exact finite-dimensional push-through identity
   `W (I - W)⁻¹ = R^{1/2} U (I - A)⁻¹ R^{1/2}` (valid even when `r_i = 0`), and diagonal identity
   `(G_sym)_{ii} = ((I + A)(I - A)⁻¹)_{ii}` (Step 1).
2. Redheffer star-product trace identity
   `(I - Sᴴ S) + (S - S_univ)ᴴ (S - S_univ) = t_extᴴ Re((I + A)(I - A)⁻¹) t_ext`,
   mode-by-mode non-spherical reverse-triangle sharpening (Eq. (18) for every mode `i`),
   non-reciprocal interior transposition passivity (Appendix A item 5), and zero-loss
   orientation-averaged thermal gas law (Step 2).
3. Coherent fixed-direction monochromatic Cauchy--Schwarz ceiling (Eq. (29)),
   Minkowski `L²` thermal coherent ceiling (Eq. (30)), exact `100%`-saturating rank-1 parity-breaking
   Quantum Huygens super-absorber (`Tr(M) = 1`, `v_{+ẑ}ᴴ M v_{+ẑ} = 4`, `v_{-ẑ}ᴴ M v_{-ẑ} = 1`),
   and passivity of the explicit `2 × 2` Robin DtN matrix `F_opt` (Step 3 & Section 5.2).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder
open Filter MeasureTheory Set

namespace QuantumScattering

section OperatorLoewnerAndRedheffer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 4.1 Step 1 (Finite-dimensional push-through & diagonal identity):**
For diagonal `R = diag(r_i)` (`0 ≤ r_i < 1`), diagonal unitary `U_ext`, contractive `R_in`,
`U = U_ext * R_in`, `W = R^{1/2} U R^{1/2}`, `R_ext = U_ext * R`, and `A = R_ext * R_in = R * U`:
1. `U` is contractive, `I - W` and `I - A` are invertible.
2. Exact push-through identity (valid for all `0 ≤ r_i < 1`, including `r_i = 0`):
   `W (I - W)⁻¹ = R^{1/2} U (I - A)⁻¹ R^{1/2}`.
3. Exact diagonal identity:
   `(G_sym)_{ii} = ((I + A)(I - A)⁻¹)_{ii}` for every mode `i`. -/
theorem nonspherical_push_through_and_diagonal
    {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    {φ_ext : ι → ℝ} {R_in : Matrix ι ι ℂ} (hRin : isContractive R_in) :
    let U_ext : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_ext i : ℂ)))
    let R_ext : Matrix ι ι ℂ := U_ext * diagReal r
    let U : Matrix ι ι ℂ := U_ext * R_in
    let W : Matrix ι ι ℂ := symmetrizedW r U
    let A : Matrix ι ι ℂ := R_ext * R_in
    isContractive U ∧
    IsUnit (1 - W) ∧
    IsUnit (1 - A) ∧
    W * (1 - W)⁻¹ = diagSqrt r * U * (1 - A)⁻¹ * diagSqrt r ∧
    ∀ i : ι, (symmetrizedG r U) i i = ((1 + A) * (1 - A)⁻¹) i i := by
  intro U_ext R_ext U W A
  set Rsqrt : Matrix ι ι ℂ := diagSqrt r
  have hUext_unit : U_extᴴ * U_ext = 1 := by
    dsimp only [U_ext]
    rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have : -Complex.I * (φ_ext i : ℂ) + Complex.I * (φ_ext i : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  -- U is contractive
  have hU_contr : isContractive U := by
    unfold isContractive
    have hUhU : Uᴴ * U = R_inᴴ * R_in := by
      dsimp only [U]
      rw [Matrix.conjTranspose_mul]
      calc R_inᴴ * U_extᴴ * (U_ext * R_in)
          = R_inᴴ * (U_extᴴ * U_ext) * R_in := by simp [Matrix.mul_assoc]
        _ = R_inᴴ * R_in := by rw [hUext_unit, Matrix.mul_one]
    rw [hUhU]
    exact hRin
  have hW_unit : IsUnit (1 - W) := (symmetrizedW_strictlyContractive hr0 hr1 hU_contr).2
  -- Commutativity of diagonal matrices: R_ext = diagReal r * U_ext so A = diagReal r * U = Rsqrt * (Rsqrt * U)
  have hR_comm : U_ext * diagReal r = diagReal r * U_ext := by
    ext i j
    simp only [U_ext, diagReal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hRsqrt_sq : Rsqrt * Rsqrt = diagReal r := by
    ext i j
    simp only [Rsqrt, diagSqrt, diagReal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · norm_cast; exact Real.mul_self_sqrt (hr0 i)
    · rfl
  have hA_eq : A = Rsqrt * Rsqrt * U := by
    dsimp only [A, R_ext, U]
    rw [hR_comm, ← hRsqrt_sq, Matrix.mul_assoc]
  -- Invertibility of 1 - A via Sylvester / Woodbury: (1 - Rsqrt * (Rsqrt * U)) has explicit inverse
  -- 1 + Rsqrt * (1 - W)⁻¹ * Rsqrt * U!
  let _ := hW_unit.invertible
  set B_inv : Matrix ι ι ℂ := 1 + Rsqrt * (1 - W)⁻¹ * Rsqrt * U
  have hA_right : (1 - A) * B_inv = 1 := by
    have hW_id : W * (1 - W)⁻¹ = (1 - W)⁻¹ - 1 := by
      have : (1 - W) * (1 - W)⁻¹ = 1 := Matrix.mul_inv_of_invertible (1 - W)
      rw [Matrix.sub_mul, Matrix.one_mul] at this
      calc W * (1 - W)⁻¹ = (1 - W)⁻¹ - ((1 - W)⁻¹ - W * (1 - W)⁻¹) := by abel
        _ = (1 - W)⁻¹ - 1 := by rw [this]
    have hW_eq : W = Rsqrt * U * Rsqrt := rfl
    dsimp only [B_inv]
    rw [hA_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
    have hterm : (Rsqrt * Rsqrt * U) * (Rsqrt * (1 - W)⁻¹ * Rsqrt * U) =
        Rsqrt * (W * (1 - W)⁻¹) * Rsqrt * U := by
      rw [hW_eq]; simp [Matrix.mul_assoc]
    rw [hterm, hW_id, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  have hA_left : B_inv * (1 - A) = 1 := by
    have hW_id : (1 - W)⁻¹ * W = (1 - W)⁻¹ - 1 := by
      have : (1 - W)⁻¹ * (1 - W) = 1 := Matrix.inv_mul_of_invertible (1 - W)
      rw [Matrix.mul_sub, Matrix.mul_one] at this
      calc (1 - W)⁻¹ * W = (1 - W)⁻¹ - ((1 - W)⁻¹ - (1 - W)⁻¹ * W) := by abel
        _ = (1 - W)⁻¹ - 1 := by rw [this]
    have hW_eq : W = Rsqrt * U * Rsqrt := rfl
    dsimp only [B_inv]
    rw [hA_eq, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    have hterm : (Rsqrt * (1 - W)⁻¹ * Rsqrt * U) * (Rsqrt * Rsqrt * U) =
        Rsqrt * ((1 - W)⁻¹ * W) * Rsqrt * U := by
      rw [hW_eq]; simp [Matrix.mul_assoc]
    rw [hterm, hW_id, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  have hA_unit : IsUnit (1 - A) :=
    ⟨⟨1 - A, B_inv, hA_right, hA_left⟩, rfl⟩
  let _ := hA_unit.invertible
  have hAinv_eq : (1 - A)⁻¹ = B_inv := by
    calc (1 - A)⁻¹ = (1 - A)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 - A)⁻¹ * ((1 - A) * B_inv) := by rw [hA_right]
      _ = ((1 - A)⁻¹ * (1 - A)) * B_inv := (Matrix.mul_assoc _ _ _).symm
      _ = B_inv := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  -- Push-through identity: W (1 - W)⁻¹ = Rsqrt * U * (1 - A)⁻¹ * Rsqrt
  have hPush : W * (1 - W)⁻¹ = Rsqrt * U * (1 - A)⁻¹ * Rsqrt := by
    have hcomm : (1 - W) * (Rsqrt * U) = (Rsqrt * U) * (1 - A) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA_eq]
      change Rsqrt * U - (Rsqrt * U * Rsqrt) * (Rsqrt * U) = Rsqrt * U - Rsqrt * U * (Rsqrt * Rsqrt * U)
      simp [Matrix.mul_assoc]
    have h1 := congrArg (fun X => (1 - W)⁻¹ * X * (1 - A)⁻¹) hcomm
    have hL : (1 - W)⁻¹ * ((1 - W) * (Rsqrt * U)) * (1 - A)⁻¹ = Rsqrt * U * (1 - A)⁻¹ := by
      calc (1 - W)⁻¹ * ((1 - W) * (Rsqrt * U)) * (1 - A)⁻¹
          = ((1 - W)⁻¹ * (1 - W)) * (Rsqrt * U) * (1 - A)⁻¹ := by simp [Matrix.mul_assoc]
        _ = Rsqrt * U * (1 - A)⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have hR : (1 - W)⁻¹ * ((Rsqrt * U) * (1 - A)) * (1 - A)⁻¹ = (1 - W)⁻¹ * (Rsqrt * U) := by
      calc (1 - W)⁻¹ * ((Rsqrt * U) * (1 - A)) * (1 - A)⁻¹
          = (1 - W)⁻¹ * (Rsqrt * U) * ((1 - A) * (1 - A)⁻¹) := by simp [Matrix.mul_assoc]
        _ = (1 - W)⁻¹ * (Rsqrt * U) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
    rw [hL, hR] at h1
    have h2 : (1 - W)⁻¹ * W = W * (1 - W)⁻¹ := by
      have hW1 : (1 - W) * (1 - W)⁻¹ = 1 := Matrix.mul_inv_of_invertible (1 - W)
      have hW2 : (1 - W)⁻¹ * (1 - W) = 1 := Matrix.inv_mul_of_invertible (1 - W)
      rw [Matrix.sub_mul, Matrix.one_mul] at hW1
      rw [Matrix.mul_sub, Matrix.mul_one] at hW2
      calc (1 - W)⁻¹ * W = (1 - W)⁻¹ - ((1 - W)⁻¹ - (1 - W)⁻¹ * W) := by abel
        _ = (1 - W)⁻¹ - 1 := by rw [hW2]
        _ = (1 - W)⁻¹ - ((1 - W)⁻¹ - W * (1 - W)⁻¹) := by rw [hW1]
        _ = W * (1 - W)⁻¹ := by abel
    calc W * (1 - W)⁻¹ = (1 - W)⁻¹ * W := h2.symm
      _ = ((1 - W)⁻¹ * (Rsqrt * U)) * Rsqrt := by
            change (1 - W)⁻¹ * (Rsqrt * U * Rsqrt) = _; simp [Matrix.mul_assoc]
      _ = (Rsqrt * U * (1 - A)⁻¹) * Rsqrt := by rw [← h1]
  -- Exact diagonal identity: (G_sym)_{ii} = ((1 + A)(1 - A)⁻¹)_{ii}
  have hDiag : ∀ i : ι, (symmetrizedG r U) i i = ((1 + A) * (1 - A)⁻¹) i i := by
    intro i
    have hG_eq : symmetrizedG r U = 1 + (2 : ℂ) • (W * (1 - W)⁻¹) := by
      unfold symmetrizedG
      have h1 : (1 + W) * (1 - W)⁻¹ = (1 - W + (2 : ℂ) • W) * (1 - W)⁻¹ := by
        congr 1; ext j k; simp; ring
      rw [h1, Matrix.add_mul, Matrix.mul_inv_of_invertible, Matrix.smul_mul]
    have hGA_eq : (1 + A) * (1 - A)⁻¹ = 1 + (2 : ℂ) • (A * (1 - A)⁻¹) := by
      have h1 : (1 + A) * (1 - A)⁻¹ = (1 - A + (2 : ℂ) • A) * (1 - A)⁻¹ := by
        congr 1; ext j k; simp; ring
      rw [h1, Matrix.add_mul, Matrix.mul_inv_of_invertible, Matrix.smul_mul]
    rw [hG_eq, hGA_eq, hPush, hA_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    congr 2
    -- Diagonal of (Rsqrt * M * Rsqrt) equals diagonal of (Rsqrt * Rsqrt * M) because Rsqrt is diagonal!
    set M : Matrix ι ι ℂ := U * (1 - Rsqrt * Rsqrt * U)⁻¹
    have hLHS : (Rsqrt * M * Rsqrt) i i = (Real.sqrt (r i) : ℂ) * M i i * (Real.sqrt (r i) : ℂ) := by
      dsimp only [Rsqrt, diagSqrt]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hRHS : (Rsqrt * Rsqrt * M) i i = (Real.sqrt (r i) : ℂ) * (Real.sqrt (r i) : ℂ) * M i i := by
      dsimp only [Rsqrt, diagSqrt]
      rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.diagonal_mul, mul_assoc]
    have h1' : Rsqrt * U * (1 - Rsqrt * Rsqrt * U)⁻¹ * Rsqrt = Rsqrt * M * Rsqrt := by
      dsimp only [M]; simp [Matrix.mul_assoc]
    have h2' : Rsqrt * Rsqrt * U * (1 - Rsqrt * Rsqrt * U)⁻¹ = Rsqrt * Rsqrt * M := by
      dsimp only [M]; simp [Matrix.mul_assoc]
    rw [h1', h2', hLHS, hRHS]
    ring
  exact ⟨hU_contr, hW_unit, hA_unit, hPush, hDiag⟩

/-- **Theorem 4.1 Part 2 / Step 2 (Redheffer star-product trace identity & non-spherical
reverse-triangle sharpening):**
For any lossless diagonal exterior scattering block `Σ_ext = [[S_univ, t_ext], [t_ext, R_ext]]`
with `R_ext = diag(r_i e^{i φ_i})` (`0 ≤ r_i < 1`), `t_extᴴ t_ext = diag(1 - r_i²)`,
`S_univᴴ S_univ + t_extᴴ t_ext = I`, `S_univᴴ t_ext + t_extᴴ R_ext = 0`, and any non-diagonal
contractive interior `R_in` (`I - R_inᴴ R_in ≥ 0`):
1. Exact Redheffer absorption identity:
   `I - Sᴴ S = t_extᴴ (I - Aᴴ)⁻¹ (I - R_inᴴ R_in) (I - A)⁻¹ t_ext ≥ 0`.
2. Exact Redheffer resonant-excess identity:
   `(S - S_univ)ᴴ (S - S_univ) = t_extᴴ (I - Aᴴ)⁻¹ R_inᴴ (I - R²) R_in (I - A)⁻¹ t_ext`.
3. Exact Redheffer sum identity:
   `(I - Sᴴ S) + (S - S_univ)ᴴ (S - S_univ) = t_extᴴ Re((I + A)(I - A)⁻¹) t_ext`.
4. Mode-by-mode non-spherical reverse-triangle sharpening (Eq. (18) for every mode `i` with
   `a_i = Re(I - Sᴴ S)_{ii}` and `T_i = 1 - r_i²`):
   `Re((I + A)(I - A)⁻¹)_{ii} ≥ (1 - r_i) / (1 + r_i) + (2 r_i / T_i)(1 - √(1 - a_i))`. -/
theorem nonspherical_redheffer_trace_and_reverse_triangle
    {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    {φ_ext : ι → ℝ}
    (S_univ t_ext R_in : Matrix ι ι ℂ)
    (ht_diag : ∃ t_d : ι → ℂ, t_ext = Matrix.diagonal t_d)
    (hSu_diag : ∃ s_d : ι → ℂ, S_univ = Matrix.diagonal s_d)
    (hT_eq : t_extᴴ * t_ext = Matrix.diagonal (fun i => ((1 - (r i) ^ 2 : ℝ) : ℂ)))
    (hLossless1 : S_univᴴ * S_univ + t_extᴴ * t_ext = 1)
    (hLossless2 : S_univᴴ * t_ext + t_extᴴ * (Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_ext i : ℂ))) * diagReal r) = 0)
    (hRin : isContractive R_in) :
    let U_ext : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_ext i : ℂ)))
    let R_ext : Matrix ι ι ℂ := U_ext * diagReal r
    let A : Matrix ι ι ℂ := R_ext * R_in
    let S : Matrix ι ι ℂ := redhefferS S_univ t_ext R_ext R_in
    (1 - Sᴴ * S = t_extᴴ * ((1 - A)⁻¹)ᴴ * (1 - R_inᴴ * R_in) * (1 - A)⁻¹ * t_ext) ∧
    ((S - S_univ)ᴴ * (S - S_univ) =
      t_extᴴ * ((1 - A)⁻¹)ᴴ * R_inᴴ * (1 - diagReal r * diagReal r) * R_in * (1 - A)⁻¹ * t_ext) ∧
    ((1 - Sᴴ * S) + (S - S_univ)ᴴ * (S - S_univ) =
      t_extᴴ * matRe ((1 + A) * (1 - A)⁻¹) * t_ext) ∧
    ∀ i : ι,
      let a_i := ((1 - Sᴴ * S) i i).re
      let T_i := 1 - (r i) ^ 2
      0 ≤ a_i ∧ a_i ≤ 1 ∧
      (1 - r i) / (1 + r i) + (2 * r i / T_i) * (1 - Real.sqrt (1 - a_i)) ≤
        (matRe ((1 + A) * (1 - A)⁻¹) i i).re := by
  intro U_ext R_ext A S
  obtain ⟨_, _, hA_unit, _, _⟩ := nonspherical_push_through_and_diagonal hr0 hr1 hRin (φ_ext := φ_ext)
  let _ := hA_unit.invertible
  set X : Matrix ι ι ℂ := R_in * (1 - A)⁻¹ * t_ext
  have hS_eq : S = S_univ + t_ext * X := by
    simp [S, redhefferS, X, A, Matrix.mul_assoc]
  -- Useful identities from lossless Σ_ext
  have hUext_unit : U_extᴴ * U_ext = 1 := by
    dsimp only [U_ext]
    rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have : -Complex.I * (φ_ext i : ℂ) + Complex.I * (φ_ext i : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hRh_R : R_extᴴ * R_ext = diagReal r * diagReal r := by
    have hdiagH : (diagReal r)ᴴ = diagReal r := by
      ext i j; simp [diagReal, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      split_ifs with h1 h2 <;> simp_all
    dsimp only [R_ext]
    rw [Matrix.conjTranspose_mul, hdiagH]
    calc diagReal r * U_extᴴ * (U_ext * diagReal r)
        = diagReal r * (U_extᴴ * U_ext) * diagReal r := by simp [Matrix.mul_assoc]
      _ = diagReal r * diagReal r := by rw [hUext_unit, Matrix.mul_one]
  have hT_eq2 : t_extᴴ * t_ext = 1 - diagReal r * diagReal r := by
    rw [hT_eq]
    ext i j
    simp only [diagReal, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs with h
    · push_cast; ring
    · simp
  have hSu_t : S_univᴴ * t_ext = -(t_extᴴ * R_ext) := eq_neg_of_add_eq_zero_left hLossless2
  have ht_Su : t_extᴴ * S_univ = -(R_extᴴ * t_ext) := by
    have := congrArg Matrix.conjTranspose hSu_t
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg] using this
  -- 1. Redheffer absorption identity
  have h1 : 1 - Sᴴ * S = t_extᴴ * ((1 - A)⁻¹)ᴴ * (1 - R_inᴴ * R_in) * (1 - A)⁻¹ * t_ext := by
    have hAX : t_ext + R_ext * X = (1 - A)⁻¹ * t_ext := by
      have h1mA : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_inv_of_invertible (1 - A)
      have hA_inv : A * (1 - A)⁻¹ = (1 - A)⁻¹ - 1 := by
        rw [Matrix.sub_mul, Matrix.one_mul] at h1mA
        calc A * (1 - A)⁻¹ = (1 - A)⁻¹ - ((1 - A)⁻¹ - A * (1 - A)⁻¹) := by abel
          _ = (1 - A)⁻¹ - 1 := by rw [h1mA]
      calc t_ext + R_ext * X
          = t_ext + (A * (1 - A)⁻¹) * t_ext := by simp [X, A, Matrix.mul_assoc]
        _ = t_ext + ((1 - A)⁻¹ - 1) * t_ext := by rw [hA_inv]
        _ = (1 - A)⁻¹ * t_ext := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
    have hShS : Sᴴ * S = S_univᴴ * S_univ - t_extᴴ * R_ext * X - Xᴴ * R_extᴴ * t_ext +
        Xᴴ * (1 - R_extᴴ * R_ext) * X := by
      rw [hS_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul,
          Matrix.mul_add, Matrix.mul_add]
      have h1' : S_univᴴ * (t_ext * X) = -(t_extᴴ * R_ext * X) := by
        rw [← Matrix.mul_assoc, hSu_t, Matrix.neg_mul]
      have h2' : Xᴴ * t_extᴴ * S_univ = -(Xᴴ * R_extᴴ * t_ext) := by
        rw [Matrix.mul_assoc Xᴴ t_extᴴ S_univ, ht_Su, Matrix.mul_neg, Matrix.mul_assoc]
      have h3' : Xᴴ * t_extᴴ * (t_ext * X) = Xᴴ * (1 - R_extᴴ * R_ext) * X := by
        calc Xᴴ * t_extᴴ * (t_ext * X)
            = Xᴴ * (t_extᴴ * t_ext) * X := by simp [Matrix.mul_assoc]
          _ = Xᴴ * (1 - R_extᴴ * R_ext) * X := by rw [hT_eq2, hRh_R]
      rw [h1', h2', h3']
      abel
    have h1mShS : 1 - Sᴴ * S =
        (t_ext + R_ext * X)ᴴ * (t_ext + R_ext * X) - Xᴴ * X := by
      have h1mSu : 1 - S_univᴴ * S_univ = t_extᴴ * t_ext := by
        rw [← hLossless1, add_sub_cancel_left]
      rw [hShS]
      have hexp : (t_ext + R_ext * X)ᴴ * (t_ext + R_ext * X) - Xᴴ * X =
          t_extᴴ * t_ext + t_extᴴ * R_ext * X + Xᴴ * R_extᴴ * t_ext -
          Xᴴ * (1 - R_extᴴ * R_ext) * X := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul,
          Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      rw [hexp, ← h1mSu]
      abel
    rw [h1mShS, hAX]
    dsimp only [X]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  -- 2. Redheffer resonant-excess identity
  have h2 : (S - S_univ)ᴴ * (S - S_univ) =
      t_extᴴ * ((1 - A)⁻¹)ᴴ * R_inᴴ * (1 - diagReal r * diagReal r) * R_in * (1 - A)⁻¹ * t_ext := by
    have hdiff : S - S_univ = t_ext * X := by rw [hS_eq, add_sub_cancel_left]
    rw [hdiff, Matrix.conjTranspose_mul]
    calc Xᴴ * t_extᴴ * (t_ext * X)
        = Xᴴ * (t_extᴴ * t_ext) * X := by simp [Matrix.mul_assoc]
      _ = Xᴴ * (1 - diagReal r * diagReal r) * X := by rw [hT_eq2]
      _ = t_extᴴ * ((1 - A)⁻¹)ᴴ * R_inᴴ * (1 - diagReal r * diagReal r) * R_in * (1 - A)⁻¹ * t_ext := by
            simp [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  -- 3. Sum identity: (1 - Sᴴ S) + (S - S_univ)ᴴ (S - S_univ) = t_extᴴ Re((1 + A)(1 - A)⁻¹) t_ext
  have h3 : (1 - Sᴴ * S) + (S - S_univ)ᴴ * (S - S_univ) =
      t_extᴴ * matRe ((1 + A) * (1 - A)⁻¹) * t_ext := by
    have hmid : (1 - R_inᴴ * R_in) + R_inᴴ * (1 - diagReal r * diagReal r) * R_in = 1 - Aᴴ * A := by
      have hAhA : Aᴴ * A = R_inᴴ * (diagReal r * diagReal r) * R_in := by
        dsimp only [A]
        rw [Matrix.conjTranspose_mul]
        calc R_inᴴ * R_extᴴ * (R_ext * R_in)
            = R_inᴴ * (R_extᴴ * R_ext) * R_in := by simp [Matrix.mul_assoc]
          _ = R_inᴴ * (diagReal r * diagReal r) * R_in := by rw [hRh_R]
      rw [hAhA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      abel
    have hReA : matRe ((1 + A) * (1 - A)⁻¹) = ((1 - A)⁻¹)ᴴ * (1 - Aᴴ * A) * (1 - A)⁻¹ := by
      unfold matRe
      have hsym : (1 - A)ᴴ * (1 + A) + (1 + A)ᴴ * (1 - A) = (2 : ℂ) • (1 - Aᴴ * A) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
          Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hinvL : ((1 - A)⁻¹)ᴴ * (1 - A)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, Matrix.mul_inv_of_invertible, Matrix.conjTranspose_one]
      have hinvR : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_inv_of_invertible (1 - A)
      calc ((2 : ℂ)⁻¹) • ((1 + A) * (1 - A)⁻¹ + ((1 + A) * (1 - A)⁻¹)ᴴ)
          = ((2 : ℂ)⁻¹) • (((1 - A)⁻¹)ᴴ * ((1 - A)ᴴ * (1 + A)) * (1 - A)⁻¹ +
              ((1 - A)⁻¹)ᴴ * ((1 + A)ᴴ * (1 - A)) * (1 - A)⁻¹) := by
              rw [Matrix.conjTranspose_mul]
              congr 1; congr 1
              · calc (1 + A) * (1 - A)⁻¹
                    = (((1 - A)⁻¹)ᴴ * (1 - A)ᴴ) * (1 + A) * (1 - A)⁻¹ := by rw [hinvL, Matrix.one_mul]
                  _ = ((1 - A)⁻¹)ᴴ * ((1 - A)ᴴ * (1 + A)) * (1 - A)⁻¹ := by simp [Matrix.mul_assoc]
              · calc ((1 - A)⁻¹)ᴴ * (1 + A)ᴴ
                    = ((1 - A)⁻¹)ᴴ * (1 + A)ᴴ * ((1 - A) * (1 - A)⁻¹) := by rw [hinvR, Matrix.mul_one]
                  _ = ((1 - A)⁻¹)ᴴ * ((1 + A)ᴴ * (1 - A)) * (1 - A)⁻¹ := by simp [Matrix.mul_assoc]
        _ = ((2 : ℂ)⁻¹) • (((1 - A)⁻¹)ᴴ * ((1 - A)ᴴ * (1 + A) + (1 + A)ᴴ * (1 - A)) * (1 - A)⁻¹) := by
              simp only [Matrix.mul_add, Matrix.add_mul]
        _ = ((2 : ℂ)⁻¹) • (((1 - A)⁻¹)ᴴ * ((2 : ℂ) • (1 - Aᴴ * A)) * (1 - A)⁻¹) := by rw [hsym]
        _ = ((1 - A)⁻¹)ᴴ * (1 - Aᴴ * A) * (1 - A)⁻¹ := by simp [smul_smul]
    rw [h1, h2, hReA]
    calc t_extᴴ * ((1 - A)⁻¹)ᴴ * (1 - R_inᴴ * R_in) * (1 - A)⁻¹ * t_ext +
          t_extᴴ * ((1 - A)⁻¹)ᴴ * R_inᴴ * (1 - diagReal r * diagReal r) * R_in * (1 - A)⁻¹ * t_ext
        = t_extᴴ * ((1 - A)⁻¹)ᴴ *
          ((1 - R_inᴴ * R_in) + R_inᴴ * (1 - diagReal r * diagReal r) * R_in) * (1 - A)⁻¹ * t_ext := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = t_extᴴ * (((1 - A)⁻¹)ᴴ * (1 - Aᴴ * A) * (1 - A)⁻¹) * t_ext := by
            rw [hmid]; simp [Matrix.mul_assoc]
  -- 4. Mode-by-mode reverse triangle sharpening
  refine ⟨h1, h2, h3, fun i => ?_⟩
  intro a_i T_i
  have hT_pos : 0 < T_i := by dsimp only [T_i]; nlinarith [hr0 i, hr1 i]
  have h1mShS_psd : (1 - Sᴴ * S).PosSemidef := by
    rw [h1]
    have heq : t_extᴴ * ((1 - A)⁻¹)ᴴ * (1 - R_inᴴ * R_in) * (1 - A)⁻¹ * t_ext =
        ((1 - A)⁻¹ * t_ext)ᴴ * (1 - R_inᴴ * R_in) * ((1 - A)⁻¹ * t_ext) := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq]
    exact posSemidef_conjTranspose_mul ((1 - A)⁻¹ * t_ext) hRin
  set ei : ι → ℂ := Pi.single i 1
  have hdiag_quad : ∀ M : Matrix ι ι ℂ, star ei ⬝ᵥ M *ᵥ ei = M i i := fun M => by
    simp [ei, dotProduct, Matrix.mulVec, Pi.single_apply]
  have ha_ge : 0 ≤ a_i := by
    have := (posSemidef_iff_re_nonneg.mp h1mShS_psd).2 ei
    rwa [hdiag_quad] at this
  -- Compute column norms: ∑_j ‖S j i‖² = 1 - a_i and ∑_j ‖(S - S_univ) j i‖²
  have hShS_diag : ((Sᴴ * S) i i).re = ∑ j : ι, ‖S j i‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have ha_eq : a_i = 1 - ∑ j : ι, ‖S j i‖ ^ 2 := by
    change ((1 - Sᴴ * S) i i).re = _
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re, hShS_diag]
  have ha_le : a_i ≤ 1 := by
    have : 0 ≤ ∑ j : ι, ‖S j i‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  -- Norms of S_univ column i: ‖S_univ i i‖ = r i
  rcases hSu_diag with ⟨s_d, hSu_d⟩
  have hSu_norm_sq : ‖s_d i‖ ^ 2 = (r i) ^ 2 := by
    have hL1 := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hLossless1
    rw [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re, hT_eq,
        Matrix.diagonal_apply_eq, Complex.ofReal_re, hSu_d] at hL1
    have hSu_ii : ((Matrix.diagonal s_d)ᴴ * Matrix.diagonal s_d) i i = ((‖s_d i‖ ^ 2 : ℝ) : ℂ) := by
      rw [conjTranspose_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      simp only [Pi.star_apply, Complex.star_def]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hSu_ii, Complex.ofReal_re] at hL1
    linarith
  have hSu_norm : ‖s_d i‖ = r i := by nlinarith [norm_nonneg (s_d i), hr0 i]
  -- Diagonal of t_extᴴ M t_ext is T_i * M i i
  rcases ht_diag with ⟨t_d, ht_d⟩
  have ht_norm_sq : starRingEnd ℂ (t_d i) * t_d i = (T_i : ℂ) := by
    have hTeq_i := congrArg (fun M : Matrix ι ι ℂ => M i i) hT_eq
    rw [ht_d, conjTranspose_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hTeq_i
    simpa [Pi.star_apply, Complex.star_def, T_i] using hTeq_i
  have hRHS_diag : ((t_extᴴ * matRe ((1 + A) * (1 - A)⁻¹) * t_ext : Matrix ι ι ℂ) i i).re =
      T_i * (matRe ((1 + A) * (1 - A)⁻¹) i i).re := by
    rw [ht_d]
    have h1' : (((Matrix.diagonal t_d)ᴴ * matRe ((1 + A) * (1 - A)⁻¹) * Matrix.diagonal t_d : Matrix ι ι ℂ) i i) =
        (T_i : ℂ) * matRe ((1 + A) * (1 - A)⁻¹) i i := by
      rw [conjTranspose_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Pi.star_apply, Complex.star_def]
      calc starRingEnd ℂ (t_d i) * matRe ((1 + A) * (1 - A)⁻¹) i i * t_d i
          = (starRingEnd ℂ (t_d i) * t_d i) * matRe ((1 + A) * (1 - A)⁻¹) i i := by ring
        _ = (T_i : ℂ) * matRe ((1 + A) * (1 - A)⁻¹) i i := by rw [ht_norm_sq]
    rw [h1', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Diagonal of (S - S_univ)ᴴ (S - S_univ) is ∑_j ‖(S - S_univ) j i‖² ≥ (√(1 - a_i) - r_i)²
  have hDiff_diag : (((S - S_univ)ᴴ * (S - S_univ)) i i).re = ∑ j : ι, ‖(S - S_univ) j i‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  -- Euclidean reverse triangle inequality on column i
  have hDiff_ge : (Real.sqrt (1 - a_i) - r i) ^ 2 ≤ ∑ j : ι, ‖(S - S_univ) j i‖ ^ 2 := by
    have h1ma_eq : 1 - a_i = ∑ j : ι, ‖S j i‖ ^ 2 := by linarith
    have hsplit : ∑ j : ι, ‖(S - S_univ) j i‖ ^ 2 =
        (∑ j : ι, ‖S j i‖ ^ 2) + (r i) ^ 2 - 2 * (S i i * starRingEnd ℂ (s_d i)).re := by
      have hterm : ∀ j : ι, ‖(S - S_univ) j i‖ ^ 2 =
          ‖S j i‖ ^ 2 + (if j = i then (r i) ^ 2 - 2 * (S i i * starRingEnd ℂ (s_d i)).re else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [ite_true, Matrix.sub_apply, hSu_d, Matrix.diagonal_apply_eq]
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← hSu_norm_sq,
              ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        · simp [hji, Matrix.sub_apply, hSu_d]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      ring
    have hcs : (S i i * starRingEnd ℂ (s_d i)).re ≤ Real.sqrt (1 - a_i) * r i := by
      have h1' : (S i i * starRingEnd ℂ (s_d i)).re ≤ ‖S i i‖ * ‖s_d i‖ := by
        calc (S i i * starRingEnd ℂ (s_d i)).re
            ≤ ‖S i i * starRingEnd ℂ (s_d i)‖ := Complex.re_le_norm _
          _ = ‖S i i‖ * ‖s_d i‖ := by rw [norm_mul, Complex.norm_conj]
      have h2' : ‖S i i‖ ≤ Real.sqrt (1 - a_i) := by
        have hle : ‖S i i‖ ^ 2 ≤ 1 - a_i := by
          rw [h1ma_eq]
          exact Finset.single_le_sum (f := fun j => ‖S j i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [← Real.sqrt_sq (norm_nonneg (S i i))]
        exact Real.sqrt_le_sqrt hle
      rw [hSu_norm] at h1'
      exact h1'.trans (mul_le_mul_of_nonneg_right h2' (hr0 i))
    rw [hsplit, ← h1ma_eq]
    have hsq : (Real.sqrt (1 - a_i)) ^ 2 = 1 - a_i := Real.sq_sqrt (by linarith)
    nlinarith
  have h3_diag := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) h3
  rw [Matrix.add_apply, Complex.add_re, hDiff_diag, hRHS_diag] at h3_diag
  change a_i + ∑ j : ι, ‖(S - S_univ) j i‖ ^ 2 = T_i * (matRe ((1 + A) * (1 - A)⁻¹) i i).re at h3_diag
  have halg : (1 - r i) / (1 + r i) + (2 * r i / T_i) * (1 - Real.sqrt (1 - a_i)) =
      (a_i + (Real.sqrt (1 - a_i) - r i) ^ 2) / T_i := by
    have hsq : (Real.sqrt (1 - a_i)) ^ 2 = 1 - a_i := Real.sq_sqrt (by linarith)
    have h1pr : (1 + r i : ℝ) ≠ 0 := by linarith [hr0 i]
    have h1mr : (1 - r i : ℝ) ≠ 0 := by linarith [hr1 i]
    have hT_ne : (1 - r i ^ 2 : ℝ) ≠ 0 := hT_pos.ne'
    have hnum : a_i + (Real.sqrt (1 - a_i) - r i) ^ 2 = 1 + (r i) ^ 2 - 2 * r i * Real.sqrt (1 - a_i) := by
      nlinarith
    dsimp only [T_i]
    rw [hnum]
    field_simp [h1pr, h1mr, hT_ne]
    ring
  refine ⟨ha_ge, ha_le, ?_⟩
  rw [halg, div_le_iff₀ hT_pos, mul_comm _ T_i, ← h3_diag]
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **Appendix A item 5 (Non-reciprocal transposition passivity):**
If `H` is dissipative (`-Im H ≥ 0`), then its transpose `Hᵀ` is also dissipative. -/
theorem transpose_isDissipative {H : Matrix ι ι ℂ} (hH : isDissipative H) :
    isDissipative Hᵀ := by
  unfold isDissipative at *
  have hImT : matIm Hᵀ = (matIm H)ᵀ := by
    ext i j
    simp [matIm, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  rw [hImT, ← Matrix.transpose_neg]
  exact hH.transpose

end OperatorLoewnerAndRedheffer

/-! ### Part 3: Coherent Fixed-Direction Cauchy--Schwarz Ceiling, Minkowski Thermal Bound, and Quantum Huygens Super-Absorber -/

section CoherentSuperAbsorption

/-- **Theorem 4.1 Part 3 (Monochromatic coherent fixed-direction Cauchy--Schwarz ceiling, Eq. (29)):**
For any finite `L_max` truncation (`Fin N`), any positive semidefinite absorption matrix
`M : Matrix (Fin N) (Fin N) ℂ`, and the incident plane-wave amplitude vector
`v_z(ℓ) = i^ℓ √(2ℓ + 1)`:
`Re(v_zᴴ M v_z) ≤ (∑_{ℓ < N} √(2ℓ + 1) √(Re M_{ℓℓ}))²`. -/
theorem coherent_monochromatic_cauchy_schwarz {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.PosSemidef) :
    let v : Fin N → ℂ := fun ℓ => Complex.I ^ (ℓ : ℕ) * (Real.sqrt (2 * (ℓ : ℝ) + 1) : ℂ)
    (star v ⬝ᵥ M *ᵥ v).re ≤
      (∑ ℓ : Fin N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (M ℓ ℓ).re) ^ 2 := by
  intro v
  -- First prove Cauchy-Schwarz for positive semidefinite matrix entries:
  -- ‖M i j‖ ≤ √(M i i).re * √(M j j).re
  have hdiag_nn : ∀ i : Fin N, 0 ≤ (M i i).re := fun i => by
    have h := (posSemidef_iff_re_nonneg.mp hM).2 (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hcs_entry : ∀ i j : Fin N, ‖M i j‖ ≤ Real.sqrt (M i i).re * Real.sqrt (M j j).re := by
    intro i j
    -- Test vector w = a • e_i + b • e_j gives 0 ≤ |a|² M_ii + |b|² M_jj + 2 Re(conj(a) b M_ij)
    have hquad : ∀ (a b : ℂ),
        0 ≤ (‖a‖ ^ 2 * (M i i).re + ‖b‖ ^ 2 * (M j j).re +
          2 * (starRingEnd ℂ a * b * M i j).re) := by
      intro a b
      set w : Fin N → ℂ := a • Pi.single i 1 + b • Pi.single j 1
      have h0 := (posSemidef_iff_re_nonneg.mp hM).2 w
      have hHerm : M j i = starRingEnd ℂ (M i j) := by
        have := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => X j i) hM.isHermitian.eq
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
      have heval : (star w ⬝ᵥ M *ᵥ w).re =
          ‖a‖ ^ 2 * (M i i).re + ‖b‖ ^ 2 * (M j j).re +
          2 * (starRingEnd ℂ a * b * M i j).re := by
        have hdot_ij : ∀ x y : Fin N,
            star (Pi.single x (1 : ℂ) : Fin N → ℂ) ⬝ᵥ M *ᵥ (Pi.single y 1) = M x y := fun x y => by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        have hexp : star w ⬝ᵥ M *ᵥ w =
            (star a * a) * M i i + (star b * b) * M j j +
            (star a * b) * M i j + (star b * a) * M j i := by
          have h1 : star w = star a • star (Pi.single i (1 : ℂ) : Fin N → ℂ) +
              star b • star (Pi.single j (1 : ℂ) : Fin N → ℂ) := by
            dsimp only [w]; rw [star_add, star_smul, star_smul]
          have h2 : M *ᵥ w = a • (M *ᵥ Pi.single i (1 : ℂ)) + b • (M *ᵥ Pi.single j (1 : ℂ)) := by
            dsimp only [w]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          rw [h1, h2, add_dotProduct, dotProduct_add, dotProduct_add,
              smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
              dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
              hdot_ij i i, hdot_ij i j, hdot_ij j i, hdot_ij j j]
          simp only [smul_eq_mul]
          ring
        rw [hexp, hHerm]
        have haa : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hbb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hconj_pair : (star b * a * starRingEnd ℂ (M i j)).re = (starRingEnd ℂ a * b * M i j).re := by
          have : star b * a * starRingEnd ℂ (M i j) = starRingEnd ℂ (starRingEnd ℂ a * b * M i j) := by
            simp [mul_comm, mul_left_comm]
          rw [this, Complex.conj_re]
        rw [haa, hbb]
        have hre1 : (((‖a‖ ^ 2 : ℝ) : ℂ) * M i i).re = ‖a‖ ^ 2 * (M i i).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hre2 : (((‖b‖ ^ 2 : ℝ) : ℂ) * M j j).re = ‖b‖ ^ 2 * (M j j).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [Complex.add_re, Complex.add_re, Complex.add_re, hre1, hre2, hconj_pair]
        have hst : star a = starRingEnd ℂ a := rfl
        rw [hst]
        ring
      linarith
    -- Pick a = t * e^{i arg(M i j)} (or a = t * M i j / ‖M i j‖), b = -1
    by_cases hMij : M i j = 0
    · rw [hMij, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hnorm_pos : 0 < ‖M i j‖ := norm_pos_iff.mpr hMij
      set u : ℂ := M i j / (‖M i j‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hnorm_pos), div_self hnorm_pos.ne']
      have hu_mul : starRingEnd ℂ u * M i j = (‖M i j‖ : ℂ) := by
        dsimp only [u]
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        have hne : (‖M i j‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
        push_cast
        field_simp [hne]
      -- For every real t, 0 ≤ t² M_ii + M_jj - 2 t ‖M_ij‖
      have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * (M i i).re - 2 * t * ‖M i j‖ + (M j j).re := by
        intro t
        have hq := hquad ((t : ℂ) * u) (-1)
        have hna : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 := by
          rw [norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
        have hnb : ‖(-1 : ℂ)‖ ^ 2 = 1 := by simp
        have hcross : (starRingEnd ℂ ((t : ℂ) * u) * (-1) * M i j).re = -(t * ‖M i j‖) := by
          have : starRingEnd ℂ ((t : ℂ) * u) * (-1) * M i j = -((t : ℂ) * (starRingEnd ℂ u * M i j)) := by
            simp [map_mul, Complex.conj_ofReal]; ring
          rw [this, hu_mul]
          simp
        rw [hna, hnb, hcross] at hq
        linarith
      -- Discriminant ≤ 0: ‖M i j‖² ≤ M_ii * M_jj
      have hsq_le : ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
        by_cases hMii : (M i i).re = 0
        · have hlin : ∀ t : ℝ, 2 * t * ‖M i j‖ ≤ (M j j).re := fun t => by
            have := hdisc t; rw [hMii, mul_zero, zero_sub] at this; linarith
          have hbig := hlin (((M j j).re + 1) / (2 * ‖M i j‖))
          have hne : 2 * ‖M i j‖ ≠ 0 := by positivity
          have : 2 * (((M j j).re + 1) / (2 * ‖M i j‖)) * ‖M i j‖ = (M j j).re + 1 := by
            field_simp [hne]
          linarith
        · have hMii_pos : 0 < (M i i).re := lt_of_le_of_ne (hdiag_nn i) (Ne.symm hMii)
          have hmin := hdisc (‖M i j‖ / (M i i).re)
          have hcalc : (‖M i j‖ / (M i i).re) ^ 2 * (M i i).re -
              2 * (‖M i j‖ / (M i i).re) * ‖M i j‖ + (M j j).re =
              ((M i i).re * (M j j).re - ‖M i j‖ ^ 2) / (M i i).re := by
            field_simp [hMii_pos.ne']; ring
          rw [hcalc] at hmin
          have := (div_nonneg_iff.mp hmin).resolve_right (fun h => by linarith) |>.1
          linarith
      have hrt : Real.sqrt (‖M i j‖ ^ 2) ≤ Real.sqrt ((M i i).re * (M j j).re) :=
        Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (hdiag_nn i)] at hrt
  -- Now bound Re(vᴴ M v) ≤ ∑_i ∑_j ‖v i‖ ‖v j‖ ‖M i j‖ ≤ (∑_i ‖v i‖ √M_ii)²
  have hv_norm : ∀ ℓ : Fin N, ‖v ℓ‖ = Real.sqrt (2 * (ℓ : ℝ) + 1) := fun ℓ => by
    dsimp only [v]
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_eq : (star v ⬝ᵥ M *ᵥ v).re = ∑ i : Fin N, ∑ j : Fin N, (star (v i) * M i j * v j).re := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  rw [hsum_eq]
  calc ∑ i : Fin N, ∑ j : Fin N, (star (v i) * M i j * v j).re
      ≤ ∑ i : Fin N, ∑ j : Fin N,
          (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (M i i).re) *
          (Real.sqrt (2 * (j : ℝ) + 1) * Real.sqrt (M j j).re) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc (star (v i) * M i j * v j).re
            ≤ ‖star (v i) * M i j * v j‖ := Complex.re_le_norm _
          _ = ‖v i‖ * ‖M i j‖ * ‖v j‖ := by rw [norm_mul, norm_mul, norm_star]
          _ = Real.sqrt (2 * (i : ℝ) + 1) * ‖M i j‖ * Real.sqrt (2 * (j : ℝ) + 1) := by
              rw [hv_norm i, hv_norm j]
          _ ≤ Real.sqrt (2 * (i : ℝ) + 1) * (Real.sqrt (M i i).re * Real.sqrt (M j j).re) *
              Real.sqrt (2 * (j : ℝ) + 1) := by
              have hnn1 : 0 ≤ Real.sqrt (2 * (i : ℝ) + 1) := Real.sqrt_nonneg _
              have hnn2 : 0 ≤ Real.sqrt (2 * (j : ℝ) + 1) := Real.sqrt_nonneg _
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcs_entry i j) hnn1) hnn2
          _ = (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (M i i).re) *
              (Real.sqrt (2 * (j : ℝ) + 1) * Real.sqrt (M j j).re) := by ring
    _ = (∑ ℓ : Fin N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (M ℓ ℓ).re) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

/-- **Theorem 4.1 Part 3 (Minkowski `L²` thermal coherent ceiling, Eq. (30)):**
Integrating the monochromatic coherent bound against the Maxwell--Boltzmann weight `β e^{-β E}`
and applying `L²` Cauchy--Schwarz / Minkowski gives:
`∫_0^∞ β e^{-β E} (∑_{ℓ < N} √(2ℓ+1) √(m_ℓ(E)))² dE ≤ (∑_{ℓ < N} √(2ℓ+1) √(I_ℓ^max))²`. -/
theorem coherent_thermal_minkowski {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (m : Fin N → ℝ → ℝ) (I_max : Fin N → ℝ)
    (hm_nn : ∀ ℓ E, 0 < E → 0 ≤ m ℓ E)
    (hI_nn : ∀ ℓ, 0 ≤ I_max ℓ)
    (hm_int : ∀ ℓ, IntegrableOn (fun E => thermalWeight β E * m ℓ E) (Ioi (0 : ℝ)) volume)
    (hm_cross_int : ∀ i j, IntegrableOn
      (fun E => thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) (Ioi (0 : ℝ)) volume)
    (hm_bound : ∀ ℓ, (∫ E in Ioi (0 : ℝ), thermalWeight β E * m ℓ E) ≤ I_max ℓ) :
    (∫ E in Ioi (0 : ℝ), thermalWeight β E *
        (∑ ℓ : Fin N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) ≤
      (∑ ℓ : Fin N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 := by
  -- Expand the square inside the integral and apply integral Cauchy-Schwarz to each cross term!
  have _ := hI_nn
  have hcs_int : ∀ i j : Fin N,
      (∫ E in Ioi (0 : ℝ), thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) ≤
        Real.sqrt (I_max i) * Real.sqrt (I_max j) := by
    intro i j
    set A := ∫ E in Ioi (0 : ℝ), thermalWeight β E * m i E
    set B := ∫ E in Ioi (0 : ℝ), thermalWeight β E * m j E
    set C := ∫ E in Ioi (0 : ℝ), thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))
    have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun E hE =>
      mul_nonneg (mul_nonneg (le_of_lt hβ) (le_of_lt (Real.exp_pos _))) (hm_nn i E hE)
    have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun E hE =>
      mul_nonneg (mul_nonneg (le_of_lt hβ) (le_of_lt (Real.exp_pos _))) (hm_nn j E hE)
    have hC_nn : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun E hE =>
      mul_nonneg (mul_nonneg (le_of_lt hβ) (le_of_lt (Real.exp_pos _)))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    -- Quadratic discriminant: ∀ t : ℝ, 0 ≤ t² A - 2 t C + B
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
      intro t
      have hcomb : t ^ 2 * A - 2 * t * C + B =
          ∫ E in Ioi (0 : ℝ), thermalWeight β E * (t * Real.sqrt (m i E) - Real.sqrt (m j E)) ^ 2 := by
        have hpt : ∀ E ∈ Ioi (0 : ℝ),
            thermalWeight β E * (t * Real.sqrt (m i E) - Real.sqrt (m j E)) ^ 2 =
            t ^ 2 * (thermalWeight β E * m i E) -
            2 * t * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) +
            (thermalWeight β E * m j E) := by
          intro E hE
          have hsi : (Real.sqrt (m i E)) ^ 2 = m i E := Real.sq_sqrt (hm_nn i E hE)
          have hsj : (Real.sqrt (m j E)) ^ 2 = m j E := Real.sq_sqrt (hm_nn j E hE)
          calc thermalWeight β E * (t * Real.sqrt (m i E) - Real.sqrt (m j E)) ^ 2
              = thermalWeight β E * (t ^ 2 * (Real.sqrt (m i E)) ^ 2 -
                  2 * t * (Real.sqrt (m i E) * Real.sqrt (m j E)) + (Real.sqrt (m j E)) ^ 2) := by ring
            _ = t ^ 2 * (thermalWeight β E * m i E) -
                  2 * t * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) +
                  (thermalWeight β E * m j E) := by rw [hsi, hsj]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hpt]
        have hi1 : IntegrableOn (fun E => t ^ 2 * (thermalWeight β E * m i E)) (Ioi (0 : ℝ)) volume :=
          (hm_int i).const_mul (t ^ 2)
        have hij1 : IntegrableOn (fun E => (2 * t) * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))))
            (Ioi (0 : ℝ)) volume := (hm_cross_int i j).const_mul (2 * t)
        have hsub_int : IntegrableOn (fun E => t ^ 2 * (thermalWeight β E * m i E) -
            (2 * t) * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))))
            (Ioi (0 : ℝ)) volume := hi1.sub hij1
        have hj1 := hm_int j
        have h_eq1 : (∫ E in Ioi (0 : ℝ), (t ^ 2 * (thermalWeight β E * m i E) -
            (2 * t) * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E)))) +
            (thermalWeight β E * m j E)) =
            (∫ E in Ioi (0 : ℝ), t ^ 2 * (thermalWeight β E * m i E) -
              (2 * t) * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E)))) + B :=
          integral_add hsub_int hj1
        have h_eq2 : (∫ E in Ioi (0 : ℝ), t ^ 2 * (thermalWeight β E * m i E) -
              (2 * t) * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E)))) =
            (∫ E in Ioi (0 : ℝ), t ^ 2 * (thermalWeight β E * m i E)) -
            (∫ E in Ioi (0 : ℝ), (2 * t) * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E)))) :=
          integral_sub hi1 hij1
        rw [show (fun E => t ^ 2 * (thermalWeight β E * m i E) -
            2 * t * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) +
            thermalWeight β E * m j E) =
            (fun E => (t ^ 2 * (thermalWeight β E * m i E) -
              (2 * t) * (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E)))) +
              (thermalWeight β E * m j E)) from rfl, h_eq1, h_eq2,
            integral_const_mul, integral_const_mul]
      rw [hcomb]
      exact setIntegral_nonneg measurableSet_Ioi fun E _ =>
        mul_nonneg (mul_nonneg (le_of_lt hβ) (le_of_lt (Real.exp_pos _))) (sq_nonneg _)
    have hC_sq : C ^ 2 ≤ A * B := by
      by_cases hA0 : A = 0
      · have hlin : ∀ t : ℝ, 2 * t * C ≤ B := fun t => by
          have := hquad t; rw [hA0, mul_zero, zero_sub] at this; linarith
        by_cases hC0 : C = 0
        · rw [hC0, hA0]; simp
        · have hCpos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
          have hbig := hlin ((B + 1) / (2 * C))
          have hne : 2 * C ≠ 0 := by positivity
          have : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hne]
          linarith
      · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hmin := hquad (C / A)
        have hcalc : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
          field_simp [hApos.ne']; ring
        rw [hcalc] at hmin
        have := (div_nonneg_iff.mp hmin).resolve_right (fun h => by linarith) |>.1
        linarith
    have hC_le : C ≤ Real.sqrt A * Real.sqrt B := by
      have := Real.sqrt_le_sqrt hC_sq
      rwa [Real.sqrt_sq hC_nn, Real.sqrt_mul hA_nn] at this
    exact hC_le.trans (mul_le_mul (Real.sqrt_le_sqrt (hm_bound i)) (Real.sqrt_le_sqrt (hm_bound j))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- Expand the finite double sum inside the integral
  have hexpand : ∀ E : ℝ,
      thermalWeight β E * (∑ ℓ : Fin N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
          (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))) := fun E => by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- Helper for finite sums of Bochner integrals on Ioi 0 (specialized to Fin N)
  have hint_integrable_sum : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ),
      (∀ k ∈ s, IntegrableOn (f k) (Ioi (0 : ℝ)) volume) →
      IntegrableOn (fun E => ∑ k ∈ s, f k E) (Ioi (0 : ℝ)) volume := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert b t hb iht =>
      have hb1 : IntegrableOn (f b) (Ioi (0 : ℝ)) volume := hf b (Finset.mem_insert_self b t)
      have ht1 : IntegrableOn (fun E => ∑ k ∈ t, f k E) (Ioi (0 : ℝ)) volume :=
        iht (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      have heq : (fun E => ∑ k ∈ insert b t, f k E) = fun E => f b E + ∑ k ∈ t, f k E := by
        ext E; exact Finset.sum_insert hb
      rw [heq]; exact hb1.add ht1
  have hint_sum : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ),
      (∀ k ∈ s, IntegrableOn (f k) (Ioi (0 : ℝ)) volume) →
      (∫ E in Ioi (0 : ℝ), ∑ k ∈ s, f k E) = ∑ k ∈ s, ∫ E in Ioi (0 : ℝ), f k E := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_int : IntegrableOn (f a) (Ioi (0 : ℝ)) volume := hf a (Finset.mem_insert_self a s)
      have hs_int : IntegrableOn (fun E => ∑ k ∈ s, f k E) (Ioi (0 : ℝ)) volume :=
        hint_integrable_sum s f (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      have heq : (fun E => ∑ k ∈ insert a s, f k E) = fun E => f a E + ∑ k ∈ s, f k E := by
        ext E; exact Finset.sum_insert ha
      rw [heq, integral_add ha_int hs_int, Finset.sum_insert ha,
          ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]
  simp_rw [hexpand]
  have houter := hint_sum Finset.univ
    (fun i E => ∑ j : Fin N,
      (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
        (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))))
    (fun i _ => hint_integrable_sum Finset.univ
      (fun j E => (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
        (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))))
      (fun j _ => (hm_cross_int i j).const_mul _))
  rw [houter]
  calc ∑ i : Fin N, ∫ E in Ioi (0 : ℝ), ∑ j : Fin N,
          (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
            (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E)))
      = ∑ i : Fin N, ∑ j : Fin N,
          (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
            ∫ E in Ioi (0 : ℝ), thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner := hint_sum (Finset.univ : Finset (Fin N))
          (fun j E => (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
            (thermalWeight β E * (Real.sqrt (m i E) * Real.sqrt (m j E))))
          (fun j _ => (hm_cross_int i j).const_mul _)
        rw [hinner]
        refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N,
          (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
            (Real.sqrt (I_max i) * Real.sqrt (I_max j)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hcs_int i j) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (∑ ℓ : Fin N, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- **Theorem 4.1 Part 3 (Exact 100%-saturating rank-1 Quantum Huygens super-absorber):**
For `M = û ûᴴ` on `{Y_{00}, Y_{10}}` with `û = (1/2, i√3/2)ᵀ`:
1. `M` is Hermitian, positive semidefinite, and idempotent (`M² = M`, hence `0 ≤ M ≤ I`).
2. Orientation-averaged absorption `Tr(M) = 1`.
3. Forward incidence along `+ẑ`: `v_{+ẑ}ᴴ M v_{+ẑ} = 4` (exact `4×` directional super-absorption).
4. Backward incidence along `-ẑ`: `v_{-ẑ}ᴴ M v_{-ẑ} = 1`.
5. Exact `100%` saturation of the coherent Cauchy--Schwarz ceiling Eq. (29):
   `(√1 √(Re M_{00}) + √3 √(Re M_{11}))² = 4 = Re(v_{+ẑ}ᴴ M v_{+ẑ})`. -/
theorem quantum_huygens_superabsorber_saturation :
    huygensM.PosSemidef ∧
    (1 - huygensM).PosSemidef ∧
    Matrix.trace huygensM = 1 ∧
    star incidentVecZ ⬝ᵥ huygensM *ᵥ incidentVecZ = 4 ∧
    star incidentVecNegZ ⬝ᵥ huygensM *ᵥ incidentVecNegZ = 1 ∧
    (Real.sqrt 1 * Real.sqrt (huygensM 0 0).re + Real.sqrt 3 * Real.sqrt (huygensM 1 1).re) ^ 2 =
      (star incidentVecZ ⬝ᵥ huygensM *ᵥ incidentVecZ).re := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq3c : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [sq]; exact_mod_cast hsq3
  have hu_norm : star huygensU ⬝ᵥ huygensU = 1 := by
    simp only [Fin.sum_univ_two, dotProduct, huygensU, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, map_div₀, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat, map_one]
    ring_nf; rw [Complex.I_sq, hsq3c]; ring
  -- Write huygensM = u_col * u_colᴴ
  have hM_Herm : huygensM.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp [huygensM, Matrix.conjTranspose_apply, mul_comm]
  have hM_quad : ∀ v : Fin 2 → ℂ, star v ⬝ᵥ huygensM *ᵥ v =
      (star v ⬝ᵥ huygensU) * starRingEnd ℂ (star v ⬝ᵥ huygensU) := fun v => by
    simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, huygensM, Matrix.of_apply,
      Pi.star_apply, Complex.star_def, map_add, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  have hM_psd : huygensM.PosSemidef := by
    rw [posSemidef_iff_re_nonneg]
    refine ⟨hM_Herm, fun v => ?_⟩
    rw [hM_quad, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_nonneg _
  have hM_sq : huygensM * huygensM = huygensM := by
    ext i j
    simp only [Matrix.mul_apply, huygensM, Matrix.of_apply, Fin.sum_univ_two]
    have h1 : huygensU i * starRingEnd ℂ (huygensU 0) * (huygensU 0 * starRingEnd ℂ (huygensU j)) +
        huygensU i * starRingEnd ℂ (huygensU 1) * (huygensU 1 * starRingEnd ℂ (huygensU j)) =
        huygensU i * starRingEnd ℂ (huygensU j) * (star huygensU ⬝ᵥ huygensU) := by
      simp only [Fin.sum_univ_two, dotProduct, Pi.star_apply, Complex.star_def]
      ring
    rw [h1, hu_norm, mul_one]
  have h1mM_psd : (1 - huygensM).PosSemidef := by
    have heq : 1 - huygensM = (1 - huygensM)ᴴ * (1 - huygensM) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hM_Herm.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_one, hM_sq]
      abel
    rw [heq]
    have := posSemidef_conjTranspose_mul (1 - huygensM) (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))
    simpa only [Matrix.mul_one] using this
  have hTr : Matrix.trace huygensM = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, huygensM, Matrix.of_apply,
      huygensU, Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, map_mul,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_one]
    ring_nf; rw [Complex.I_sq, hsq3c]; ring
  have hvZ_dot : star incidentVecZ ⬝ᵥ huygensU = 2 := by
    simp only [Fin.sum_univ_two, dotProduct, incidentVecZ, huygensU, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal, map_one]
    ring_nf; rw [Complex.I_sq, hsq3c]; ring
  have hvNegZ_dot : star incidentVecNegZ ⬝ᵥ huygensU = -1 := by
    simp only [Fin.sum_univ_two, dotProduct, incidentVecNegZ, huygensU, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one]
    ring_nf; rw [Complex.I_sq, hsq3c]; ring
  have hvZ : star incidentVecZ ⬝ᵥ huygensM *ᵥ incidentVecZ = 4 := by
    rw [hM_quad, hvZ_dot]; norm_num [map_ofNat]
  have hvNegZ : star incidentVecNegZ ⬝ᵥ huygensM *ᵥ incidentVecNegZ = 1 := by
    rw [hM_quad, hvNegZ_dot]; norm_num [map_neg, map_one]
  have hM00 : (huygensM 0 0).re = 1 / 4 := by
    have hval : huygensM 0 0 = (1 / 4 : ℂ) := by
      simp only [huygensM, Matrix.of_apply, huygensU, Matrix.cons_val_zero, map_div₀, map_one,
        map_ofNat]
      ring
    rw [hval]; norm_num
  have hM11 : (huygensM 1 1).re = 3 / 4 := by
    have hval : huygensM 1 1 = (3 / 4 : ℂ) := by
      simp only [huygensM, Matrix.of_apply, huygensU, Matrix.cons_val_one, Matrix.cons_val_zero,
        map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring_nf; rw [Complex.I_sq, hsq3c]; ring
    rw [hval]; norm_num
  have hSat : (Real.sqrt 1 * Real.sqrt (huygensM 0 0).re +
      Real.sqrt 3 * Real.sqrt (huygensM 1 1).re) ^ 2 =
      (star incidentVecZ ⬝ᵥ huygensM *ᵥ incidentVecZ).re := by
    rw [hvZ, hM00, hM11]
    have hr1 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hr3 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_one, hr1, hr3, one_mul]
    have hcalc : (1 / 2 + Real.sqrt 3 * (Real.sqrt 3 / 2)) ^ 2 =
        (1 / 2 + (Real.sqrt 3 * Real.sqrt 3) / 2) ^ 2 := by ring
    rw [hcalc, hsq3]
    norm_num
  exact ⟨hM_psd, h1mM_psd, hTr, hvZ, hvNegZ, hSat⟩

/-- **Concrete non-vacuous witness (Section 5.2):**
The explicit `2 × 2` Robin DtN matrix `robinOptF` is passive (`Im robinOptF = v_opt v_optᴴ ≥ 0`),
demonstrating that the passive non-spherical finite-range hypotheses of Theorems 2.1 and 4.1 are
simultaneously satisfiable by an explicit physical rank-1 dissipative scatterer. -/
theorem robinOptF_isPassive : isPassive robinOptF := by
  unfold isPassive
  rw [posSemidef_iff_re_nonneg]
  refine ⟨matIm_isHermitian robinOptF, fun v => ?_⟩
  set v0 : ℂ := ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)
  set v1 : ℂ := ((Real.sqrt 3 / (10 * Real.sqrt 2) : ℝ) : ℂ) * (-1 + 2 * Complex.I)
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hI_ne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  -- Check matIm robinOptF = rank-1 outer product ![v0, v1] * ![v0, v1]ᴴ
  have hrank1 : ∀ i j : Fin 2, matIm robinOptF i j = (![v0, v1] i) * starRingEnd ℂ (![v0, v1] j) := by
    intro i j
    have hsq2_pow : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq, hsq2]
    have hsq3_pow : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [sq, hsq3]
    fin_cases i <;> fin_cases j
    · change ((2 * Complex.I : ℂ)⁻¹) * (robinOptF 0 0 - starRingEnd ℂ (robinOptF 0 0)) =
        v0 * starRingEnd ℂ v0
      simp only [robinOptF, Matrix.cons_val_zero, v0, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_one, Complex.ofReal_ofNat, map_div₀, map_mul, map_one, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal]
      field_simp [hI_ne, hsqrt2_ne]
      rw [hsq2_pow]; ring
    · change ((2 * Complex.I : ℂ)⁻¹) * (robinOptF 0 1 - starRingEnd ℂ (robinOptF 1 0)) =
        v0 * starRingEnd ℂ v1
      simp only [robinOptF, Matrix.cons_val_zero, Matrix.cons_val_one, v0, v1,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat,
        map_div₀, map_mul, map_neg, map_add, map_one, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal]
      field_simp [hI_ne, hsqrt2_ne]
      rw [hsq2_pow]; ring_nf; rw [Complex.I_sq]; ring
    · change ((2 * Complex.I : ℂ)⁻¹) * (robinOptF 1 0 - starRingEnd ℂ (robinOptF 0 1)) =
        v1 * starRingEnd ℂ v0
      simp only [robinOptF, Matrix.cons_val_zero, Matrix.cons_val_one, v0, v1,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat,
        map_div₀, map_mul, map_sub, map_one, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal]
      field_simp [hI_ne, hsqrt2_ne]
      rw [hsq2_pow]; ring_nf; rw [Complex.I_sq]; ring
    · change ((2 * Complex.I : ℂ)⁻¹) * (robinOptF 1 1 - starRingEnd ℂ (robinOptF 1 1)) =
        v1 * starRingEnd ℂ v1
      simp only [robinOptF, Matrix.cons_val_zero, Matrix.cons_val_one, v1,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        map_div₀, map_mul, map_neg, map_add, map_one, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal]
      field_simp [hI_ne, hsqrt2_ne]
      rw [hsq2_pow, hsq3_pow]; ring_nf
      rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
      ring
  have hquad : star v ⬝ᵥ matIm robinOptF *ᵥ v =
      (star v ⬝ᵥ ![v0, v1]) * starRingEnd ℂ (star v ⬝ᵥ ![v0, v1]) := by
    simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, hrank1, Pi.star_apply, Complex.star_def,
      map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hquad, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact sq_nonneg _

/-- **Section 5.2 exact realization of the Quantum Huygens super-absorber at `k₀ R = 1/2`:**
At `k₀ R = 1/2`, the exact `ℓ = 0, 1` exterior DtN matrix is `L = diag(i/2, -4/5 + i/10)`
(with `P = diag(1/2, 1/10)`, Riccati--Hankel phase unitary `U_φ = diag(-i, (-1 - 2i)/√5)` up to
the common factor `e^{i/2}`, and hard-sphere `S_HS = diag(1, (3 + 4i)/5)` up to `e^{-i}`).
Matching `robinOptF` against `L` gives `H = -(robinOptF + L)⁻¹`, `T_res = resTMatrix U_φ P^{1/2} H`,
and `S = finiteRangeS S_HS T_res` satisfying `1 - Sᴴ * S = huygensM` identically. -/
theorem robinOptF_realizes_huygensM :
    let L : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![Complex.I / 2, -(4 : ℂ) / 5 + Complex.I / 10]
    let P_sqrt : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![(Real.sqrt (1 / 2) : ℂ), (Real.sqrt (1 / 10) : ℂ)]
    let U_phi : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![-Complex.I, (-1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ)]
    let S_HS : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![(1 : ℂ), (3 + 4 * Complex.I) / 5]
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      finiteRangeS S_HS (resTMatrix U_phi P_sqrt (herglotzOp robinOptF L))
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sᴴ * S = huygensM := by
  intro L P_sqrt U_phi S_HS S
  have hsq2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq5' : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq10' : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  -- Explicit inverse of `robinOptF + L` (exact determinant `-1/10`):
  let H_exp : Matrix (Fin 2) (Fin 2) ℂ :=
    ![![(7 : ℂ) * Complex.I / 4, -(Real.sqrt 3 : ℂ) * (2 - Complex.I) / 4],
      ![(Real.sqrt 3 : ℂ) * (2 + Complex.I) / 4, (25 : ℂ) * Complex.I / 4]]
  have hH_mul : (robinOptF + L) * (-H_exp) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
       simp [robinOptF, L, H_exp] <;>
       nlinarith [hsq3', Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  have hH_eq : herglotzOp robinOptF L = H_exp := by
    unfold herglotzOp
    have hinv : (robinOptF + L)⁻¹ = -H_exp := Matrix.inv_eq_right_inv hH_mul
    rw [hinv, neg_neg]
  -- Explicit closed form of `S`:
  let S_exp : Matrix (Fin 2) (Fin 2) ℂ :=
    ![![-(3 : ℂ) / 4, -(Real.sqrt 3 : ℂ) * Complex.I / 4],
      ![(Real.sqrt 3 : ℂ) * (-4 + 3 * Complex.I) / 20, (-3 - 4 * Complex.I) / 20]]
  have hS_eq : S = S_exp := by
    dsimp only [S, finiteRangeS, resTMatrix]
    rw [hH_eq]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
       simp [U_phi, P_sqrt, H_exp, S_HS, S_exp] <;>
       field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
         (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'] <;>
       (try simp only [hsq10']) <;> ring_nf <;> simp only [hsq2', hsq5'] <;> ring)
  rw [hS_eq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
     simp [S_exp, huygensM, huygensU, map_ofNat] <;>
     nlinarith [hsq3', Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)])

end CoherentSuperAbsorption

end QuantumScattering

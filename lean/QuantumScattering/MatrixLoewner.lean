-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs

/-!
# Complex Matrix Hermitian Parts, Schur Passivity, Cayley Contractivity, and Operator-Löwner Bounds

Self-contained proofs from Lean's standard axioms (zero external inputs) for:
* Hermitian decompositions `A = Re(A) + i Im(A)` and quadratic-form identities.
* Schur-complement passivity of `H_eff(E) = H_PP - H_PQ (H_QQ - E I)⁻¹ H_PQᴴ` (Theorem 2.1 Step 1).
* Square-root-free Löwner antitonicity of positive-definite matrix inversion `0 < B ≤ Y → Y⁻¹ ≤ B⁻¹`.
* Finite-subspace operator-Herglotz Löwner bound `0 < Im(-(F+L)⁻¹) ≤ (Im F + Im L)⁻¹ ≤ (Im L)⁻¹`
  (Theorem 2.1 Part 1 / Step 4).
* Shifted Cayley--Schur contractivity `‖R_in‖_op ≤ 1` for passive `F` (Theorem 3.1 Part 1 / Step 1).
* Exact three-line operator-Löwner factorization `Δ ≥ 0` and bound
  `Re G_sym ≤ diag((1 + r_i) / (1 - r_i))` (Theorem 4.1 Part 1 / Step 1).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QuantumScattering

section NoFin

variable {ι : Type*}

theorem matRe_isHermitian (A : Matrix ι ι ℂ) : (matRe A).IsHermitian := by
  rw [Matrix.IsHermitian, matRe, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [h2, add_comm]

theorem matIm_isHermitian (A : Matrix ι ι ℂ) : (matIm A).IsHermitian := by
  rw [Matrix.IsHermitian, matIm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
  have h2I : star ((2 * Complex.I : ℂ)⁻¹) = -((2 * Complex.I : ℂ)⁻¹) := by simp
  rw [h2I, neg_smul, ← smul_neg, neg_sub]

theorem mat_eq_re_add_I_im (A : Matrix ι ι ℂ) :
    A = matRe A + Complex.I • matIm A := by
  ext i j
  simp only [matRe, matIm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  ring

theorem mat_conjTranspose_eq_re_sub_I_im (A : Matrix ι ι ℂ) :
    Aᴴ = matRe A - Complex.I • matIm A := by
  ext i j
  simp only [matRe, matIm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  ring

theorem matRe_add (A B : Matrix ι ι ℂ) : matRe (A + B) = matRe A + matRe B := by
  ext i j
  simp only [matRe, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    star_add, smul_eq_mul]
  ring

theorem matIm_add (A B : Matrix ι ι ℂ) : matIm (A + B) = matIm A + matIm B := by
  ext i j
  simp only [matIm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, star_add, smul_eq_mul]
  ring

theorem matIm_sub (A B : Matrix ι ι ℂ) : matIm (A - B) = matIm A - matIm B := by
  ext i j
  simp only [matIm, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, star_sub, smul_eq_mul]
  ring

theorem matIm_neg (A : Matrix ι ι ℂ) : matIm (-A) = -matIm A := by
  ext i j
  simp only [matIm, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, star_neg, smul_eq_mul]
  ring

theorem matIm_conjTranspose_mul_mul {κ : Type*} [Fintype κ]
    (B : Matrix ι κ ℂ) (M : Matrix κ κ ℂ) :
    matIm (B * M * Bᴴ) = B * matIm M * Bᴴ := by
  simp only [matIm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end NoFin

section BasicHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem star_dotProduct_mulVec (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ Aᴴ *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype ι] in
theorem conjTranspose_diagonal (d : ι → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (star d) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

omit [Fintype ι] in
theorem matIm_real_smul_one (r : ℝ) :
    matIm (((r : ℂ)) • (1 : Matrix ι ι ℂ)) = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [matIm]
  · simp [matIm]

omit [Fintype ι] in
theorem matIm_complex_smul_one (E : ℂ) :
    matIm (E • (1 : Matrix ι ι ℂ)) = (E.im : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [matIm, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, mul_one, smul_eq_mul, Complex.star_def, Complex.sub_conj]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    push_cast
    field_simp [hI]
  · simp [matIm, hij]

omit [DecidableEq ι] in
theorem dotProduct_mulVec_matRe (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (matRe A) *ᵥ v = ((star v ⬝ᵥ A *ᵥ v).re : ℂ) := by
  have h2 : star v ⬝ᵥ (matRe A) *ᵥ v = (2 : ℂ)⁻¹ * (star v ⬝ᵥ A *ᵥ v + star v ⬝ᵥ Aᴴ *ᵥ v) := by
    simp only [matRe, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul]
  rw [h2, ← star_dotProduct_mulVec, Complex.star_def, Complex.add_conj]
  push_cast
  ring

omit [DecidableEq ι] in
theorem dotProduct_mulVec_matIm (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (matIm A) *ᵥ v = ((star v ⬝ᵥ A *ᵥ v).im : ℂ) := by
  have h2 : star v ⬝ᵥ (matIm A) *ᵥ v =
      (2 * Complex.I : ℂ)⁻¹ * (star v ⬝ᵥ A *ᵥ v - star v ⬝ᵥ Aᴴ *ᵥ v) := by
    simp only [matIm, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
      smul_eq_mul]
  rw [h2, ← star_dotProduct_mulVec, Complex.star_def, Complex.sub_conj]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  push_cast
  field_simp [hI]

omit [DecidableEq ι] in
theorem isHermitian_dotProduct_mulVec_im {M : Matrix ι ι ℂ} (hH : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ M *ᵥ v).im = 0 := by
  have hself : starRingEnd ℂ (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ v := by
    change star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ v
    rw [star_dotProduct_mulVec, hH.eq]
  exact Complex.conj_eq_iff_im.mp hself

omit [DecidableEq ι] in
theorem posSemidef_iff_re_nonneg {M : Matrix ι ι ℂ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, h⟩
    exact ⟨hH, fun v => (Complex.le_def.mp (h v)).1⟩
  · rintro ⟨hH, h⟩
    exact ⟨hH, fun v => Complex.le_def.mpr ⟨h v, (isHermitian_dotProduct_mulVec_im hH v).symm⟩⟩

omit [DecidableEq ι] in
theorem posDef_iff_re_pos {M : Matrix ι ι ℂ} :
    M.PosDef ↔ M.IsHermitian ∧ ∀ v : ι → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ M *ᵥ v).re := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, h⟩
    exact ⟨hH, fun v hv => (Complex.lt_def.mp (h hv)).1⟩
  · rintro ⟨hH, h⟩
    exact ⟨hH, fun v hv => Complex.lt_def.mpr ⟨h v hv, (isHermitian_dotProduct_mulVec_im hH v).symm⟩⟩

omit [DecidableEq ι] in
theorem posSemidef_add_posDef {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [posDef_iff_re_pos]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have ha := (posSemidef_iff_re_nonneg.mp hA).2 v
  have hb := (posDef_iff_re_pos.mp hB).2 v hv
  linarith

omit [DecidableEq ι] in
theorem posSemidef_smul_real {c : ℝ} (hc : 0 ≤ c) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    ((c : ℂ) • M).PosSemidef := by
  rw [posSemidef_iff_re_nonneg]
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.isHermitian.eq]
    simp
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc ((posSemidef_iff_re_nonneg.mp hM).2 v)

theorem posDef_smul_one {c : ℝ} (hc : 0 < c) :
    (((c : ℂ)) • (1 : Matrix ι ι ℂ)).PosDef := by
  rw [posDef_iff_re_pos]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpos : 0 < (star v ⬝ᵥ v).re := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
      have hterm_eq : ∀ j : ι, (starRingEnd ℂ (v j) * v j).re = (v j).re ^ 2 + (v j).im ^ 2 :=
        fun j => by simp [Complex.mul_re]; ring
      simp_rw [hterm_eq]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hvi_ne : v i ≠ 0 := hi
      have hterm : 0 < (v i).re ^ 2 + (v i).im ^ 2 := by
        by_contra hle
        have hle' : (v i).re ^ 2 + (v i).im ^ 2 ≤ 0 := le_of_not_gt hle
        exact hvi_ne (Complex.ext (by simp; nlinarith) (by simp; nlinarith))
      exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, hterm⟩
    exact mul_pos hc hpos

omit [DecidableEq ι] in
theorem posSemidef_mul_conjTranspose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℂ) {M : Matrix κ κ ℂ} (hM : M.PosSemidef) :
    (B * M * Bᴴ).PosSemidef := by
  rw [posSemidef_iff_re_nonneg]
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hM.isHermitian.eq, Matrix.mul_assoc]
  · have hvec : star v ⬝ᵥ (B * M * Bᴴ) *ᵥ v = star (Bᴴ *ᵥ v) ⬝ᵥ M *ᵥ (Bᴴ *ᵥ v) := by
      have hstar : star (Bᴴ *ᵥ v) = star v ᵥ* B := by
        simpa [Matrix.conjTranspose_conjTranspose] using Matrix.star_mulVec Bᴴ v
      rw [hstar, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
    rw [hvec]
    exact (posSemidef_iff_re_nonneg.mp hM).2 (Bᴴ *ᵥ v)

omit [DecidableEq ι] in
theorem posSemidef_conjTranspose_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ ι ℂ) {M : Matrix κ κ ℂ} (hM : M.PosSemidef) :
    (Bᴴ * M * B).PosSemidef := by
  simpa using posSemidef_mul_conjTranspose Bᴴ hM

theorem posDef_mul_conjTranspose_of_isUnit {B M : Matrix ι ι ℂ}
    (hB : IsUnit B) (hM : M.PosDef) : (B * M * Bᴴ).PosDef := by
  rw [posDef_iff_re_pos]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hM.isHermitian.eq, Matrix.mul_assoc]
  · have hvec : star v ⬝ᵥ (B * M * Bᴴ) *ᵥ v = star (Bᴴ *ᵥ v) ⬝ᵥ M *ᵥ (Bᴴ *ᵥ v) := by
      have hstar : star (Bᴴ *ᵥ v) = star v ᵥ* B := by
        simpa [Matrix.conjTranspose_conjTranspose] using Matrix.star_mulVec Bᴴ v
      rw [hstar, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
    rw [hvec]
    have hBh : IsUnit Bᴴ := by
      rcases hB with ⟨u, rfl⟩
      exact ⟨⟨(u : Matrix ι ι ℂ)ᴴ, ((u⁻¹ : Units _) : Matrix ι ι ℂ)ᴴ,
        by rw [← Matrix.conjTranspose_mul, u.inv_mul, Matrix.conjTranspose_one],
        by rw [← Matrix.conjTranspose_mul, u.mul_inv, Matrix.conjTranspose_one]⟩, rfl⟩
    have hne : Bᴴ *ᵥ v ≠ 0 := by
      intro h0
      exact hv ((Matrix.mulVec_injective_iff_isUnit.mpr hBh) (by simpa using h0))
    exact (posDef_iff_re_pos.mp hM).2 (Bᴴ *ᵥ v) hne

theorem isUnit_of_matIm_posDef {A : Matrix ι ι ℂ} (h : (matIm A).PosDef) : IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra hne
  have hsub : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hzero : star (u - v) ⬝ᵥ (matIm A) *ᵥ (u - v) = 0 := by
    rw [dotProduct_mulVec_matIm, hsub, dotProduct_zero, Complex.zero_im, Complex.ofReal_zero]
  have hpos := (posDef_iff_re_pos.mp h).2 (u - v) (sub_ne_zero.mpr hne)
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem isUnit_of_neg_matIm_posDef {A : Matrix ι ι ℂ} (h : (-matIm A).PosDef) : IsUnit A := by
  have hneg : (matIm (-A)).PosDef := by rwa [matIm_neg]
  exact isUnit_of_matIm_posDef hneg |>.neg |> fun hu => by simpa using hu

/-! ### 1. Schur-Complement Passivity of Closed-Channel Elimination (Theorem 2.1 Step 1) -/

/-- Exact matrix identity `Im(A⁻¹) = -(A⁻¹) * (Im A) * (A⁻¹)ᴴ` for any invertible `A`. -/
theorem matIm_inv {A : Matrix ι ι ℂ} (hA : IsUnit A) :
    matIm A⁻¹ = -(A⁻¹ * matIm A * (A⁻¹)ᴴ) := by
  let _ := hA.invertible
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_inv_of_invertible A
  have hinvA : A⁻¹ * A = 1 := Matrix.inv_mul_of_invertible A
  have hAh2 : Aᴴ * (A⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hinvA, Matrix.conjTranspose_one]
  have hsub : A⁻¹ - (A⁻¹)ᴴ = -(A⁻¹ * (A - Aᴴ) * (A⁻¹)ᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : A⁻¹ * A * (A⁻¹)ᴴ = (A⁻¹)ᴴ := by rw [hinvA, Matrix.one_mul]
    have h2 : A⁻¹ * Aᴴ * (A⁻¹)ᴴ = A⁻¹ := by rw [Matrix.mul_assoc, hAh2, Matrix.mul_one]
    rw [h1, h2, neg_sub]
  simp only [matIm, hsub, Matrix.mul_smul, Matrix.smul_mul, smul_neg]

omit [DecidableEq ι] in
/-- **Theorem 2.1 Step 1 (Schur-complement passivity):**
If `H_PP` and `H_QQ` are dissipative (`Im H_PP ≤ 0`, `Im H_QQ ≤ 0`) and `E = E₀ + iγ` with `γ > 0`,
then `H_QQ - E I` is invertible, `(H_QQ - E I)⁻¹` is passive (`Im ≥ 0`), and the Schur-complement
effective Hamiltonian `H_eff(E) = H_PP - H_PQ (H_QQ - E I)⁻¹ H_PQᴴ` is dissipative (`Im ≤ 0`). -/
theorem schur_complement_passive {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H_PP : Matrix ι ι ℂ) (H_QQ : Matrix κ κ ℂ) (H_PQ : Matrix ι κ ℂ)
    (E : ℂ) (hγ : 0 < E.im)
    (hPP : isDissipative H_PP) (hQQ : isDissipative H_QQ) :
    IsUnit (H_QQ - E • (1 : Matrix κ κ ℂ)) ∧
    isPassive (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ ∧
    isDissipative (schurEffHamiltonian H_PP H_QQ H_PQ E) := by
  have hNegIm : (-matIm (H_QQ - E • (1 : Matrix κ κ ℂ))).PosDef := by
    have heq : -matIm (H_QQ - E • (1 : Matrix κ κ ℂ)) =
        (-matIm H_QQ) + ((E.im : ℂ) • (1 : Matrix κ κ ℂ)) := by
      rw [matIm_sub, matIm_complex_smul_one, neg_sub, sub_eq_add_neg, add_comm]
    rw [heq]
    exact posSemidef_add_posDef hQQ (posDef_smul_one hγ)
  have hUnit : IsUnit (H_QQ - E • (1 : Matrix κ κ ℂ)) := isUnit_of_neg_matIm_posDef hNegIm
  have hInvPos : (matIm (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹).PosDef := by
    rw [matIm_inv hUnit]
    have heq : -((H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ *
        matIm (H_QQ - E • (1 : Matrix κ κ ℂ)) * (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ᴴ) =
        (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ *
        (-matIm (H_QQ - E • (1 : Matrix κ κ ℂ))) * (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ᴴ := by
      simp
    rw [heq]
    have hUnitInv : IsUnit (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ :=
      (Matrix.isUnit_nonsing_inv_iff).mpr hUnit
    exact posDef_mul_conjTranspose_of_isUnit hUnitInv hNegIm
  have hInvPass : isPassive (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ := hInvPos.posSemidef
  have hEff : isDissipative (schurEffHamiltonian H_PP H_QQ H_PQ E) := by
    unfold isDissipative schurEffHamiltonian
    rw [matIm_sub, neg_sub, sub_eq_add_neg, add_comm]
    have hterm : matIm (H_PQ * (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ * H_PQᴴ) =
        H_PQ * matIm (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ * H_PQᴴ :=
      matIm_conjTranspose_mul_mul H_PQ _
    rw [hterm]
    exact hPP.add (posSemidef_mul_conjTranspose H_PQ hInvPass)
  exact ⟨hUnit, hInvPass, hEff⟩

/-! ### 2. Square-Root-Free Löwner Antitonicity & Operator-Herglotz Bound (Theorem 2.1 Step 4) -/

/-- **Square-root-free Löwner antitonicity of positive-definite matrix inversion:**
If `0 < B ≤ Y`, then `Y⁻¹ ≤ B⁻¹`. Proved directly from `0 ≤ ⟨B⁻¹ v - Y⁻¹ v, B (B⁻¹ v - Y⁻¹ v)⟩`. -/
theorem loewner_inv_antitone {B Y : Matrix ι ι ℂ}
    (hB : B.PosDef) (hY : Y.PosDef) (hBY : loewnerLE B Y) :
    loewnerLE Y⁻¹ B⁻¹ := by
  unfold loewnerLE at *
  rw [posSemidef_iff_re_nonneg]
  refine ⟨hB.inv.isHermitian.sub hY.inv.isHermitian, fun v => ?_⟩
  let _ := hB.isUnit.invertible
  let _ := hY.isUnit.invertible
  set w : ι → ℂ := Y⁻¹ *ᵥ v
  set z : ι → ℂ := B⁻¹ *ᵥ v - w
  have hBz : B *ᵥ z = v - B *ᵥ w := by
    simp [z, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hYw : Y *ᵥ w = v := by
    simp [w, Matrix.mulVec_mulVec]
  have h0 : 0 ≤ (star z ⬝ᵥ B *ᵥ z).re := (posSemidef_iff_re_nonneg.mp hB.posSemidef).2 z
  have h1 : star z ⬝ᵥ B *ᵥ z =
      (star v ⬝ᵥ B⁻¹ *ᵥ v) - (star v ⬝ᵥ w) - (star w ⬝ᵥ v) + (star w ⬝ᵥ B *ᵥ w) := by
    rw [hBz]
    have hBinv_v : star (B⁻¹ *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ B⁻¹ *ᵥ v := by
      have hH := hB.inv.isHermitian
      rw [Matrix.star_mulVec, hH.eq, ← Matrix.dotProduct_mulVec]
    have hBinv_Bw : star (B⁻¹ *ᵥ v) ⬝ᵥ (B *ᵥ w) = star v ⬝ᵥ w := by
      have hH := hB.inv.isHermitian
      rw [Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.inv_mul_of_invertible, Matrix.vecMul_one]
    simp only [z, star_sub, sub_dotProduct, dotProduct_sub]
    rw [hBinv_v, hBinv_Bw]
    ring
  have hBYw : (star w ⬝ᵥ B *ᵥ w).re ≤ (star w ⬝ᵥ Y *ᵥ w).re := by
    have hdiff := (posSemidef_iff_re_nonneg.mp hBY).2 w
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hdiff
    linarith
  have hvw_eq : (star w ⬝ᵥ v).re = (star v ⬝ᵥ w).re := by
    have hc : star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have := congrArg Complex.re hc
    simpa [Complex.star_def] using this.symm
  rw [h1, Complex.add_re, Complex.sub_re, Complex.sub_re] at h0
  rw [hYw] at hBYw
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  change 0 ≤ (star v ⬝ᵥ B⁻¹ *ᵥ v).re - (star v ⬝ᵥ w).re
  linarith

/-- Exact algebraic identity `Im(-(F + L)⁻¹) = (F + L)⁻¹ * (Im (F + L)) * ((F + L)⁻¹)ᴴ`. -/
theorem matIm_herglotzOp {F L : Matrix ι ι ℂ} (hU : IsUnit (F + L)) :
    matIm (herglotzOp F L) = (F + L)⁻¹ * matIm (F + L) * ((F + L)⁻¹)ᴴ := by
  unfold herglotzOp
  rw [matIm_neg, matIm_inv hU, neg_neg]

/-- **Theorem 2.1 Part 1 / Step 4 (Operator-Herglotz Löwner bound):**
If `Im F ≥ 0` (passive interior) and `Im L > 0` (strictly positive exterior), then `F + L` is
invertible and `H = -(F + L)⁻¹` obeys
`0 < Im H ≤ (Im F + Im L)⁻¹ ≤ (Im L)⁻¹` in the matrix Löwner order. -/
theorem herglotzOp_loewner_bound {F L : Matrix ι ι ℂ}
    (hF : isPassive F) (hL : (matIm L).PosDef) :
    IsUnit (F + L) ∧
    (matIm (herglotzOp F L)).PosDef ∧
    loewnerLE (matIm (herglotzOp F L)) (matIm F + matIm L)⁻¹ ∧
    loewnerLE (matIm F + matIm L)⁻¹ (matIm L)⁻¹ ∧
    loewnerLE (matIm (herglotzOp F L)) (matIm L)⁻¹ := by
  set A : Matrix ι ι ℂ := F + L
  set X : Matrix ι ι ℂ := matRe A
  set Y : Matrix ι ι ℂ := matIm A
  have hYeq : Y = matIm F + matIm L := matIm_add F L
  have hY : Y.PosDef := by
    rw [hYeq]
    exact posSemidef_add_posDef hF hL
  have hA : IsUnit A := isUnit_of_matIm_posDef hY
  have hAinv : IsUnit A⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hA
  have hImH_eq : matIm (herglotzOp F L) = A⁻¹ * Y * (A⁻¹)ᴴ := matIm_herglotzOp hA
  have hImH_pos : (matIm (herglotzOp F L)).PosDef := by
    rw [hImH_eq]
    exact posDef_mul_conjTranspose_of_isUnit hAinv hY
  -- Direct 3-line algebraic proof of Y⁻¹ - Im H = A⁻¹ * (X * Y⁻¹ * X) * (A⁻¹)ᴴ ≥ 0
  have hle1 : loewnerLE (matIm (herglotzOp F L)) Y⁻¹ := by
    unfold loewnerLE
    let _ := hA.invertible
    let _ := hY.isUnit.invertible
    have hX_H : Xᴴ = X := (matRe_isHermitian A).eq
    have hA_decomp : A = X + Complex.I • Y := mat_eq_re_add_I_im A
    have hAh_decomp : Aᴴ = X - Complex.I • Y := mat_conjTranspose_eq_re_sub_I_im A
    have hAYinvAh : A * Y⁻¹ * Aᴴ - Y = X * Y⁻¹ * X := by
      have h1 : A * Y⁻¹ = X * Y⁻¹ + Complex.I • (1 : Matrix ι ι ℂ) := by
        rw [hA_decomp, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_inv_of_invertible]
      rw [h1, hAh_decomp, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_assoc X Y⁻¹ Y, Matrix.inv_mul_of_invertible, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    have hfact : Y⁻¹ - A⁻¹ * Y * (A⁻¹)ᴴ = A⁻¹ * (X * Y⁻¹ * X) * (A⁻¹)ᴴ := by
      rw [← hAYinvAh, Matrix.mul_sub, Matrix.sub_mul]
      have h1 : A⁻¹ * (A * Y⁻¹ * Aᴴ) * (A⁻¹)ᴴ = Y⁻¹ := by
        have hAhinv : Aᴴ * (A⁻¹)ᴴ = 1 := by
          rw [← Matrix.conjTranspose_mul, Matrix.inv_mul_of_invertible, Matrix.conjTranspose_one]
        calc A⁻¹ * (A * Y⁻¹ * Aᴴ) * (A⁻¹)ᴴ
            = (A⁻¹ * A) * Y⁻¹ * (Aᴴ * (A⁻¹)ᴴ) := by simp [Matrix.mul_assoc]
          _ = 1 * Y⁻¹ * 1 := by rw [Matrix.inv_mul_of_invertible, hAhinv]
          _ = Y⁻¹ := by simp
      rw [h1]
    rw [hImH_eq, hfact]
    have hXYX : (X * Y⁻¹ * X).PosSemidef := by
      have := posSemidef_mul_conjTranspose X hY.inv.posSemidef
      rwa [hX_H] at this
    exact posSemidef_mul_conjTranspose A⁻¹ hXYX
  have hle2 : loewnerLE Y⁻¹ (matIm L)⁻¹ := by
    refine loewner_inv_antitone hL hY ?_
    unfold loewnerLE
    rw [hYeq, add_sub_cancel_right]
    exact hF
  have hle3 : loewnerLE (matIm (herglotzOp F L)) (matIm L)⁻¹ := by
    unfold loewnerLE at *
    have : (matIm L)⁻¹ - matIm (herglotzOp F L) =
        ((matIm L)⁻¹ - Y⁻¹) + (Y⁻¹ - matIm (herglotzOp F L)) := by abel
    rw [this]
    exact hle2.add hle1
  refine ⟨hA, hImH_pos, ?_, ?_, hle3⟩
  · rwa [← hYeq]
  · rwa [← hYeq]

/-! ### 3. Shifted Cayley--Schur Contractivity (Theorem 3.1 Step 1) -/

/-- **Theorem 3.1 Step 1 (Finite-$R_0$ shifted Cayley--Schur contractivity):**
For passive `F` (`Im F ≥ 0`), any real shift `s`, and `c₀ > 0`, the denominator
`F + (s/4)I + i c₀ I` is invertible and `R_in = (F + (s/4)I - i c₀ I)(F + (s/4)I + i c₀ I)⁻¹`
is a contraction (`I - R_inᴴ R_in ≥ 0`). -/
theorem shiftedCayleyIn_contractive {F : Matrix ι ι ℂ} (hF : isPassive F) (s : ℝ) {c₀ : ℝ}
    (hc₀ : 0 < c₀) :
    IsUnit (F + ((s / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((c₀ : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ)) ∧
    isContractive (shiftedCayleyIn F s c₀) := by
  set P : Matrix ι ι ℂ := F + ((s / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ := P + ((c₀ : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ)
  set N : Matrix ι ι ℂ := P - ((c₀ : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ)
  have hImP : matIm P = matIm F := by
    dsimp only [P]
    rw [matIm_add, matIm_real_smul_one (s / 4), add_zero]
  have hImD : matIm D = matIm F + ((c₀ : ℂ) • (1 : Matrix ι ι ℂ)) := by
    have hci : ((c₀ : ℂ) * Complex.I).im = c₀ := by simp
    dsimp only [D]
    rw [matIm_add, hImP, matIm_complex_smul_one, hci]
  have hImD_pos : (matIm D).PosDef := by
    rw [hImD]
    exact posSemidef_add_posDef hF (posDef_smul_one hc₀)
  have hUnit : IsUnit D := isUnit_of_matIm_posDef hImD_pos
  refine ⟨hUnit, ?_⟩
  let _ := hUnit.invertible
  -- Exact identity: Dᴴ * D - Nᴴ * N = 4 c₀ * Im F
  have hdiff : Dᴴ * D - Nᴴ * N = ((4 * c₀ : ℝ) : ℂ) • matIm F := by
    have hDh : Dᴴ = Pᴴ - ((c₀ : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ) := by
      simp [D, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, sub_eq_add_neg]
    have hNh : Nᴴ = Pᴴ + ((c₀ : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ) := by
      simp [N, Matrix.conjTranspose_smul, sub_eq_add_neg]
    have hPdiff : P - Pᴴ = F - Fᴴ := by
      simp [P, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
    calc Dᴴ * D - Nᴴ * N
        = (Pᴴ - ((c₀ : ℂ) * Complex.I) • 1) * (P + ((c₀ : ℂ) * Complex.I) • 1) -
          (Pᴴ + ((c₀ : ℂ) * Complex.I) • 1) * (P - ((c₀ : ℂ) * Complex.I) • 1) := by
            rw [hDh, hNh]
      _ = (2 * (c₀ : ℂ) * Complex.I) • (Pᴴ - P) := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
              Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = ((4 * c₀ : ℝ) : ℂ) • matIm F := by
            have : Pᴴ - P = -(F - Fᴴ) := by rw [← hPdiff, neg_sub]
            rw [this, matIm]
            ext i j
            simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul]
            have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
            push_cast
            field_simp [hI]
            ring_nf
            rw [Complex.I_sq]
            ring
  -- Now 1 - Rᴴ R = (D⁻¹)ᴴ * (Dᴴ D - Nᴴ N) * D⁻¹ ≥ 0
  unfold isContractive shiftedCayleyIn
  change (1 - (N * D⁻¹)ᴴ * (N * D⁻¹)).PosSemidef
  have hfact : 1 - (N * D⁻¹)ᴴ * (N * D⁻¹) = (D⁻¹)ᴴ * (Dᴴ * D - Nᴴ * N) * D⁻¹ := by
    have hDhinv : (D⁻¹)ᴴ * Dᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_inv_of_invertible, Matrix.conjTranspose_one]
    rw [Matrix.conjTranspose_mul]
    calc 1 - (D⁻¹)ᴴ * Nᴴ * (N * D⁻¹)
        = (D⁻¹)ᴴ * Dᴴ * (D * D⁻¹) - (D⁻¹)ᴴ * Nᴴ * (N * D⁻¹) := by
            rw [hDhinv, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = (D⁻¹)ᴴ * (Dᴴ * D) * D⁻¹ - (D⁻¹)ᴴ * (Nᴴ * N) * D⁻¹ := by
            simp [Matrix.mul_assoc]
      _ = (D⁻¹)ᴴ * (Dᴴ * D - Nᴴ * N) * D⁻¹ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hfact, hdiff]
  exact posSemidef_conjTranspose_mul D⁻¹ (posSemidef_smul_real (by linarith) hF)

/-! ### 4. Three-Line Operator-Löwner Inequality (Theorem 4.1 Step 1) -/

/-- Any contraction `U` (`I - Uᴴ U ≥ 0`) satisfies `Re(U) ≤ I`, i.e., `I - (U + Uᴴ)/2 ≥ 0`. -/
theorem contractive_re_le_one {U : Matrix ι ι ℂ} (hU : isContractive U) :
    loewnerLE (matRe U) 1 := by
  unfold loewnerLE
  have hid : (1 : Matrix ι ι ℂ) - matRe U =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((1 - U)ᴴ * (1 - U) + (1 - Uᴴ * U)) := by
    ext i j
    simp only [matRe, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
    push_cast
    ring
  rw [hid]
  have hsq : ((1 - U)ᴴ * (1 - U)).PosSemidef := by
    have := posSemidef_conjTranspose_mul (1 - U) (Matrix.PosSemidef.one (n := ι) (R := ℂ))
    simpa only [Matrix.mul_one] using this
  exact posSemidef_smul_real (by norm_num) (hsq.add hU)

/-- If `0 ≤ r_i < 1` for all `i` and `U` is contractive, then `W = R^{1/2} U R^{1/2}` is strictly
contractive (`I - Wᴴ W > 0`), and therefore `I - W` is invertible. -/
theorem symmetrizedW_strictlyContractive {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    {U : Matrix ι ι ℂ} (hU : isContractive U) :
    isStrictlyContractive (symmetrizedW r U) ∧ IsUnit (1 - symmetrizedW r U) := by
  set W : Matrix ι ι ℂ := symmetrizedW r U
  set Rsqrt : Matrix ι ι ℂ := diagSqrt r
  have hRsqrt_H : Rsqrtᴴ = Rsqrt := by
    ext i j
    simp [Rsqrt, diagSqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all
  have hRsqrt_sq : Rsqrt * Rsqrt = diagReal r := by
    ext i j
    simp only [Rsqrt, diagSqrt, diagReal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · norm_cast
      exact Real.mul_self_sqrt (hr0 i)
    · rfl
  have hstrict : (1 - Wᴴ * W).PosDef := by
    have hsplit : 1 - Wᴴ * W =
        (1 - diagReal r) +
        Rsqrt * (1 - Uᴴ * U) * Rsqrt +
        Rsqrt * Uᴴ * (1 - diagReal r) * U * Rsqrt := by
      have hWh : Wᴴ = Rsqrt * Uᴴ * Rsqrt := by
        change (Rsqrt * U * Rsqrt)ᴴ = Rsqrt * Uᴴ * Rsqrt
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRsqrt_H, Matrix.mul_assoc]
      have hWhW : Wᴴ * W = Rsqrt * Uᴴ * diagReal r * U * Rsqrt := by
        rw [hWh]
        calc Rsqrt * Uᴴ * Rsqrt * (Rsqrt * U * Rsqrt)
            = Rsqrt * Uᴴ * (Rsqrt * Rsqrt) * U * Rsqrt := by simp [Matrix.mul_assoc]
          _ = Rsqrt * Uᴴ * diagReal r * U * Rsqrt := by rw [hRsqrt_sq]
      rw [hWhW]
      calc 1 - Rsqrt * Uᴴ * diagReal r * U * Rsqrt
          = (1 - Rsqrt * Rsqrt) + Rsqrt * (1 - Uᴴ * U) * Rsqrt +
            Rsqrt * Uᴴ * (1 - diagReal r) * U * Rsqrt := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
              abel
        _ = (1 - diagReal r) + Rsqrt * (1 - Uᴴ * U) * Rsqrt +
            Rsqrt * Uᴴ * (1 - diagReal r) * U * Rsqrt := by rw [hRsqrt_sq]
    have h1mR : (1 - diagReal r).PosDef := by
      have heq : (1 : Matrix ι ι ℂ) - diagReal r = Matrix.diagonal (fun i => ((1 - r i : ℝ) : ℂ)) := by
        ext i j
        simp [diagReal, Matrix.one_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      rw [heq, posDef_iff_re_pos]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [Matrix.IsHermitian]
        ext i j
        simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        split_ifs with h1 h2 <;> simp_all
      · simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply,
          Complex.star_def]
        have hterm_eq : ∀ j, (starRingEnd ℂ (v j) * (((1 - r j : ℝ) : ℂ) * v j)).re =
            (1 - r j) * ((v j).re ^ 2 + (v j).im ^ 2) := fun j => by
          simp [Complex.mul_re, Complex.mul_im]
          ring
        simp_rw [hterm_eq]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
        have hvi_ne : v i ≠ 0 := hi
        have hpos_i : 0 < (1 - r i) * ((v i).re ^ 2 + (v i).im ^ 2) := by
          have hv2 : 0 < (v i).re ^ 2 + (v i).im ^ 2 := by
            by_contra hle
            have hle' : (v i).re ^ 2 + (v i).im ^ 2 ≤ 0 := le_of_not_gt hle
            exact hvi_ne (Complex.ext (by simp; nlinarith) (by simp; nlinarith))
          exact mul_pos (by linarith [hr1 i]) hv2
        exact Finset.sum_pos' (fun j _ => mul_nonneg (by linarith [hr1 j]) (by positivity))
          ⟨i, Finset.mem_univ i, hpos_i⟩
    have hterm2 : (Rsqrt * (1 - Uᴴ * U) * Rsqrt).PosSemidef := by
      simpa [hRsqrt_H] using posSemidef_mul_conjTranspose Rsqrt hU
    have hterm3 : (Rsqrt * Uᴴ * (1 - diagReal r) * U * Rsqrt).PosSemidef := by
      have heq : Rsqrt * Uᴴ * (1 - diagReal r) * U * Rsqrt =
          (U * Rsqrt)ᴴ * (1 - diagReal r) * (U * Rsqrt) := by
        simp [Matrix.conjTranspose_mul, hRsqrt_H, Matrix.mul_assoc]
      rw [heq]
      exact posSemidef_conjTranspose_mul (U * Rsqrt) h1mR.posSemidef
    rw [hsplit, add_assoc]
    have := posSemidef_add_posDef (hterm2.add hterm3) h1mR
    rwa [add_comm] at this
  -- From I - Wᴴ W > 0, conclude I - W is invertible
  have hUnit : IsUnit (1 - W) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    by_contra hne
    have hsub : (1 - W) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hWz : W *ᵥ (u - v) = u - v := by
      have : (u - v) - W *ᵥ (u - v) = 0 := by simpa [Matrix.sub_mulVec] using hsub
      exact (sub_eq_zero.mp this).symm
    have hzero : star (u - v) ⬝ᵥ (1 - Wᴴ * W) *ᵥ (u - v) = 0 := by
      have hstarW : star (W *ᵥ (u - v)) = star (u - v) ᵥ* Wᴴ := Matrix.star_mulVec W (u - v)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, hWz,
          Matrix.dotProduct_mulVec, ← hstarW, hWz, sub_self]
    have hpos := (posDef_iff_re_pos.mp hstrict).2 (u - v) (sub_ne_zero.mpr hne)
    rw [hzero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hstrict, hUnit⟩

/-- **Theorem 4.1 Part 1 / Step 1 (Exact three-line operator-Löwner factorization & bound):**
For any diagonal `R = diag(r_i)` with `0 ≤ r_i < 1`, any contraction `U` (`I - Uᴴ U ≥ 0`),
`W = R^{1/2} U R^{1/2}`, `D = diag((1 - r_i)⁻¹)`, and `G_sym = (I + W)(I - W)⁻¹`:
1. Exact three-line factorization:
   `Δ := (I - Wᴴ)(2D - I)(I - W) - (I - Wᴴ W) = 2 R^{1/2} [(I - Uᴴ)(D - I)(I - U) + (I - Re U)] R^{1/2} ≥ 0`.
2. Exact operator-Löwner inequality (Eq. (28)):
   `Re G_sym ≤ diag((1 + r_i) / (1 - r_i))`. -/
theorem operator_loewner_G_bound {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    {U : Matrix ι ι ℂ} (hU : isContractive U) :
    let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (((1 - r i)⁻¹ : ℝ) : ℂ))
    let W : Matrix ι ι ℂ := symmetrizedW r U
    let Delta : Matrix ι ι ℂ := (1 - Wᴴ) * ((2 : ℂ) • D - 1) * (1 - W) - (1 - Wᴴ * W)
    Delta = ((2 : ℂ) • diagSqrt r) *
        ((1 - Uᴴ) * (D - 1) * (1 - U) + (1 - matRe U)) * diagSqrt r ∧
    Delta.PosSemidef ∧
    loewnerLE (matRe (symmetrizedG r U))
      (Matrix.diagonal (fun i => (((1 + r i) / (1 - r i) : ℝ) : ℂ))) := by
  intro D W Delta
  set Rsqrt : Matrix ι ι ℂ := diagSqrt r
  have hRsqrt_H : Rsqrtᴴ = Rsqrt := by
    ext i j
    simp [Rsqrt, diagSqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all
  have hDm1_eq : D - 1 = Matrix.diagonal (fun i => ((r i / (1 - r i) : ℝ) : ℂ)) := by
    ext i j
    simp only [D, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · have hne : (1 - r i : ℝ) ≠ 0 := by linarith [hr1 i]
      norm_cast
      field_simp [hne]
      ring
    · simp
  have hRsqrt_D_Rsqrt : Rsqrt * D * Rsqrt = D - 1 := by
    rw [hDm1_eq]
    ext i j
    simp only [Rsqrt, diagSqrt, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · norm_cast
      calc Real.sqrt (r i) * (1 - r i)⁻¹ * Real.sqrt (r i)
          = (Real.sqrt (r i) * Real.sqrt (r i)) * (1 - r i)⁻¹ := by ring
        _ = r i * (1 - r i)⁻¹ := by rw [Real.mul_self_sqrt (hr0 i)]
        _ = r i / (1 - r i) := by rw [div_eq_mul_inv]
    · rfl
  have h2Dm1_eq : (2 : ℂ) • D - 1 = Matrix.diagonal (fun i => (((1 + r i) / (1 - r i) : ℝ) : ℂ)) := by
    ext i j
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs with h
    · have hne : (1 - r i : ℝ) ≠ 0 := by linarith [hr1 i]
      norm_cast
      field_simp [hne]
      ring
    · simp
  -- Step 1: exact factorization of Delta
  have hDelta_eq : Delta = ((2 : ℂ) • Rsqrt) *
      ((1 - Uᴴ) * (D - 1) * (1 - U) + (1 - matRe U)) * Rsqrt := by
    have hW_eq : W = Rsqrt * U * Rsqrt := rfl
    have hWh : Wᴴ = Rsqrt * Uᴴ * Rsqrt := by
      rw [hW_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRsqrt_H, Matrix.mul_assoc]
    have hWhDW : Wᴴ * D * W = Rsqrt * Uᴴ * (D - 1) * U * Rsqrt := by
      rw [hWh, hW_eq]
      calc Rsqrt * Uᴴ * Rsqrt * D * (Rsqrt * U * Rsqrt)
          = Rsqrt * Uᴴ * (Rsqrt * D * Rsqrt) * U * Rsqrt := by simp [Matrix.mul_assoc]
        _ = Rsqrt * Uᴴ * (D - 1) * U * Rsqrt := by rw [hRsqrt_D_Rsqrt]
    have hW_2Dm1 : ((2 : ℂ) • D - 1) * W =
        ((2 : ℂ) • Rsqrt) * (D - 1) * U * Rsqrt + Rsqrt * U * Rsqrt := by
      have hdiag : ((2 : ℂ) • D - 1) * Rsqrt = (2 : ℂ) • (Rsqrt * (D - 1)) + Rsqrt := by
        rw [h2Dm1_eq, hDm1_eq]
        ext i j
        simp only [Rsqrt, diagSqrt, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
          Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs with h
        · have hne : (1 - r i : ℝ) ≠ 0 := by linarith [hr1 i]
          norm_cast
          field_simp [hne]
          ring
        · simp
      calc ((2 : ℂ) • D - 1) * W
          = (((2 : ℂ) • D - 1) * Rsqrt) * U * Rsqrt := by rw [hW_eq]; simp [Matrix.mul_assoc]
        _ = ((2 : ℂ) • (Rsqrt * (D - 1)) + Rsqrt) * U * Rsqrt := by rw [hdiag]
        _ = ((2 : ℂ) • Rsqrt) * (D - 1) * U * Rsqrt + Rsqrt * U * Rsqrt := by
              simp [Matrix.add_mul, Matrix.mul_assoc]
    have hWh_2Dm1 : Wᴴ * ((2 : ℂ) • D - 1) =
        ((2 : ℂ) • Rsqrt) * Uᴴ * (D - 1) * Rsqrt + Rsqrt * Uᴴ * Rsqrt := by
      have hdiag : Rsqrt * ((2 : ℂ) • D - 1) = (2 : ℂ) • ((D - 1) * Rsqrt) + Rsqrt := by
        rw [h2Dm1_eq, hDm1_eq]
        ext i j
        simp only [Rsqrt, diagSqrt, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
          Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs with h
        · have hne : (1 - r i : ℝ) ≠ 0 := by linarith [hr1 i]
          norm_cast
          field_simp [hne]
          ring
        · simp
      calc Wᴴ * ((2 : ℂ) • D - 1)
          = Rsqrt * Uᴴ * (Rsqrt * ((2 : ℂ) • D - 1)) := by rw [hWh]; simp [Matrix.mul_assoc]
        _ = Rsqrt * Uᴴ * ((2 : ℂ) • ((D - 1) * Rsqrt) + Rsqrt) := by rw [hdiag]
        _ = ((2 : ℂ) • Rsqrt) * Uᴴ * (D - 1) * Rsqrt + Rsqrt * Uᴴ * Rsqrt := by
              simp [Matrix.mul_add, Matrix.mul_assoc]
    have hLHS : Delta = (2 : ℂ) • (D - 1) - Wᴴ * ((2 : ℂ) • D - 1) - ((2 : ℂ) • D - 1) * W +
        (2 : ℂ) • (Wᴴ * D * W) := by
      dsimp only [Delta]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    have h2Rsqrt_Dm1 : (2 : ℂ) • (D - 1) = ((2 : ℂ) • Rsqrt) * (D - 1) * Rsqrt +
        (2 : ℂ) • (Rsqrt * Rsqrt) := by
      rw [hDm1_eq]
      have hmul3 : ((2 : ℂ) • Rsqrt) * Matrix.diagonal (fun i => ((r i / (1 - r i) : ℝ) : ℂ)) * Rsqrt =
          Matrix.diagonal (fun i => ((2 * Real.sqrt (r i) * (r i / (1 - r i)) * Real.sqrt (r i) : ℝ) : ℂ)) := by
        rw [Matrix.smul_mul, Matrix.smul_mul]
        ext i j
        simp only [Rsqrt, diagSqrt, Matrix.smul_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, smul_eq_mul]
        split_ifs with h
        · push_cast; ring
        · simp
      rw [hmul3]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Rsqrt, diagSqrt, Matrix.smul_apply, Matrix.add_apply,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, smul_eq_mul]
        have hne : (1 - r i : ℝ) ≠ 0 := by linarith [hr1 i]
        have hsq : Real.sqrt (r i) * Real.sqrt (r i) = r i := Real.mul_self_sqrt (hr0 i)
        norm_cast
        have h1 : 2 * Real.sqrt (r i) * (r i / (1 - r i)) * Real.sqrt (r i) =
            2 * (r i / (1 - r i)) * r i := by
          calc 2 * Real.sqrt (r i) * (r i / (1 - r i)) * Real.sqrt (r i)
              = 2 * (r i / (1 - r i)) * (Real.sqrt (r i) * Real.sqrt (r i)) := by ring
            _ = 2 * (r i / (1 - r i)) * r i := by rw [hsq]
        rw [h1, hsq]
        field_simp [hne]
        ring
      · simp [Rsqrt, diagSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij]
    have h2matRe : (2 : ℂ) • (1 - matRe U) = (2 : ℂ) • (1 : Matrix ι ι ℂ) - U - Uᴴ := by
      ext i j
      simp only [matRe, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hLHS, hWhDW, hW_2Dm1, hWh_2Dm1, h2Rsqrt_Dm1]
    have hRHS : ((2 : ℂ) • Rsqrt) * ((1 - Uᴴ) * (D - 1) * (1 - U) + (1 - matRe U)) * Rsqrt =
        ((2 : ℂ) • Rsqrt) * (D - 1) * Rsqrt - ((2 : ℂ) • Rsqrt) * (D - 1) * U * Rsqrt -
        ((2 : ℂ) • Rsqrt) * Uᴴ * (D - 1) * Rsqrt + ((2 : ℂ) • Rsqrt) * Uᴴ * (D - 1) * U * Rsqrt +
        (2 : ℂ) • (Rsqrt * Rsqrt) - Rsqrt * U * Rsqrt - Rsqrt * Uᴴ * Rsqrt := by
      have h1 : ((2 : ℂ) • Rsqrt) * (1 - matRe U) * Rsqrt =
          (2 : ℂ) • (Rsqrt * Rsqrt) - Rsqrt * U * Rsqrt - Rsqrt * Uᴴ * Rsqrt := by
        calc ((2 : ℂ) • Rsqrt) * (1 - matRe U) * Rsqrt
            = Rsqrt * ((2 : ℂ) • (1 - matRe U)) * Rsqrt := by simp
          _ = Rsqrt * ((2 : ℂ) • 1 - U - Uᴴ) * Rsqrt := by rw [h2matRe]
          _ = (2 : ℂ) • (Rsqrt * Rsqrt) - Rsqrt * U * Rsqrt - Rsqrt * Uᴴ * Rsqrt := by
                simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.add_mul, h1]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_assoc]
      abel
    rw [hRHS]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
    abel
  -- Step 2: Delta ≥ 0
  have hDm1_psd : (D - 1).PosSemidef := by
    rw [hDm1_eq]
    refine Matrix.PosSemidef.diagonal (fun i => ?_)
    have hnn : 0 ≤ r i / (1 - r i) := div_nonneg (hr0 i) (by linarith [hr1 i])
    exact Complex.zero_le_real.mpr hnn
  have hDelta_psd : Delta.PosSemidef := by
    rw [hDelta_eq]
    have hmid : ((1 - Uᴴ) * (D - 1) * (1 - U) + (1 - matRe U)).PosSemidef := by
      have h1 : ((1 - Uᴴ) * (D - 1) * (1 - U)).PosSemidef := by
        have heq : 1 - Uᴴ = (1 - U)ᴴ := by simp [Matrix.conjTranspose_sub]
        rw [heq]
        exact posSemidef_conjTranspose_mul (1 - U) hDm1_psd
      exact h1.add (contractive_re_le_one hU)
    have h2 : (((2 : ℝ) : ℂ) • (Rsqrt * ((1 - Uᴴ) * (D - 1) * (1 - U) + (1 - matRe U)) * Rsqrt)).PosSemidef :=
      posSemidef_smul_real (by norm_num) (by simpa [hRsqrt_H] using posSemidef_mul_conjTranspose Rsqrt hmid)
    simpa [Matrix.smul_mul] using h2
  -- Step 3: Conjugate by (I - W)⁻¹ to get Re G_sym ≤ 2D - I = diag((1+r)/(1-r))
  have hloewner : loewnerLE (matRe (symmetrizedG r U))
      (Matrix.diagonal (fun i => (((1 + r i) / (1 - r i) : ℝ) : ℂ))) := by
    rw [← h2Dm1_eq]
    unfold loewnerLE
    have hUnit : IsUnit (1 - W) := (symmetrizedW_strictlyContractive hr0 hr1 hU).2
    let _ := hUnit.invertible
    have hReG : matRe (symmetrizedG r U) = ((1 - W)⁻¹)ᴴ * (1 - Wᴴ * W) * (1 - W)⁻¹ := by
      unfold symmetrizedG matRe
      change ((2 : ℂ)⁻¹) • ((1 + W) * (1 - W)⁻¹ + ((1 + W) * (1 - W)⁻¹)ᴴ) =
          ((1 - W)⁻¹)ᴴ * (1 - Wᴴ * W) * (1 - W)⁻¹
      have h1 : (1 - W)ᴴ * (1 + W) + (1 + W)ᴴ * (1 - W) = (2 : ℂ) • (1 - Wᴴ * W) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
          Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have h2 : ((1 - W)⁻¹)ᴴ * (1 - W)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, Matrix.mul_inv_of_invertible, Matrix.conjTranspose_one]
      have h3 : (1 - W) * (1 - W)⁻¹ = 1 := Matrix.mul_inv_of_invertible (1 - W)
      calc ((2 : ℂ)⁻¹) • ((1 + W) * (1 - W)⁻¹ + ((1 + W) * (1 - W)⁻¹)ᴴ)
          = ((2 : ℂ)⁻¹) • (((1 - W)⁻¹)ᴴ * ((1 - W)ᴴ * (1 + W)) * (1 - W)⁻¹ +
              ((1 - W)⁻¹)ᴴ * ((1 + W)ᴴ * (1 - W)) * (1 - W)⁻¹) := by
              rw [Matrix.conjTranspose_mul]
              have ha : ((1 - W)⁻¹)ᴴ * ((1 - W)ᴴ * (1 + W)) * (1 - W)⁻¹ = (1 + W) * (1 - W)⁻¹ := by
                calc ((1 - W)⁻¹)ᴴ * ((1 - W)ᴴ * (1 + W)) * (1 - W)⁻¹
                    = (((1 - W)⁻¹)ᴴ * (1 - W)ᴴ) * (1 + W) * (1 - W)⁻¹ := by simp [Matrix.mul_assoc]
                  _ = (1 + W) * (1 - W)⁻¹ := by rw [h2, Matrix.one_mul]
              have hb : ((1 - W)⁻¹)ᴴ * ((1 + W)ᴴ * (1 - W)) * (1 - W)⁻¹ = ((1 - W)⁻¹)ᴴ * (1 + W)ᴴ := by
                calc ((1 - W)⁻¹)ᴴ * ((1 + W)ᴴ * (1 - W)) * (1 - W)⁻¹
                    = ((1 - W)⁻¹)ᴴ * (1 + W)ᴴ * ((1 - W) * (1 - W)⁻¹) := by simp [Matrix.mul_assoc]
                  _ = ((1 - W)⁻¹)ᴴ * (1 + W)ᴴ := by rw [h3, Matrix.mul_one]
              rw [ha, hb]
        _ = ((2 : ℂ)⁻¹) • (((1 - W)⁻¹)ᴴ * ((1 - W)ᴴ * (1 + W) + (1 + W)ᴴ * (1 - W)) * (1 - W)⁻¹) := by
              simp [Matrix.mul_add, Matrix.add_mul]
        _ = ((2 : ℂ)⁻¹) • (((1 - W)⁻¹)ᴴ * ((2 : ℂ) • (1 - Wᴴ * W)) * (1 - W)⁻¹) := by rw [h1]
        _ = ((1 - W)⁻¹)ᴴ * (1 - Wᴴ * W) * (1 - W)⁻¹ := by simp [smul_smul]
    have hconj : ((2 : ℂ) • D - 1) - matRe (symmetrizedG r U) =
        ((1 - W)⁻¹)ᴴ * Delta * (1 - W)⁻¹ := by
      have h2 : ((1 - W)⁻¹)ᴴ * (1 - Wᴴ) = 1 := by
        have : 1 - Wᴴ = (1 - W)ᴴ := by simp [Matrix.conjTranspose_sub]
        rw [this, ← Matrix.conjTranspose_mul, Matrix.mul_inv_of_invertible,
            Matrix.conjTranspose_one]
      have h3 : (1 - W) * (1 - W)⁻¹ = 1 := Matrix.mul_inv_of_invertible (1 - W)
      have ha : ((1 - W)⁻¹)ᴴ * ((1 - Wᴴ) * ((2 : ℂ) • D - 1) * (1 - W)) * (1 - W)⁻¹ =
          (2 : ℂ) • D - 1 := by
        calc ((1 - W)⁻¹)ᴴ * ((1 - Wᴴ) * ((2 : ℂ) • D - 1) * (1 - W)) * (1 - W)⁻¹
            = (((1 - W)⁻¹)ᴴ * (1 - Wᴴ)) * ((2 : ℂ) • D - 1) * ((1 - W) * (1 - W)⁻¹) := by
                simp [Matrix.mul_assoc]
          _ = (2 : ℂ) • D - 1 := by rw [h2, h3, Matrix.one_mul, Matrix.mul_one]
      calc ((2 : ℂ) • D - 1) - matRe (symmetrizedG r U)
          = ((1 - W)⁻¹)ᴴ * ((1 - Wᴴ) * ((2 : ℂ) • D - 1) * (1 - W)) * (1 - W)⁻¹ -
            ((1 - W)⁻¹)ᴴ * (1 - Wᴴ * W) * (1 - W)⁻¹ := by rw [ha, hReG]
        _ = ((1 - W)⁻¹)ᴴ * Delta * (1 - W)⁻¹ := by
            dsimp only [Delta]; rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hconj]
    exact posSemidef_conjTranspose_mul (1 - W)⁻¹ hDelta_psd
  exact ⟨hDelta_eq, hDelta_psd, hloewner⟩

end BasicHermitian

end QuantumScattering

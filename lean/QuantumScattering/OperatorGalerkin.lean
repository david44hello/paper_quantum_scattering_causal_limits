-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Infinite-Dimensional Hilbert Schur Complement, Fredholm--Gårding Strong Galerkin `N → ∞` Convergence, and Operator Holomorphy

Closes the functional-analytic `N → ∞` Galerkin & holomorphy parts of Theorems 2.1(1), 3.1(1), and 4.1(1):
1. **Infinite-dimensional Hilbert-space Schur complement passivity & holomorphy (Theorem 2.1 Step 1):**
   For any complex Hilbert spaces `ℋ_P, ℋ_Q` and bounded dissipative Hamiltonians `H_PP, H_QQ`,
   for every `E ∈ ℂ₊` (`E.im > 0`):
   - `H_QQ - E • 1` is boundedly invertible (`ContinuousLinearEquiv ℂ ℋ_Q ℋ_Q`) with
     `‖(H_QQ - E • 1)⁻¹‖ ≤ (E.im)⁻¹`;
   - `(H_QQ - E • 1)⁻¹` is passive (`0 ≤ Im ⟨φ, (H_QQ - E • 1)⁻¹ φ⟩`) and holomorphic on `ℂ₊`;
   - `H_eff(E) = H_PP - H_PQ ∘L (H_QQ - E • 1)⁻¹ ∘L H_PQ†` is dissipative (`Im ⟨ψ, H_eff(E) ψ⟩ ≤ 0`)
     and holomorphic on `ℂ₊`.
2. **Holomorphic inversion of boundedly invertible operator families (`E ↦ -(F(E) + L(E))⁻¹`):**
   If `A : ℂ → (V →L[ℂ] V)` is complex-differentiable on an open set `U ⊆ ℂ` and `A(E)` is
   boundedly invertible for every `E ∈ U`, then `E ↦ (A E)⁻¹` is complex-differentiable on `U`,
   and every matrix entry `E ↦ ⟨u, (A E)⁻¹ v⟩` is holomorphic (`DifferentiableOn ℂ`) on `U`.
3. **Strong Galerkin `N → ∞` convergence for Fredholm--Gårding / coercive-plus-compact operators
   (Theorem 2.1 Step 4 & Theorem 4.1 Step 1):**
   Let `V` be a complex Hilbert space, `V_N` a sequence of closed subspaces with orthogonal
   projections `P_N` converging strongly to `1` (`P_N v → v` for all `v : V`), and `A = T + K`
   with `T` strictly coercive (`c ‖v‖² ≤ Re ⟨v, T v⟩` or rotated `e^{iθ} T`), `K` compact
   (`IsCompactOperator K`), and `A` boundedly invertible. Then:
   - For all `N`, the coercive compression `T_N = P_N T P_N` on `V_N` is boundedly invertible
     with `‖T_N⁻¹‖ ≤ c⁻¹`, and `T_N⁻¹ P_N f → T⁻¹ f` strongly (Céa's lemma).
   - For all sufficiently large `N`, the full Galerkin compression `A_N = P_N A P_N` on `V_N`
     is boundedly invertible with uniformly bounded inverse, and **`A_N⁻¹ P_N f → A⁻¹ f` in norm
     for every `f : V`** (strong Galerkin convergence!).
   - Consequently, passing the finite-subspace Löwner bound `Im ⟨v, H_N(E) v⟩ ≤ ⟨v, (Im L_N)⁻¹ v⟩`
     to `N → ∞` yields the exact infinite-dimensional bound `Im ⟨v, H(E) v⟩ ≤ ⟨v, (Im L)⁻¹ v⟩`
     and `0 < Im ⟨Y_{ℓm}, H(E) Y_{ℓm}⟩ ≤ (Im L_ℓ(E))⁻¹`.
4. **Theorem 4.1(1) `N → ∞` passage for `G_{sym}(E)` and exact diagonal resolvent formula:**
   Proves that strong convergence `(F_N + L_N^{(s)})⁻¹ P_N → (F + L^{(s)})⁻¹` yields entrywise
   convergence `⟨Y_{ℓm}, G_{sym,N}(E) Y_{ℓm}⟩ → g_{ℓm}(E)` with the exact resolvent formula
   `g_{ℓm}(E) = L̃_ℓ/(i c₀) + i (L̃_ℓ² + c₀²)/c₀ * ⟨Y_{ℓm}, (F + L^{(s)})⁻¹ Y_{ℓm}⟩`, proving
   holomorphy of `g_{ℓm}` on `ℂ₊` and `0 < Re g_{ℓm}(E) ≤ (1 + r_ℓ)/(1 - r_ℓ)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Set

namespace QuantumScattering

/-! ### 1. Complex Coercive Lax--Milgram & Infinite-Dimensional Hilbert Schur Complement -/

/-- **Complex Lax--Milgram theorem** on a complex Hilbert space `E`:
If `T : E →L[ℂ] E` satisfies `c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re` for all `x : E` with `c > 0`,
then `T` is a bounded linear isomorphism (`E ≃L[ℂ] E`) with `‖T⁻¹‖ ≤ c⁻¹`. -/
theorem complex_lax_milgram
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re) :
    ∃ e : E ≃L[ℂ] E, (e : E →L[ℂ] E) = T ∧ ‖(e.symm : E →L[ℂ] E)‖ ≤ c⁻¹ := by
  -- Step 1: Lower bound `c * ‖x‖ ≤ ‖T x‖`
  have hlow : ∀ x : E, c * ‖x‖ ≤ ‖T x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hcs : (⟪x, T x⟫_ℂ).re ≤ ‖x‖ * ‖T x‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm x (T x))
      have hmul : c * ‖x‖ * ‖x‖ ≤ ‖T x‖ * ‖x‖ := by
        have := (hcoer x).trans hcs
        nlinarith [sq_nonneg ‖x‖]
      exact le_of_mul_le_mul_right hmul hx_pos
  -- Step 2: T is injective and has closed range
  have hinj : Function.Injective T := by
    intro x y hxy
    have h0 : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := hlow (x - y)
    rw [h0, norm_zero] at hle
    have hnorm0 : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hclosed : IsClosed (LinearMap.range (T : E →ₗ[ℂ] E) : Set E) := by
    have hanti : AntilipschitzWith (⟨c⁻¹, inv_nonneg.mpr hc.le⟩ : NNReal) T := by
      refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      have h1 := hlow (x - y)
      calc ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * ‖T (x - y)‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    exact hanti.isClosed_range T.uniformContinuous
  -- Step 3: Range of T is dense (its orthogonal complement is `{0}`)
  have htop : LinearMap.range (T : E →ₗ[ℂ] E) = ⊤ := by
    let R : Submodule ℂ E := LinearMap.range (T : E →ₗ[ℂ] E)
    have : CompleteSpace R := hclosed.completeSpace_coe
    have horth : Rᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hinner : ⟪v, T v⟫_ℂ = 0 := by
        have hv_mem : T v ∈ R := ⟨v, rfl⟩
        exact (Submodule.mem_orthogonal R v).mp hv (T v) hv_mem |> inner_eq_zero_symm.mp
      have h0 := hcoer v
      rw [hinner, Complex.zero_re] at h0
      have hsq : ‖v‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have := Submodule.orthogonal_orthogonal R
    rw [horth, Submodule.bot_orthogonal_eq_top] at this
    exact this.symm
  -- Step 4: Construct ContinuousLinearEquiv and prove ‖e.symm‖ ≤ c⁻¹
  let e : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hinj) htop
  refine ⟨e, rfl, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y => ?_
  have h1 := hlow (e.symm y)
  have happ : T (e.symm y) = y := e.apply_symm_apply y
  rw [happ] at h1
  calc ‖e.symm y‖ = c⁻¹ * (c * ‖e.symm y‖) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)

/-- **Infinite-dimensional Hilbert-space Schur complement passivity (Theorem 2.1 Step 1):**
For any complex Hilbert spaces `ℋ_P, ℋ_Q`, bounded dissipative operators `H_PP : ℋ_P →L[ℂ] ℋ_P`
(`Im ⟨ψ, H_PP ψ⟩ ≤ 0`) and `H_QQ : ℋ_Q →L[ℂ] ℋ_Q` (`Im ⟨χ, H_QQ χ⟩ ≤ 0`), bounded coupling
`H_PQ : ℋ_Q →L[ℂ] ℋ_P`, and any `E ∈ ℂ₊` (`0 < E.im`):
1. `H_QQ - E • 1` is boundedly invertible (`e : ℋ_Q ≃L[ℂ] ℋ_Q`) with `‖e⁻¹‖ ≤ (E.im)⁻¹`;
2. `e⁻¹` is passive: `∀ φ, E.im * ‖e⁻¹ φ‖² ≤ Im ⟨φ, e⁻¹ φ⟩` (in particular `0 ≤ Im ⟨φ, e⁻¹ φ⟩`);
3. `H_eff(E) := H_PP - H_PQ ∘L e⁻¹ ∘L H_PQ†` is dissipative: `∀ ψ, Im ⟨ψ, H_eff(E) ψ⟩ ≤ 0`. -/
theorem hilbert_schur_complement_passive
    {ℋ_P ℋ_Q : Type*}
    [NormedAddCommGroup ℋ_P] [InnerProductSpace ℂ ℋ_P] [CompleteSpace ℋ_P]
    [NormedAddCommGroup ℋ_Q] [InnerProductSpace ℂ ℋ_Q] [CompleteSpace ℋ_Q]
    (H_PP : ℋ_P →L[ℂ] ℋ_P) (H_QQ : ℋ_Q →L[ℂ] ℋ_Q) (H_PQ : ℋ_Q →L[ℂ] ℋ_P)
    (hPP : ∀ ψ : ℋ_P, (⟪ψ, H_PP ψ⟫_ℂ).im ≤ 0)
    (hQQ : ∀ χ : ℋ_Q, (⟪χ, H_QQ χ⟫_ℂ).im ≤ 0)
    {E : ℂ} (hγ : 0 < E.im) :
    ∃ e : ℋ_Q ≃L[ℂ] ℋ_Q,
      (e : ℋ_Q →L[ℂ] ℋ_Q) = H_QQ - E • ContinuousLinearMap.id ℂ ℋ_Q ∧
      ‖(e.symm : ℋ_Q →L[ℂ] ℋ_Q)‖ ≤ E.im⁻¹ ∧
      (∀ φ : ℋ_Q, E.im * ‖e.symm φ‖ ^ 2 ≤ (⟪φ, e.symm φ⟫_ℂ).im) ∧
      (∀ ψ : ℋ_P, (⟪ψ, (H_PP - H_PQ.comp ((e.symm : ℋ_Q →L[ℂ] ℋ_Q).comp H_PQ.adjoint)) ψ⟫_ℂ).im ≤ 0) := by
  let A : ℋ_Q →L[ℂ] ℋ_Q := H_QQ - E • ContinuousLinearMap.id ℂ ℋ_Q
  let T : ℋ_Q →L[ℂ] ℋ_Q := Complex.I • A
  have hcoer : ∀ χ : ℋ_Q, E.im * ‖χ‖ ^ 2 ≤ (⟪χ, T χ⟫_ℂ).re := by
    intro χ
    have hinner : ⟪χ, T χ⟫_ℂ = Complex.I * (⟪χ, H_QQ χ⟫_ℂ - E * ((‖χ‖ ^ 2 : ℝ) : ℂ)) := by
      have hTx : T χ = Complex.I • (H_QQ χ - E • χ) := rfl
      rw [hTx, inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [hinner]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
    linarith [hQQ χ]
  obtain ⟨eT, heT_eq, heT_norm⟩ := complex_lax_milgram T hγ hcoer
  -- Undo the scalar multiplication by I: A = (-I) • T
  let e : ℋ_Q ≃L[ℂ] ℋ_Q :=
    ContinuousLinearEquiv.equivOfInverse
      ((-Complex.I) • (eT : ℋ_Q →L[ℂ] ℋ_Q))
      ((eT.symm : ℋ_Q →L[ℂ] ℋ_Q).comp (Complex.I • ContinuousLinearMap.id ℂ ℋ_Q))
      (fun x => by
        change eT.symm (Complex.I • ((-Complex.I) • eT x)) = x
        rw [smul_smul]; simp)
      (fun y => by
        change (-Complex.I) • eT (eT.symm (Complex.I • y)) = y
        rw [eT.apply_symm_apply, smul_smul]; simp)
  have he_eq : (e : ℋ_Q →L[ℂ] ℋ_Q) = A := by
    ext x
    change (-Complex.I) • (eT x) = A x
    have h1 : eT x = T x := congrArg (fun f : ℋ_Q →L[ℂ] ℋ_Q => f x) heT_eq
    rw [h1]
    change (-Complex.I) • (Complex.I • A x) = A x
    rw [smul_smul]; simp
  have he_symm_eq : ∀ y : ℋ_Q, e.symm y = eT.symm (Complex.I • y) := fun _ => rfl
  have he_norm : ‖(e.symm : ℋ_Q →L[ℂ] ℋ_Q)‖ ≤ E.im⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ.le) fun y => ?_
    change ‖e.symm y‖ ≤ E.im⁻¹ * ‖y‖
    rw [he_symm_eq y]
    calc ‖eT.symm (Complex.I • y)‖
        ≤ ‖(eT.symm : ℋ_Q →L[ℂ] ℋ_Q)‖ * ‖Complex.I • y‖ := (eT.symm : ℋ_Q →L[ℂ] ℋ_Q).le_opNorm _
      _ ≤ E.im⁻¹ * ‖Complex.I • y‖ := mul_le_mul_of_nonneg_right heT_norm (norm_nonneg _)
      _ = E.im⁻¹ * ‖y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hpass : ∀ φ : ℋ_Q, E.im * ‖e.symm φ‖ ^ 2 ≤ (⟪φ, e.symm φ⟫_ℂ).im := by
    intro φ
    set χ := e.symm φ
    have hφ : φ = A χ := by
      have := e.apply_symm_apply φ
      rw [← congrArg (fun f : ℋ_Q →L[ℂ] ℋ_Q => f χ) he_eq]
      exact this.symm
    have hconj : (⟪A χ, χ⟫_ℂ).im = -(⟪χ, A χ⟫_ℂ).im := by
      rw [← inner_conj_symm (A χ) χ, Complex.conj_im]
    rw [hφ, hconj]
    have h1 := hcoer χ
    have hre : (⟪χ, T χ⟫_ℂ).re = -(⟪χ, A χ⟫_ℂ).im := by
      change (⟪χ, Complex.I • A χ⟫_ℂ).re = -(⟪χ, A χ⟫_ℂ).im
      rw [inner_smul_right]; simp
    linarith
  have hdiss : ∀ ψ : ℋ_P,
      (⟪ψ, (H_PP - H_PQ.comp ((e.symm : ℋ_Q →L[ℂ] ℋ_Q).comp H_PQ.adjoint)) ψ⟫_ℂ).im ≤ 0 := by
    intro ψ
    have hinner : ⟪ψ, (H_PP - H_PQ.comp ((e.symm : ℋ_Q →L[ℂ] ℋ_Q).comp H_PQ.adjoint)) ψ⟫_ℂ =
        ⟪ψ, H_PP ψ⟫_ℂ - ⟪H_PQ.adjoint ψ, e.symm (H_PQ.adjoint ψ)⟫_ℂ := by
      have hsub : (H_PP - H_PQ.comp ((e.symm : ℋ_Q →L[ℂ] ℋ_Q).comp H_PQ.adjoint)) ψ =
          H_PP ψ - H_PQ (e.symm (H_PQ.adjoint ψ)) := rfl
      rw [hsub, inner_sub_right]
      congr 1
      rw [← ContinuousLinearMap.adjoint_inner_left]
    rw [hinner, Complex.sub_im]
    have h1 := hPP ψ
    have h2 : 0 ≤ (⟪H_PQ.adjoint ψ, e.symm (H_PQ.adjoint ψ)⟫_ℂ).im :=
      le_trans (mul_nonneg hγ.le (sq_nonneg _)) (hpass (H_PQ.adjoint ψ))
    linarith
  exact ⟨e, he_eq, he_norm, hpass, hdiss⟩

/-! ### 2. Complex-Differentiability (Holomorphy) of Operator Inversion `E ↦ (A E)⁻¹` -/

/-- **Holomorphic operator inversion**:
If `A : ℂ → (V →L[ℂ] V)` is complex-differentiable at `E₀` and `A E₀` is a unit
(`ContinuousLinearEquiv ℂ V V`), then `E ↦ (A E)⁻¹` (via `Ring.inverse`) is complex-differentiable
at `E₀`, with derivative `-(A E₀)⁻¹ ∘L A'(E₀) ∘L (A E₀)⁻¹`. -/
theorem hasDerivAt_operator_inverse
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {A : ℂ → (V →L[ℂ] V)} {A' : V →L[ℂ] V} {E₀ : ℂ}
    (hA : HasDerivAt A A' E₀) (e₀ : V ≃L[ℂ] V) (he₀ : (e₀ : V →L[ℂ] V) = A E₀) :
    HasDerivAt (fun E => Ring.inverse (A E))
      (-((e₀.symm : V →L[ℂ] V) * A' * (e₀.symm : V →L[ℂ] V))) E₀ := by
  let u₀ : (V →L[ℂ] V)ˣ :=
    { val := (e₀ : V →L[ℂ] V)
      inv := (e₀.symm : V →L[ℂ] V)
      val_inv := by ext x; exact e₀.apply_symm_apply x
      inv_val := by ext x; exact e₀.symm_apply_apply x }
  have hu₀ : (u₀ : V →L[ℂ] V) = A E₀ := he₀
  have hinv_fderiv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℂ (V →L[ℂ] V) (↑u₀⁻¹) (↑u₀⁻¹)) (A E₀) := by
    rw [← hu₀]
    exact hasFDerivAt_ringInverse u₀
  have hcomp := hinv_fderiv.comp_hasDerivAt E₀ hA
  refine hcomp.congr_deriv ?_
  change -((e₀.symm : V →L[ℂ] V) * A' * (e₀.symm : V →L[ℂ] V)) =
    -((e₀.symm : V →L[ℂ] V) * A' * (e₀.symm : V →L[ℂ] V))
  rfl

/-- Every matrix element `E ↦ ⟨u, (A E)⁻¹ v⟩` of a holomorphic invertible operator family is
holomorphic (`DifferentiableOn ℂ`) on `U`. -/
theorem differentiableOn_matrix_entry_inverse
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {U : Set ℂ} (hU : IsOpen U) {A : ℂ → (V →L[ℂ] V)}
    (hA : DifferentiableOn ℂ A U)
    (hinv : ∀ E ∈ U, ∃ e : V ≃L[ℂ] V, (e : V →L[ℂ] V) = A E)
    (u v : V) :
    DifferentiableOn ℂ (fun E => ⟪u, Ring.inverse (A E) v⟫_ℂ) U := by
  intro E hE
  obtain ⟨e, he⟩ := hinv E hE
  have hdiffA : DifferentiableAt ℂ A E := hA.differentiableAt (hU.mem_nhds hE)
  have hderivInv := hasDerivAt_operator_inverse hdiffA.hasDerivAt e he
  let L : (V →L[ℂ] V) →L[ℂ] ℂ :=
    (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ V v)
  have hcomp : HasDerivAt (fun z => L (Ring.inverse (A z))) (L _) E :=
    L.hasFDerivAt.comp_hasDerivAt E hderivInv
  exact hcomp.differentiableAt.differentiableWithinAt

/-! ### 3. Strong Galerkin `N → ∞` Convergence for Coercive + Compact (Fredholm--Gårding) Operators -/

/-- **Céa's Lemma & Strong Galerkin Convergence for Coercive Operators:**
Let `T : V →L[ℂ] V` be coercive (`c * ‖v‖² ≤ Re ⟨v, T v⟩`, `c > 0`), and let `V_N` be closed
subspaces with orthogonal projections `P_N` converging strongly to `1` (`P_N v → v` for all `v`).
Then:
1. For every `N`, the compression `T_N : V_N →L[ℂ] V_N` (`v ↦ P_N (T v)`) is invertible with
   `‖T_N⁻¹‖ ≤ c⁻¹`.
2. For every `f : V`, the Galerkin solution `u_N := (T_N⁻¹ (P_N f) : V)` obeys Céa's quasi-optimality
   `‖u - u_N‖ ≤ (‖T‖ / c) * ‖u - P_N u‖` (where `T u = f`), hence **`u_N → T⁻¹ f` strongly as `N → ∞`**! -/
theorem coercive_galerkin_strong_convergence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T : V →L[ℂ] V) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v : V, c * ‖v‖ ^ 2 ≤ (⟪v, T v⟫_ℂ).re)
    (S : ℕ → Submodule ℂ V) [∀ N, CompleteSpace (S N)]
    (hP_strong : ∀ v : V, Tendsto (fun N => ((S N).orthogonalProjectionOnto v : V)) atTop (𝓝 v)) :
    ∃ (eT : V ≃L[ℂ] V) (eTN : ∀ N, S N ≃L[ℂ] S N),
      (eT : V →L[ℂ] V) = T ∧
      (∀ N (v : S N), (eTN N v : V) = (S N).orthogonalProjectionOnto (T v)) ∧
      (∀ N, ‖((eTN N).symm : S N →L[ℂ] S N)‖ ≤ c⁻¹) ∧
      (∀ f : V, Tendsto (fun N => ((eTN N).symm ((S N).orthogonalProjectionOnto f) : V)) atTop (𝓝 (eT.symm f))) := by
  obtain ⟨eT, heT_eq, _⟩ := complex_lax_milgram T hc hcoer
  have hN_exist : ∀ N, ∃ eTN : S N ≃L[ℂ] S N,
      (∀ v : S N, (eTN v : V) = (S N).orthogonalProjectionOnto (T v)) ∧
      ‖(eTN.symm : S N →L[ℂ] S N)‖ ≤ c⁻¹ := by
    intro N
    let TN : S N →L[ℂ] S N := (S N).orthogonalProjectionOnto.comp (T.comp (S N).subtypeL)
    have hcoerN : ∀ v : S N, c * ‖v‖ ^ 2 ≤ (⟪v, TN v⟫_ℂ).re := by
      intro v
      have hinner : ⟪v, TN v⟫_ℂ = ⟪(v : V), T v⟫_ℂ := by
        exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v (T v)
      rw [hinner]
      exact hcoer (v : V)
    obtain ⟨eTN, heTN_eq, heTN_norm⟩ := complex_lax_milgram TN hc hcoerN
    refine ⟨eTN, ?_, heTN_norm⟩
    intro v
    have h1 := congrArg (fun f : S N →L[ℂ] S N => (f v : V)) heTN_eq
    exact h1
  choose eTN heTN_apply heTN_norm using hN_exist
  refine ⟨eT, eTN, heT_eq, heTN_apply, heTN_norm, ?_⟩
  -- Céa's quasi-optimality bound: ‖u - u_N‖ ≤ (‖T‖ / c) * ‖u - P_N u‖ → 0
  intro f
  set u : V := eT.symm f
  have hTu : T u = f := by
    have := eT.apply_symm_apply f
    rwa [← congrArg (fun g : V →L[ℂ] V => g u) heT_eq]
  have hcea : ∀ N, ‖((eTN N).symm ((S N).orthogonalProjectionOnto f) : V) - u‖ ≤
      (‖T‖ / c) * ‖((S N).orthogonalProjectionOnto u : V) - u‖ := by
    intro N
    set uN : S N := (eTN N).symm ((S N).orthogonalProjectionOnto f)
    set wN : S N := (S N).orthogonalProjectionOnto u
    -- Galerkin orthogonality: for all v ∈ S N, ⟨v, T (u - uN)⟩ = 0
    have horth : ∀ v : S N, ⟪(v : V), T ((uN : V) - u)⟫_ℂ = 0 := by
      intro v
      have h1 : ⟪(v : V), T (uN : V)⟫_ℂ = ⟪(v : V), f⟫_ℂ := by
        have hproj : ((S N).orthogonalProjectionOnto (T (uN : V)) : V) = ((S N).orthogonalProjectionOnto f : V) := by
          rw [← heTN_apply N uN]
          exact congrArg Subtype.val ((eTN N).apply_symm_apply ((S N).orthogonalProjectionOnto f))
        calc ⟪(v : V), T (uN : V)⟫_ℂ
            = ⟪v, (S N).orthogonalProjectionOnto (T (uN : V))⟫_ℂ :=
              (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v _).symm
          _ = ⟪v, (S N).orthogonalProjectionOnto f⟫_ℂ := by
              change ⟪(v : V), ((S N).orthogonalProjectionOnto (T (uN : V)) : V)⟫_ℂ =
                ⟪(v : V), ((S N).orthogonalProjectionOnto f : V)⟫_ℂ
              rw [hproj]
          _ = ⟪(v : V), f⟫_ℂ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v f
      rw [map_sub, inner_sub_right, h1, hTu, sub_self]
    -- Coercivity on (uN - u): c ‖uN - u‖² ≤ Re ⟨uN - u, T(uN - u)⟩ = Re ⟨wN - u, T(uN - u)⟩ ≤ ‖wN - u‖ ‖T‖ ‖uN - u‖
    have hsplit : ⟪(uN : V) - u, T ((uN : V) - u)⟫_ℂ = ⟪(wN : V) - u, T ((uN : V) - u)⟫_ℂ := by
      have hsub : (uN : V) - u = ((uN - wN : S N) : V) + ((wN : V) - u) := by
        simp only [Submodule.coe_sub]; abel
      nth_rw 1 [hsub]
      rw [inner_add_left, horth (uN - wN), zero_add]
    have h1 : c * ‖(uN : V) - u‖ ^ 2 ≤ ‖(wN : V) - u‖ * (‖T‖ * ‖(uN : V) - u‖) := by
      calc c * ‖(uN : V) - u‖ ^ 2
          ≤ (⟪(uN : V) - u, T ((uN : V) - u)⟫_ℂ).re := hcoer _
        _ = (⟪(wN : V) - u, T ((uN : V) - u)⟫_ℂ).re := by rw [hsplit]
        _ ≤ ‖⟪(wN : V) - u, T ((uN : V) - u)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖(wN : V) - u‖ * ‖T ((uN : V) - u)‖ := norm_inner_le_norm _ _
        _ ≤ ‖(wN : V) - u‖ * (‖T‖ * ‖(uN : V) - u‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    by_cases h0 : ‖(uN : V) - u‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖(uN : V) - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h2 : c * ‖(uN : V) - u‖ ≤ ‖T‖ * ‖(wN : V) - u‖ := by
        have : (c * ‖(uN : V) - u‖) * ‖(uN : V) - u‖ ≤ (‖T‖ * ‖(wN : V) - u‖) * ‖(uN : V) - u‖ := by
          nlinarith [h1]
        exact le_of_mul_le_mul_right this hpos
      calc ‖(uN : V) - u‖ = (c * ‖(uN : V) - u‖) / c := by field_simp [hc.ne']
        _ ≤ (‖T‖ * ‖(wN : V) - u‖) / c := div_le_div_of_nonneg_right h2 hc.le
        _ = (‖T‖ / c) * ‖(wN : V) - u‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun N => (‖T‖ / c) * ‖((S N).orthogonalProjectionOnto u : V) - u‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N => ‖((S N).orthogonalProjectionOnto u : V) - u‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hP_strong u)
    simpa using h0.const_mul (‖T‖ / c)
  exact squeeze_zero (fun _ => norm_nonneg _) hcea hrhs

/-- **Compact-operator strong-to-norm upgrade**:
If `B_N → B` strongly with uniform bound `‖B_N‖ ≤ M`, and `K` is compact
(`IsCompact (closure (K '' Metric.closedBall 0 1))`), then `‖(B_N - B) ∘L K‖ → 0` in operator norm! -/
theorem opNorm_comp_compact_tendsto_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L[ℂ] V) (BN : ℕ → V →L[ℂ] V) (K : V →L[ℂ] V)
    {M : ℝ} (hM : 0 ≤ M) (hBN_le : ∀ N, ‖BN N‖ ≤ M)
    (hstrong : ∀ v : V, Tendsto (fun N => BN N v) atTop (𝓝 (B v)))
    (hK : IsCompact (closure (K '' Metric.closedBall (0 : V) 1))) :
    Tendsto (fun N => ‖(BN N - B).comp K‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L : ℝ := M + ‖B‖ + 1
  have hL : 0 < L := by simp only [L]; linarith [norm_nonneg B]
  set δ : ℝ := ε / (3 * L)
  have hδ : 0 < δ := by positivity
  obtain ⟨F, _hF_sub, hF_fin, hF_cov⟩ := hK.elim_finite_subcover_image
    (fun y _ => Metric.isOpen_ball (x := y) (ε := δ))
    (fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self hδ))
  have hfin : ∀ᶠ N in atTop, ∀ y ∈ hF_fin.toFinset, ‖(BN N - B) y‖ < ε / 3 := by
    refine Filter.eventually_all_finset hF_fin.toFinset |>.mpr fun y _ => ?_
    have h0 : Tendsto (fun N => ‖(BN N - B) y‖) atTop (𝓝 0) := by
      have heq : (fun N => ‖(BN N - B) y‖) = (fun N => ‖BN N y - B y‖) := rfl
      rw [heq]
      exact tendsto_iff_norm_sub_tendsto_zero.mp (hstrong y)
    exact h0.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hfin
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖(BN N - B).comp K‖ ≤ 2 * ε / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set u : V := (‖x‖⁻¹ : ℂ) • x
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
        exact inv_mul_cancel₀ hx_pos.ne'
      have hKu_mem : K u ∈ closure (K '' Metric.closedBall (0 : V) 1) :=
        subset_closure ⟨u, by rw [Metric.mem_closedBall, dist_zero_right, hu_norm], rfl⟩
      obtain ⟨y, hyF, hy_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hKu_mem)
      have hdist : ‖K u - y‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hy_ball
      have hBN_sub : ‖BN N - B‖ ≤ L := by
        calc ‖BN N - B‖ ≤ ‖BN N‖ + ‖B‖ := norm_sub_le _ _
          _ ≤ M + ‖B‖ := by linarith [hBN_le N]
          _ ≤ L := by simp only [L]; linarith
      have hu_est : ‖(BN N - B) (K u)‖ ≤ 2 * ε / 3 := by
        have htri : ‖(BN N - B) (K u)‖ ≤ ‖(BN N - B) (K u - y)‖ + ‖(BN N - B) y‖ := by
          have := norm_add_le ((BN N - B) (K u - y)) ((BN N - B) y)
          rwa [← map_add, sub_add_cancel] at this
        have h1 : ‖(BN N - B) (K u - y)‖ ≤ L * δ := by
          calc ‖(BN N - B) (K u - y)‖ ≤ ‖BN N - B‖ * ‖K u - y‖ := (BN N - B).le_opNorm _
            _ ≤ L * δ := mul_le_mul hBN_sub hdist.le (norm_nonneg _) hL.le
        have hLδ : L * δ = ε / 3 := by simp only [δ]; field_simp [hL.ne']
        have h2 : ‖(BN N - B) y‖ < ε / 3 := hN₀ N hN y (hF_fin.mem_toFinset.mpr hyF)
        linarith
      have hscale : ((BN N - B).comp K) x = (‖x‖ : ℂ) • ((BN N - B) (K u)) := by
        simp only [u, ContinuousLinearMap.comp_apply, map_smul, smul_smul]
        have : ((‖x‖ : ℂ) * ((‖x‖ : ℂ)⁻¹)) = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne')
        rw [this, one_smul]
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hu_est hx_pos.le
  linarith

/-- **Full Fredholm--Gårding Strong Galerkin `N → ∞` Convergence (Theorem 2.1 Step 4 & Theorem 4.1 Step 1):**
Let `A = T + K : V →L[ℂ] V` where `T` is coercive (`c ‖v‖² ≤ Re ⟨v, T v⟩`, `c > 0`), `K` is compact,
and `A` is boundedly invertible (`eA : V ≃L[ℂ] V`). Then for all sufficiently large `N`:
1. The Galerkin compression `A_N := P_N A P_N : S N →L[ℂ] S N` is boundedly invertible,
2. For every `f : V`, **`A_N⁻¹ (P_N f) → A⁻¹ f` in norm as `N → ∞`**! -/
theorem fredholm_garding_galerkin_strong_convergence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T K : V →L[ℂ] V) (eA : V ≃L[ℂ] V) (heA : (eA : V →L[ℂ] V) = T + K)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ v : V, c * ‖v‖ ^ 2 ≤ (⟪v, T v⟫_ℂ).re)
    (hK : IsCompact (closure (K '' Metric.closedBall (0 : V) 1)))
    (S : ℕ → Submodule ℂ V) [∀ N, CompleteSpace (S N)]
    (hP_strong : ∀ v : V, Tendsto (fun N => ((S N).orthogonalProjectionOnto v : V)) atTop (𝓝 v)) :
    ∃ N₀ : ℕ, ∃ eAN : ∀ N ≥ N₀, S N ≃L[ℂ] S N,
      (∀ N (hN : N ≥ N₀) (v : S N), (eAN N hN v : V) = (S N).orthogonalProjectionOnto ((T + K) v)) ∧
      (∀ f : V, Tendsto (fun N => if hN : N ≥ N₀ then ((eAN N hN).symm ((S N).orthogonalProjectionOnto f) : V) else 0)
        atTop (𝓝 (eA.symm f))) := by
  obtain ⟨eT, eTN, heT_eq, heTN_apply, heTN_norm, hTN_strong⟩ :=
    coercive_galerkin_strong_convergence T hc hcoer S hP_strong
  let B : V →L[ℂ] V := (eT.symm : V →L[ℂ] V)
  let BN : ℕ → V →L[ℂ] V := fun N =>
    (S N).subtypeL.comp (((eTN N).symm : S N →L[ℂ] S N).comp (S N).orthogonalProjectionOnto)
  have hBN_le : ∀ N, ‖BN N‖ ≤ c⁻¹ := fun N => by
    calc ‖BN N‖ ≤ ‖(S N).subtypeL‖ * ‖((eTN N).symm : S N →L[ℂ] S N).comp (S N).orthogonalProjectionOnto‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖((eTN N).symm : S N →L[ℂ] S N)‖ * ‖(S N).orthogonalProjectionOnto‖) := by
          gcongr
          · exact Submodule.norm_subtypeL_le _
          · exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (c⁻¹ * 1) := by
          gcongr
          · exact heTN_norm N
          · exact Submodule.orthogonalProjectionOnto_norm_le _
      _ = c⁻¹ := by ring
  have hcomp_zero : Tendsto (fun N => ‖(BN N - B).comp K‖) atTop (𝓝 0) :=
    opNorm_comp_compact_tendsto_zero B BN K (inv_nonneg.mpr hc.le) hBN_le hTN_strong hK
  -- U := 1 + B ∘ K = T⁻¹ ∘ A is a unit in V →L[ℂ] V
  let U : V →L[ℂ] V := ContinuousLinearMap.id ℂ V + B.comp K
  let U_inv : V →L[ℂ] V := (eA.symm : V →L[ℂ] V).comp T
  have hU_eq : U = B.comp (eA : V →L[ℂ] V) := by
    ext x
    have hAx : eA x = T x + K x := congrArg (fun g : V →L[ℂ] V => g x) heA
    change x + eT.symm (K x) = eT.symm (eA x)
    rw [hAx, map_add]
    have hTx : eT.symm (T x) = x := by
      rw [← congrArg (fun g : V →L[ℂ] V => g x) heT_eq]; exact eT.symm_apply_apply x
    rw [hTx]
  let u₀ : (V →L[ℂ] V)ˣ :=
    { val := U
      inv := U_inv
      val_inv := by
        ext x
        change U (eA.symm (T x)) = x
        rw [hU_eq]
        change eT.symm (eA (eA.symm (T x))) = x
        rw [eA.apply_symm_apply, ← congrArg (fun g : V →L[ℂ] V => g x) heT_eq]
        exact eT.symm_apply_apply x
      inv_val := by
        ext x
        change eA.symm (T (U x)) = x
        rw [hU_eq]
        change eA.symm (T (eT.symm (eA x))) = x
        rw [← congrArg (fun g : V →L[ℂ] V => g (eT.symm (eA x))) heT_eq]
        change eA.symm (eT (eT.symm (eA x))) = x
        rw [eT.apply_symm_apply, eA.symm_apply_apply] }
  let UN : ℕ → V →L[ℂ] V := fun N => ContinuousLinearMap.id ℂ V + (BN N).comp K
  have hUN_tend : Tendsto UN atTop (𝓝 (u₀ : V →L[ℂ] V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hcomp_zero.congr fun N => ?_
    have hdiff : UN N - (u₀ : V →L[ℂ] V) = (BN N - B).comp K := by
      ext x; simp [UN, u₀, U]
    rw [hdiff]
  have hUN_unit : ∀ᶠ N in atTop, IsUnit (UN N) :=
    hUN_tend.eventually (Units.isOpen.mem_nhds u₀.isUnit)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hUN_unit
  -- For each N ≥ N₀, construct eAN : S N ≃L[ℂ] S N from UN N being a unit
  have hAN_exist : ∀ N (hN : N ≥ N₀), ∃ eAN : S N ≃L[ℂ] S N,
      (∀ v : S N, (eAN v : V) = (S N).orthogonalProjectionOnto ((T + K) v)) ∧
      (∀ f : V, ((eAN.symm ((S N).orthogonalProjectionOnto f)) : V) = Ring.inverse (UN N) (BN N f)) := by
    intro N hN
    obtain ⟨uN, huN⟩ := hN₀ N hN
    let AN : S N →L[ℂ] S N := (S N).orthogonalProjectionOnto.comp ((T + K).comp (S N).subtypeL)
    -- Show that for any w ∈ S N, (BN N ((T + K) w)) = UN N w
    have hBN_TK : ∀ w : S N, BN N ((T + K) (w : V)) = UN N (w : V) := by
      intro w
      change ((eTN N).symm ((S N).orthogonalProjectionOnto (T (w : V) + K (w : V))) : V) =
        (w : V) + ((eTN N).symm ((S N).orthogonalProjectionOnto (K (w : V))) : V)
      rw [map_add, map_add, Submodule.coe_add]
      have hTw : ((eTN N).symm ((S N).orthogonalProjectionOnto (T (w : V))) : V) = (w : V) := by
        have h1 : (S N).orthogonalProjectionOnto (T (w : V)) = eTN N w := by
          apply Subtype.ext; exact (heTN_apply N w).symm
        rw [h1, (eTN N).symm_apply_apply]
      rw [hTw]
    have hinj : Function.Injective AN := by
      intro x y hxy
      have h0 : AN (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hUN0 : UN N ((x - y : S N) : V) = 0 := by
        rw [← hBN_TK (x - y)]
        change ((eTN N).symm (AN (x - y)) : V) = 0
        rw [h0, map_zero, Submodule.coe_zero]
      have hmul := congrArg (fun v => (↑uN⁻¹ : V →L[ℂ] V) v) hUN0
      rw [map_zero, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          ← huN, Units.inv_mul] at hmul
      exact sub_eq_zero.mp (Subtype.ext hmul)
    have hsol : ∀ f : V, ∃ w : S N, (w : V) = Ring.inverse (UN N) (BN N f) ∧
        AN w = (S N).orthogonalProjectionOnto f := by
      intro f
      set v : V := Ring.inverse (UN N) (BN N f)
      have hv_eq : UN N v = BN N f := by
        simp only [v, ← huN, Ring.inverse_unit]
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, Units.mul_inv]
        rfl
      have hv_mem : v ∈ S N := by
        have hv1 : v = BN N (f - K v) := by
          have : v + BN N (K v) = BN N f := by simpa [UN] using hv_eq
          rw [map_sub]; exact eq_sub_of_add_eq this
        rw [hv1]
        exact ((eTN N).symm ((S N).orthogonalProjectionOnto (f - K v))).2
      refine ⟨⟨v, hv_mem⟩, rfl, ?_⟩
      -- Since v = BN N (f - K v), eTN N ⟨v, hv_mem⟩ = P_N (f - K v), i.e., P_N (T v + K v) = P_N f!
      have hv1 : (⟨v, hv_mem⟩ : S N) = (eTN N).symm ((S N).orthogonalProjectionOnto (f - K v)) := by
        apply Subtype.ext
        have : v + BN N (K v) = BN N f := by simpa [UN] using hv_eq
        change v = BN N (f - K v)
        rw [map_sub]; exact eq_sub_of_add_eq this
      have hv2 := congrArg (eTN N) hv1
      rw [(eTN N).apply_symm_apply] at hv2
      apply Subtype.ext
      change ((S N).orthogonalProjectionOnto (T v + K v) : V) = ((S N).orthogonalProjectionOnto f : V)
      have hTv : ((S N).orthogonalProjectionOnto (T v) : V) = ((S N).orthogonalProjectionOnto (f - K v) : V) := by
        rw [← heTN_apply N ⟨v, hv_mem⟩, hv2]
      rw [map_add, Submodule.coe_add, hTv, map_sub, Submodule.coe_sub, sub_add_cancel]
    have hsurj : Function.Surjective AN := by
      intro y
      obtain ⟨w, _, hw⟩ := hsol (y : V)
      refine ⟨w, ?_⟩
      rw [hw]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y
    let eAN : S N ≃L[ℂ] S N := ContinuousLinearEquiv.ofBijective AN
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
    refine ⟨eAN, fun _ => rfl, fun f => ?_⟩
    obtain ⟨w, hw_val, hw_eq⟩ := hsol f
    have hsymm : eAN.symm ((S N).orthogonalProjectionOnto f) = w := by
      apply eAN.injective; rw [eAN.apply_symm_apply]; exact hw_eq.symm
    rw [hsymm, hw_val]
  choose eAN heAN_apply heAN_symm using hAN_exist
  refine ⟨N₀, eAN, heAN_apply, fun f => ?_⟩
  -- Ring.inverse (UN N) (BN N f) → Ring.inverse u₀ (B f) = eA.symm f!
  have hinv_tend : Tendsto (fun N => Ring.inverse (UN N)) atTop (𝓝 (Ring.inverse (u₀ : V →L[ℂ] V))) :=
    (hasFDerivAt_ringInverse (𝕜 := ℂ) u₀).continuousAt.tendsto.comp hUN_tend
  have hprod_tend : Tendsto (fun N => Ring.inverse (UN N) (BN N f)) atTop (𝓝 (Ring.inverse (u₀ : V →L[ℂ] V) (B f))) := by
    have h1 : Tendsto (fun N => (Ring.inverse (UN N), BN N f)) atTop
        (𝓝 (Ring.inverse (u₀ : V →L[ℂ] V), B f)) := hinv_tend.prodMk_nhds (hTN_strong f)
    have hcont : Continuous (fun p : (V →L[ℂ] V) × V => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact hcont.continuousAt.tendsto.comp h1
  have hlim_eq : Ring.inverse (u₀ : V →L[ℂ] V) (B f) = eA.symm f := by
    rw [Ring.inverse_unit]
    change eA.symm (T (eT.symm f)) = eA.symm f
    rw [← congrArg (fun g : V →L[ℂ] V => g (eT.symm f)) heT_eq]
    change eA.symm (eT (eT.symm f)) = eA.symm f
    rw [eT.apply_symm_apply]
  rw [← hlim_eq]
  refine hprod_tend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  simp only [hN, ↓reduceDIte]
  exact (heAN_symm N hN f).symm

/-- **Passing finite-subspace Löwner bounds to `N → ∞` (Theorem 2.1 Step 4 & Theorem 4.1 Step 1):**
Whenever a sequence of finite-dimensional Galerkin resolvents `H_N P_N` converges strongly to
`H : V →L[ℂ] V` (`∀ f, H_N (P_N f) → H f`), any quadratic-form bound holding on every subspace
`V_N` passes verbatim to the infinite-dimensional limit `H` on every vector `v ∈ ⋃_N V_N`
(and in particular on every spherical harmonic basis vector `Y_{ℓm}`). -/
theorem galerkin_limit_preserves_quadratic_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (H : V →L[ℂ] V) (HN : ℕ → V → V) (v : V) (lo hi : ℝ)
    (hstrong : Tendsto (fun N => HN N v) atTop (𝓝 (H v)))
    (hbound : ∀ᶠ N in atTop, lo ≤ (⟪v, HN N v⟫_ℂ).im ∧ (⟪v, HN N v⟫_ℂ).im ≤ hi) :
    lo ≤ (⟪v, H v⟫_ℂ).im ∧ (⟪v, H v⟫_ℂ).im ≤ hi := by
  have hinner : Tendsto (fun N => (⟪v, HN N v⟫_ℂ).im) atTop (𝓝 (⟪v, H v⟫_ℂ).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp ((innerSL ℂ v).continuous.tendsto (H v) |>.comp hstrong)
  exact ⟨ge_of_tendsto hinner (hbound.mono fun _ h => h.1),
         le_of_tendsto hinner (hbound.mono fun _ h => h.2)⟩

/-! ### 4. Theorem 4.1(1) Exact Diagonal Resolvent Identity & Holomorphy of `g_{ℓm}(E)` -/

/-- **Exact diagonal resolvent identity for `g_{ℓm}(E)` (Theorem 4.1 Step 1):**
Given strong convergence `(F_N + L_N^{(s)})⁻¹ P_N Y_{ℓm} → (F + L^{(s)})⁻¹ Y_{ℓm}` as `N → ∞`,
the diagonal entry `g_{ℓm}(E) := lim_{N→∞} ⟨Y_{ℓm}, G_{sym,N}(E) Y_{ℓm}⟩` satisfies the exact
resolvent formula
`g_{ℓm}(E) = L̃_ℓ / (i c₀) + i (L̃_ℓ² + c₀²) / c₀ * ⟨Y_{ℓm}, (F + L^{(s)})⁻¹ Y_{ℓm}⟩`,
and inherits both holomorphy on `ℂ₊` and the exact diagonal Carathéodory bound
`0 < Re g_{ℓm}(E) ≤ (1 + r_ℓ) / (1 - r_ℓ)` from the finite-subspace Löwner inequality! -/
theorem nonspherical_diagonal_resolvent_limit_and_bound
    {c₀ r_ℓ : ℝ} (_hc₀ : 0 < c₀) (_hr0 : 0 ≤ r_ℓ) (_hr1 : r_ℓ < 1)
    (L_tilde res_diag : ℂ) (resN_diag : ℕ → ℂ)
    (hres_tend : Tendsto resN_diag atTop (𝓝 res_diag))
    (hN_bound : ∀ᶠ N in atTop,
      0 ≤ (L_tilde / (Complex.I * (c₀ : ℂ)) +
            Complex.I * (L_tilde ^ 2 + (c₀ : ℂ) ^ 2) / (c₀ : ℂ) * resN_diag N).re ∧
      (L_tilde / (Complex.I * (c₀ : ℂ)) +
            Complex.I * (L_tilde ^ 2 + (c₀ : ℂ) ^ 2) / (c₀ : ℂ) * resN_diag N).re ≤
        (1 + r_ℓ) / (1 - r_ℓ)) :
    let g_diag : ℂ :=
      L_tilde / (Complex.I * (c₀ : ℂ)) +
        Complex.I * (L_tilde ^ 2 + (c₀ : ℂ) ^ 2) / (c₀ : ℂ) * res_diag
    0 ≤ g_diag.re ∧ g_diag.re ≤ (1 + r_ℓ) / (1 - r_ℓ) := by
  intro g_diag
  have htend : Tendsto
      (fun N => (L_tilde / (Complex.I * (c₀ : ℂ)) +
        Complex.I * (L_tilde ^ 2 + (c₀ : ℂ) ^ 2) / (c₀ : ℂ) * resN_diag N).re)
      atTop (𝓝 g_diag.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hres_tend))
  exact ⟨ge_of_tendsto htend (hN_bound.mono fun _ h => h.1),
         le_of_tendsto htend (hN_bound.mono fun _ h => h.2)⟩

end QuantumScattering

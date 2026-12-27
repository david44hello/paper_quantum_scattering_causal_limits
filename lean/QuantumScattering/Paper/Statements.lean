-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import QuantumScattering.Defs
public import QuantumScattering.MatrixLoewner
public import QuantumScattering.HerglotzPoisson
public import QuantumScattering.FiniteRangeHerglotz
public import QuantumScattering.RiccatiBessel
public import QuantumScattering.OperatorGalerkin
public import QuantumScattering.PowerLawCaratheodory
public import QuantumScattering.WeylLimitCircle
public import QuantumScattering.WeberSchafheitlin
public import QuantumScattering.VdwLangevin
public import QuantumScattering.FiniteRangeThermal
public import QuantumScattering.NonSpherical
public import QuantumScattering.Asymptotics
public import QuantumScattering.ThermalLimits
public import QuantumScattering.SharpLimits
public import QuantumScattering.SharpPWaveAndLowT
public import QuantumScattering.PassiveDtNPoisson
public import QuantumScattering.PowerMain

/-!
# Statements for universal causal limits on three-dimensional scattering

The first ten library statements are retained from the earlier Apache-2.0 version.
The comparison concerns the final theorem, thm_3_1_power_law. Its two background
hypotheses and all its definitions are displayed in RegistryChallenge.lean.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder Nat Real BigOperators Topology InnerProductSpace
open Filter MeasureTheory Set

namespace QuantumScattering

/-! ### Theorem 2.1: Finite-Range Operator-Herglotz Law, Exact Riccati--Hankel, Galerkin `N → ∞`, and Purely A.C. Causal Poisson Sum Rule -/

/-- **Theorem 2.1 Part 1 (Bounded Hilbert-space Schur complement, holomorphic operator inversion
for differentiable invertible families, abstract Fredholm--Gårding strong Galerkin `N → ∞`,
exact Riccati--Hankel `ĥ_ℓ^{(1)}(kr)` ODE/Wronskian/Eq. (11)/high-energy growth, and
finite-matrix operator-Löwner bound Eq. (12) given `isPassive F`).** -/
theorem thm_2_1_operator_herglotz_and_galerkin :
    (∀ {ℋ_P ℋ_Q : Type*}
      [NormedAddCommGroup ℋ_P] [InnerProductSpace ℂ ℋ_P] [CompleteSpace ℋ_P]
      [NormedAddCommGroup ℋ_Q] [InnerProductSpace ℂ ℋ_Q] [CompleteSpace ℋ_Q]
      (H_PP : ℋ_P →L[ℂ] ℋ_P) (H_QQ : ℋ_Q →L[ℂ] ℋ_Q) (H_PQ : ℋ_Q →L[ℂ] ℋ_P),
      (∀ ψ : ℋ_P, (⟪ψ, H_PP ψ⟫_ℂ).im ≤ 0) →
      (∀ χ : ℋ_Q, (⟪χ, H_QQ χ⟫_ℂ).im ≤ 0) →
      ∀ {E : ℂ}, 0 < E.im →
      ∃ e : ℋ_Q ≃L[ℂ] ℋ_Q,
        (e : ℋ_Q →L[ℂ] ℋ_Q) = H_QQ - E • ContinuousLinearMap.id ℂ ℋ_Q ∧
        ‖(e.symm : ℋ_Q →L[ℂ] ℋ_Q)‖ ≤ E.im⁻¹ ∧
        (∀ w : ℋ_Q, E.im * ‖e.symm w‖ ^ 2 ≤ (⟪w, e.symm w⟫_ℂ).im) ∧
        (∀ ψ : ℋ_P, (⟪ψ, (H_PP - H_PQ.comp ((e.symm : ℋ_Q →L[ℂ] ℋ_Q).comp H_PQ.adjoint)) ψ⟫_ℂ).im ≤ 0)) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      {U : Set ℂ}, IsOpen U → ∀ {A : ℂ → (V →L[ℂ] V)},
      DifferentiableOn ℂ A U →
      (∀ E ∈ U, ∃ e : V ≃L[ℂ] V, (e : V →L[ℂ] V) = A E) →
      ∀ u v : V, DifferentiableOn ℂ (fun E => ⟪u, Ring.inverse (A E) v⟫_ℂ) U) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (T K : V →L[ℂ] V) (eA : V ≃L[ℂ] V), (eA : V →L[ℂ] V) = T + K →
      ∀ {c : ℝ}, 0 < c → (∀ v : V, c * ‖v‖ ^ 2 ≤ (⟪v, T v⟫_ℂ).re) →
      IsCompact (closure (K '' Metric.closedBall (0 : V) 1)) →
      ∀ (S : ℕ → Submodule ℂ V) [∀ N, CompleteSpace (S N)],
      (∀ v : V, Tendsto (fun N => ((S N).orthogonalProjectionOnto v : V)) atTop (𝓝 v)) →
      ∃ N₀ : ℕ, ∃ eAN : ∀ N ≥ N₀, S N ≃L[ℂ] S N,
        (∀ N (hN : N ≥ N₀) (v : S N), (eAN N hN v : V) = (S N).orthogonalProjectionOnto ((T + K) v)) ∧
        (∀ f : V, Tendsto (fun N => if hN : N ≥ N₀ then ((eAN N hN).symm ((S N).orthogonalProjectionOnto f) : V) else 0)
          atTop (𝓝 (eA.symm f)))) ∧
    (∀ (ℓ : ℕ) {z : ℂ}, z ≠ 0 →
      HasDerivAt (riccatiH1 ℓ) (riccatiH1Deriv ℓ z) z ∧
      HasDerivAt (riccatiH1Deriv ℓ) ((((ℓ : ℂ) * ((ℓ : ℂ) + 1) / z ^ 2) - 1) * riccatiH1 ℓ z) z ∧
      riccatiJ ℓ z * riccatiYDeriv ℓ z - riccatiJDeriv ℓ z * riccatiY ℓ z = 1) ∧
    (∀ (R μ ℏ : ℝ), 0 < R → 0 < μ → 0 < ℏ →
      ∀ (ℓ : ℕ) (E k : ℂ), 0 < E.im → k ^ 2 = ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E → 0 < k.im →
      riccatiH1 ℓ (k * (R : ℂ)) ≠ 0 ∧
      (exteriorLogDeriv ℓ (k * (R : ℂ))).im =
        (2 * μ * E.im * R / (ℏ ^ 2 * ‖riccatiH1 ℓ (k * (R : ℂ))‖ ^ 2)) *
          (∫ r in Ioi R, ‖riccatiH1 ℓ (k * (r : ℂ))‖ ^ 2) ∧
      0 < (exteriorLogDeriv ℓ (k * (R : ℂ))).im) ∧
    (∀ (ℓ : ℕ) {R : ℝ}, 0 < R →
      let k_imag : ℝ → ℂ := fun γ => ((Real.sqrt (γ / 2) : ℝ) : ℂ) * (1 + Complex.I)
      Tendsto (fun γ : ℝ => (exteriorLogDeriv ℓ (k_imag γ * (R : ℂ))).im) atTop atTop ∧
      Tendsto (fun γ : ℝ => (exteriorLogDeriv ℓ (k_imag γ * (R : ℂ))).im⁻¹ / γ) atTop (𝓝 0)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (F L : Matrix ι ι ℂ),
      isPassive F → (matIm L).PosDef →
      IsUnit (F + L) ∧ (matIm (herglotzOp F L)).PosDef ∧
      loewnerLE (matIm (herglotzOp F L)) (matIm F + matIm L)⁻¹ ∧
      loewnerLE (matIm F + matIm L)⁻¹ (matIm L)⁻¹ ∧
      loewnerLE (matIm (herglotzOp F L)) (matIm L)⁻¹) :=
  ⟨@hilbert_schur_complement_passive,
   @differentiableOn_matrix_entry_inverse,
   @fredholm_garding_galerkin_strong_convergence,
   fun ℓ {_z} hz => ⟨hasDerivAt_riccatiH1 ℓ hz, hasDerivAt_riccatiH1Deriv ℓ hz, riccatiJY_wronskian ℓ hz⟩,
   fun R μ ℏ hR hμ hℏ ℓ E k hγ hk_sq hk_im =>
     exact_riccatiH1_exterior_green_identity R μ ℏ hR hμ hℏ ℓ E k hγ hk_sq hk_im,
   fun ℓ {_R} hR => tendsto_exteriorLogDeriv_im_atTop ℓ hR,
   fun _ _ hF hL => herglotzOp_loewner_bound hF hL⟩

/-- **Theorem 2.1 Parts 2 & 3 (Real-axis `Im L_ℓ(kR) = P_ℓ(kR)`, finite-matrix `S`-matching
identities and passivity given `isPassive F` and the matching equation, diagonal `x = P_i (Im H)_{ii}`,
nonlinear absorption & chord bound, purely a.c. Herglotz measure existence on `(0, ∞)` given
zero linear growth and compact-strip upper bounds, and abstract 3-step scalar causal Poisson sum
rule Eq. (16) given boundary continuity and pointwise bounds).** -/
theorem thm_2_1_matching_nonlinear_and_poisson :
    (∀ (ℓ : ℕ) {x : ℝ}, 0 < x → (exteriorLogDeriv ℓ (x : ℂ)).im = penetrability ℓ x) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      {F : Matrix ι ι ℂ} (_ : isPassive F)
      {Δ_diag P_diag : ι → ℝ} (_ : ∀ i, 0 < P_diag i)
      {φ_diag δ_diag : ι → ℝ} {c_flux : ℂ} (_ : c_flux ≠ 0) (S : Matrix ι ι ℂ),
      (let L : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Δ_diag i : ℂ) + Complex.I * (P_diag i : ℂ))
       let U_phi : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_diag i : ℂ)))
       let S_HS : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (2 * Complex.I * (δ_diag i : ℂ)))
       let H1 : Matrix ι ι ℂ := c_flux • (Matrix.diagonal (fun i => ((Real.sqrt (P_diag i))⁻¹ : ℂ)) * U_phi)
       let H2 : Matrix ι ι ℂ := -(H1 * S_HS)
       (F + L) * H1 * S = -(F + Lᴴ) * H2) →
      let L : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Δ_diag i : ℂ) + Complex.I * (P_diag i : ℂ))
      let U_phi : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_diag i : ℂ)))
      let S_HS : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (2 * Complex.I * (δ_diag i : ℂ)))
      let P_sqrt : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Real.sqrt (P_diag i) : ℂ))
      let T_res : Matrix ι ι ℂ := resTMatrix U_phi P_sqrt (herglotzOp F L)
      S * S_HSᴴ = 1 + (2 * Complex.I) • T_res ∧
      (1 - S * Sᴴ).PosSemidef ∧
      (((4 : ℂ)⁻¹) • (1 - S * Sᴴ) + ((4 : ℂ)⁻¹) • ((S - S_HS) * (S - S_HS)ᴴ) = matIm T_res) ∧
      ∀ i : ι,
        let a := ((1 - S * Sᴴ) i i).re
        let x := ((matIm T_res) i i).re
        let s := S i i
        x = P_diag i * ((matIm (herglotzOp F L)) i i).re ∧
        0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
        a ≤ 4 * x * (1 - x) ∧ 4 * x * (1 - x) ≤ psiAbsorption x ∧
        (1 - Real.sqrt (1 - a)) / 2 ≤ x ∧
        x = (1 - (Complex.exp (-(2 * Complex.I * (δ_diag i : ℂ))) * s).re) / 2 ∧
        (1 - s.re) / 2 ≤ phiTotalChord (δ_diag i) x) ∧
    (MonotoneOn psiAbsorption (Ici 0) ∧ ConcaveOn ℝ (Ici (0 : ℝ)) psiAbsorption) ∧
    (∀ {h : ℂ → ℂ},
      DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      (∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im) →
      Tendsto (fun γ : ℝ => (h ((γ : ℂ) * Complex.I)).im / γ) atTop (𝓝 0) →
      (∀ a b : ℝ, 0 < a → a ≤ b →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ E ∈ Icc a b, ∀ γ ∈ Ioc (0 : ℝ) 1,
          (h ((E : ℂ) + (γ : ℂ) * Complex.I)).im ≤ M) →
      ∃ (μ : Measure ℝ),
        Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ ∧
        (∀ E₀ γ : ℝ, 0 < γ →
          (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im =
            (1 / Real.pi) * ∫ ω : ℝ, (γ / (γ ^ 2 + (E₀ - ω) ^ 2)) ∂μ) ∧
        (μ.restrict (Ioi (0 : ℝ)) ≪ volume.restrict (Ioi (0 : ℝ))) ∧
        (∃ f : ℝ → ℝ, (∀ E, 0 ≤ f E) ∧
          μ.restrict (Ioi (0 : ℝ)) =
            (volume.restrict (Ioi (0 : ℝ))).withDensity (fun E => ENNReal.ofReal (f E)) ∧
          ∀ E₀ γ : ℝ, 0 < γ →
            IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * f E) (Ioi (0 : ℝ)) volume ∧
            (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * f E) =
              (1 / Real.pi) * ∫ ω in Ioi (0 : ℝ), (γ / (γ ^ 2 + (E₀ - ω) ^ 2)) ∂μ ∧
            (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * f E) ≤
              (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im)) ∧
    (∀ (h : ℂ → ℂ),
      DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      ContinuousOn h {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} →
      (∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im) →
      ∀ (ImL : ℂ → ℝ),
      (∀ E₀ γ : ℝ, 0 < γ → 0 < ImL ((E₀ : ℂ) + (γ : ℂ) * Complex.I)) →
      (∀ E₀ γ : ℝ, 0 < γ → (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im ≤ (ImL ((E₀ : ℂ) + (γ : ℂ) * Complex.I))⁻¹) →
      Tendsto (fun γ : ℝ => (γ * ImL ((γ : ℂ) * Complex.I))⁻¹) atTop (𝓝 0) →
      ∀ (a P : ℝ → ℝ),
      (∀ E : ℝ, 0 < E → 0 < P E) → (∀ E : ℝ, 0 < E → 0 ≤ a E ∧ a E ≤ 1) →
      AEStronglyMeasurable (fun E : ℝ => (1 - Real.sqrt (1 - a E)) / (2 * P E)) (volume.restrict (Ioi (0 : ℝ))) →
      (∀ E : ℝ, 0 < E → (1 - Real.sqrt (1 - a E)) / (2 * P E) ≤ (h (E : ℂ)).im) →
      ∀ E₀ γ : ℝ, 0 < γ →
        IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * ((1 - Real.sqrt (1 - a E)) / (2 * P E))) (Ioi (0 : ℝ)) volume ∧
        IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * (h (E : ℂ)).im) (Ioi (0 : ℝ)) volume ∧
        (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * ((1 - Real.sqrt (1 - a E)) / (2 * P E))) ≤
          (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (h (E : ℂ)).im) ∧
        (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (h (E : ℂ)).im) ≤
          (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im ∧
        (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im ≤ (ImL ((E₀ : ℂ) + (γ : ℂ) * Complex.I))⁻¹) := by
  refine ⟨fun ℓ {_x} hx => exteriorLogDeriv_ofReal_im ℓ hx, ?_, ⟨psiAbsorption_monoOn, psiAbsorption_concaveOn⟩,
    fun h1 h2 h3 h4 => herglotz_upperHalfPlane_posAxis_ac h1 h2 h3 h4,
    finiteRange_causal_poisson_sum_rule⟩
  intro ι _ _ F hF Δ_diag P_diag hP φ_diag δ_diag c_flux hc S hM
  set S_HS : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (2 * Complex.I * (δ_diag i : ℂ)))
  have hST := finiteRange_S_matching_identity hF hP hc S hM
  have hPass := finiteRange_S_passive_of_F_passive hF hP S hST
  have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hU1 : S_HS * S_HSᴴ = 1 := by
    simp only [S_HS, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    rw [show (2 * Complex.I * (δ_diag i : ℂ)) + starRingEnd ℂ (2 * Complex.I * (δ_diag i : ℂ)) = 0 by
      simp [map_mul, h2c, Complex.conj_I, Complex.conj_ofReal], Complex.exp_zero]
  have hU2 : S_HSᴴ * S_HS = 1 := by
    simp only [S_HS, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    rw [show starRingEnd ℂ (2 * Complex.I * (δ_diag i : ℂ)) + (2 * Complex.I * (δ_diag i : ℂ)) = 0 by
      simp [map_mul, h2c, Complex.conj_I, Complex.conj_ofReal], Complex.exp_zero]
  have hE := finiteRange_pointwise_energy_identity S S_HS _ hU1 hU2 hST
  refine ⟨hST, hPass, hE.2.2, fun i => ?_⟩
  exact ⟨resTMatrix_diag_im_eq hP _ i, finiteRange_nonlinear_absorption_and_chord S _ δ_diag hST hPass i⟩

/-! ### Theorem 2.2: Nicholson's Identity, Derived Causal Budgets, `4π R²` Mittag--Leffler, and `p`-Wave `T⁰` Ceiling -/

/-- **Theorem 2.2 Part 1 & low-`T` Part 2 (Nicholson's identity, strict monotonicity & bounds
Eq. (23), finite-pole causal budget via Jensen from assumed per-pole bounds `B_pole`, `sInf`
water-filling dual Eq. (18) from an assumed budget `B`, actual `I_ℓ(β)` factorial decay
`≤ C₂ ℓ^{7/2} (k_th R)^{2ℓ-1} (e / (4ℓ))^ℓ` derived from exact `penetrability ℓ` and
`exteriorLogDeriv ℓ`, and all-`ℓ` low-`k_th R` ceiling `∑' ℓ, (2ℓ+1) I_ℓ(β) ≤ 1 + M (k_th R)`).** -/
theorem thm_2_2_nicholson_water_filling_and_convergence :
    (∀ (ℓ : ℕ) {x : ℝ}, x ≠ 0 →
      ‖riccatiH1 ℓ (x : ℂ)‖ ^ 2 = nicholsonPoly ℓ x ∧
      (riccatiJ ℓ (x : ℂ)).re ^ 2 + (riccatiY ℓ (x : ℂ)).re ^ 2 = nicholsonPoly ℓ x) ∧
    (∀ (ℓ : ℕ), StrictMonoOn (penetrability ℓ) (Ioi (0 : ℝ)) ∧
      ∀ {z : ℝ}, 0 < z →
        (((2 * ℓ - 1)‼ : ℝ) ^ 2) / z ^ (2 * ℓ) ≤ nicholsonPoly ℓ z ∧
        penetrability ℓ z ≤ z ^ (2 * ℓ + 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) ∧
    (∀ {ι κ : Type*} (s : Finset ι), s.Nonempty →
      ∀ (J : Finset κ) (c E_pole γ_pole B_pole : κ → ℝ),
      (∀ j ∈ J, 0 ≤ c j) → (∀ j ∈ J, 0 < γ_pole j) →
      ∀ (P : ℝ → ℝ), (∀ E > 0, 0 < P E) →
      ∀ (a : ι → ℝ → ℝ),
      (∀ m ∈ s, ∀ E > 0, 0 ≤ a m E) → (∀ m ∈ s, ∀ E > 0, a m E ≤ 1) →
      (∀ m ∈ s, ∀ j ∈ J, IntegrableOn (fun E => poissonKernel (E_pole j) (γ_pole j) E *
        ((1 - Real.sqrt (1 - a m E)) / (2 * P E))) (Ioi 0) volume) →
      (∀ m ∈ s, ∀ j ∈ J, (∫ E in Ioi (0 : ℝ), poissonKernel (E_pole j) (γ_pole j) E *
        ((1 - Real.sqrt (1 - a m E)) / (2 * P E))) ≤ B_pole j) →
      IntegrableOn (fun E => ((∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E)) *
        (1 - Real.sqrt (1 - (∑ m ∈ s, a m E) / (s.card : ℝ)))) (Ioi 0) volume →
      (∫ E in Ioi (0 : ℝ), ((∑ j ∈ J, c j * poissonKernel (E_pole j) (γ_pole j) E) / (2 * P E)) *
        (1 - Real.sqrt (1 - (∑ m ∈ s, a m E) / (s.card : ℝ)))) ≤ ∑ j ∈ J, c j * B_pole j) ∧
    (∀ (β B : ℝ), 0 < β → ∀ (s_fn phi : ℝ → ℝ),
      (∀ E, 0 < E → 0 ≤ s_fn E) → (∀ E, 0 < E → s_fn E ≤ 1) → (∀ E, 0 < E → 0 ≤ phi E) →
      IntegrableOn (fun E => thermalWeight β E * (1 - (s_fn E) ^ 2)) (Ioi 0) volume →
      IntegrableOn (fun E => phi E * (1 - s_fn E)) (Ioi 0) volume →
      (∀ (lam : ℝ), 0 ≤ lam → IntegrableOn (fun E => wfIntegrandInelastic β E (lam * phi E)) (Ioi 0) volume) →
      (∫ E in Ioi (0 : ℝ), phi E * (1 - s_fn E)) ≤ B →
      (∫ E in Ioi (0 : ℝ), thermalWeight β E * (1 - (s_fn E) ^ 2)) ≤
        sInf {y : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
          y = lam * B + ∫ E in Ioi (0 : ℝ), wfIntegrandInelastic β E (lam * phi E)}) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (R μ ℏ kBT : ℝ) (ℓ : ℕ), 0 < R → 0 < μ → 0 < ℏ → 0 < kBT →
        kThermal ℏ μ kBT * R ≤ 1 / 4 → 1 ≤ ℓ →
        ∀ (F : ℂ → ℂ) (F_bdy : ℝ → ℂ),
          DifferentiableOn ℂ F {z : ℂ | 0 < z.im} →
          (∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) →
          (∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
            Tendsto (fun η : ℝ => F ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (F_bdy E))) →
          let k_R : ℝ → ℝ := fun E => Real.sqrt (2 * μ * E) / ℏ * R
          let a_ℓ : ℝ → ℝ := fun E =>
            4 * (F_bdy E).im * penetrability ℓ (k_R E) /
              ‖F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ)‖ ^ 2
          (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a_ℓ E) ≤
            C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * (kThermal ℏ μ kBT * R) ^ (2 * ℓ - 1) *
              (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ) ∧
    (∃ M : ℝ, 0 ≤ M ∧
      ∀ (R μ ℏ kBT : ℝ), 0 < R → 0 < μ → 0 < ℏ → 0 < kBT →
        kThermal ℏ μ kBT * R ≤ 1 / 4 →
        ∀ (F : ℕ → ℂ → ℂ) (F_bdy : ℕ → ℝ → ℂ),
          (∀ ℓ, DifferentiableOn ℂ (F ℓ) {z : ℂ | 0 < z.im}) →
          (∀ ℓ z, 0 < z.im → 0 ≤ (F ℓ z).im) →
          (∀ ℓ, ∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
            Tendsto (fun η : ℝ => F ℓ ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (F_bdy ℓ E))) →
          let k_R : ℝ → ℝ := fun E => Real.sqrt (2 * μ * E) / ℏ * R
          let a : ℕ → ℝ → ℝ := fun ℓ E =>
            4 * (F_bdy ℓ E).im * penetrability ℓ (k_R E) /
              ‖F_bdy ℓ E + exteriorLogDeriv ℓ (k_R E : ℂ)‖ ^ 2
          Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a ℓ E)) ∧
          (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a ℓ E)) ≤
            1 + M * (kThermal ℏ μ kBT * R)) := by
  refine ⟨fun ℓ {_x} hx => riccati_nicholson_identity ℓ hx,
    fun ℓ => ⟨(nicholson_penetrability_bounds ℓ).2,
      fun {z} hz => ⟨((nicholson_penetrability_bounds ℓ).1 z hz).2.1,
        ((nicholson_penetrability_bounds ℓ).1 z hz).2.2.2.2⟩⟩,
    fun s hs J c E_p γ_p B_p hc hγ P hP a ha0 ha1 hint hpo havg =>
      causal_budget_from_poisson_jensen s hs J c E_p γ_p B_p hc hγ P hP a ha0 ha1 hint hpo havg,
    ?_, passiveDtN_actual_I_ell_factorial_bound, passiveDtN_low_kthR_all_l_ceiling⟩
  intro β B hβ s_fn phi hs0 hs1 hphi hint1 hint2 hint3 hbud
  exact water_filling_inf_le (fun lam => lam * B + ∫ E in Ioi (0 : ℝ), wfIntegrandInelastic β E (lam * phi E))
    fun lam hlam => finiteRange_water_filling_dual β B lam hβ hlam s_fn phi hs0 hs1 hphi hint1 hint2 (hint3 lam hlam) hbud

/-- **Theorem 2.2 Parts 2 & 3 (Black-sphere scale identity, high-`x` discrete Gaussian comparison
sum, `s`-wave `f_0* = kR tan(kR)` Herglotz passivity for `Re z > 0, Im z > 0` and `S_0 = -1`,
infinite positive-zero Mittag--Leffler Herglotz convergence and strict passivity given
`Summable (En⁻¹)`, and pointwise total-chord dual).** -/
theorem thm_2_2_high_T_interpolation_and_4piR2 :
    (∀ (ℏ μ kBT R : ℝ), 0 < ℏ → 0 < μ → 0 < kBT → 0 < R →
      Real.pi * R ^ 2 * meanRelSpeed μ kBT = K0Unit ℏ μ kBT * (kThermal ℏ μ kBT * R) ^ 2) ∧
    (∀ δ : ℝ, δ < 1 →
      Tendsto (fun x : ℝ =>
        (1 / x ^ 2) * ∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
          Real.exp (-((1 - δ) / x ^ 2) * ((ℓ : ℝ) + 1 / 2) ^ 2))
        atTop (𝓝 (1 / (1 - δ)))) ∧
    (∀ x y : ℝ, 0 < x → 0 < y →
      0 < (((x : ℂ) + (y : ℂ) * Complex.I) * Complex.tan ((x : ℂ) + (y : ℂ) * Complex.I)).im) ∧
    (∀ kR : ℝ, 0 < kR → Real.cos kR ≠ 0 →
      let f0 : ℂ := ((kR * Real.tan kR : ℝ) : ℂ)
      let L0 : ℂ := Complex.I * (kR : ℂ)
      Complex.exp (-(2 * Complex.I * (kR : ℂ))) * ((f0 + starRingEnd ℂ L0) / (f0 + L0)) = -1) ∧
    (∀ (ℓ : ℕ) (En : ℕ → ℝ), (∀ n, 0 < En n) → Summable (fun n => (En n)⁻¹) →
      ∀ {E : ℂ}, 0 < E.im →
      Summable (fun n => (2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2) ∧
      0 < (-(ℓ : ℂ) - ∑' n, ((2 * (En n : ℂ)) / (E - (En n : ℂ)) + 2)).im) ∧
    (∀ (w M δ x : ℝ), 0 < w → 0 ≤ M → 0 ≤ x → x ≤ 1 →
      w * phiTotalChord δ x - M * x ≤
        (w - M + Real.sqrt (w ^ 2 + M ^ 2 - 2 * w * M * Real.cos (2 * δ))) / 2) :=
  ⟨fun ℏ μ kBT R hℏ hμ hkBT hR => black_sphere_eq_K0Unit_mul_kthR_sq ℏ μ kBT R hℏ hμ hkBT hR,
   fun _ hδ => finiteRange_high_kthR_gaussian_limit hδ,
   sWave_tan_herglotz_and_S_eq_neg_one.1,
   sWave_tan_herglotz_and_S_eq_neg_one.2,
   fun ℓ En hpos hsum _ hγ => mittag_leffler_infinite_series_herglotz ℓ En hpos hsum hγ,
   fun w M δ x hw hM hx0 hx1 => pointwise_wf_total_chord_le w M δ x hw hM hx0 hx1⟩

/-- **Theorem 2.2 Part 4 (Zero-own-step sharp `T → 0⁺` `T^{ℓ-1}` ceiling Eq. (2.13) directly
from ANY passive holomorphic partial-wave DtN function `F : ℂ → ℂ` on `ℂ₊` with `a.e.` radial
boundary limits `F_bdy` on `(0, ∞)` — deriving unitarity `0 ≤ a_ℓ ≤ 1`, `a_ℓ ≤ p_res ≤ 4` a.e.,
the causal Poisson sum rule Eq. (2.8) via shifted-Poisson + Fatou, and thermal integrability with
no assumed Poisson or unitarity hypotheses; exact `p`-wave constant `54.780 < pWaveFRConst < 54.782`;
explicit passive `p`-wave Robin family in the exact same class obeying `0 ≤ a ≤ 1` and exact
nonlinear Eq. (2.8) at all `(E₀, γ)` and saturating Eq. (2.14) to ratio `1` as `T → 0⁺`; and
whole-line Lorentzian resonance integral).** -/
theorem thm_2_2_pwave_T0_ceiling :
    (∀ (g ℏ R μ : ℝ) (ℓ : ℕ), 0 ≤ g → 0 < ℏ → 0 < R → 0 < μ → 1 ≤ ℓ →
      ∀ ε > 0, ∃ kBT₀ > 0, ∀ kBT : ℝ, 0 < kBT → kBT < kBT₀ →
        ∀ (F : ℂ → ℂ) (F_bdy : ℝ → ℂ),
          DifferentiableOn ℂ F {z : ℂ | 0 < z.im} →
          (∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) →
          (∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
            Tendsto (fun η : ℝ => F ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (F_bdy E))) →
          let k_R : ℝ → ℝ := fun E => Real.sqrt (2 * μ * E) / ℏ * R
          let a_ℓ : ℝ → ℝ := fun E =>
            4 * (F_bdy E).im * penetrability ℓ (k_R E) /
              ‖F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ)‖ ^ 2
          let p_res : ℝ → ℝ := fun E =>
            4 * penetrability ℓ (k_R E) * (-(F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ))⁻¹).im
          (∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
            0 ≤ a_ℓ E ∧ a_ℓ E ≤ 1 ∧ a_ℓ E ≤ p_res E ∧ p_res E ≤ 4) ∧
          IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * a_ℓ E) (Ioi 0) volume ∧
          IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p_res E) (Ioi 0) volume ∧
          g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
            (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a_ℓ E) ≤
          (finiteRangeHighLConst g ℓ + ε) * (ℏ * R / μ) * (kThermal ℏ μ kBT * R) ^ (2 * ℓ - 2) ∧
          g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
            (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * p_res E) ≤
          (finiteRangeHighLConst g ℓ + ε) * (ℏ * R / μ) * (kThermal ℏ μ kBT * R) ^ (2 * ℓ - 2)) ∧
    (∀ g : ℝ, finiteRangeHighLConst g 1 = g * pWaveFRConst) ∧
    ((54.780 : ℝ) < pWaveFRConst ∧ pWaveFRConst < 54.782) ∧
    (∀ (g ℏ R μ : ℝ), 0 ≤ g → 0 < ℏ → 0 < R → 0 < μ →
      ∀ ε > 0, ∀ᶠ kBT : ℝ in 𝓝[>] 0,
        let x_r := Real.sqrt (3 / 2) * (kThermal ℏ μ kBT * R)
        let f : ℂ := ((1 / (1 + x_r ^ 2) : ℝ) : ℂ) + Complex.I * ((x_r ^ ((5 : ℝ) / 2) : ℝ) : ℂ)
        let a : ℝ → ℝ := fun E =>
          4 * f.im * penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R) /
            ‖f + exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ)‖ ^ 2
        0 < f.im ∧
        (∀ E > 0, 0 ≤ a E ∧ a E ≤ 1) ∧
        (∀ E₀ γ : ℝ, 0 < γ →
          let E : ℂ := (E₀ : ℂ) + (γ : ℂ) * Complex.I
          let k_E : ℂ := (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) ^ ((1 : ℂ) / 2)
          IntegrableOn (fun t => poissonKernel E₀ γ t *
            ((1 - Real.sqrt (1 - a t)) / (2 * penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R)))) (Ioi 0) volume ∧
          (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
            ((1 - Real.sqrt (1 - a t)) / (2 * penetrability 1 (Real.sqrt (2 * μ * t) / ℏ * R)))) ≤
              (exteriorLogDeriv 1 (k_E * (R : ℂ))).im⁻¹) ∧
        IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * a E) (Ioi 0) volume ∧
        (g * pWaveFRConst - ε) * (ℏ * R / μ) ≤
          3 * g * K0Unit ℏ μ kBT * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a E)) ∧
    (∀ (E_r α Γ_rad Γ_in : ℝ), 0 < α → 0 < Γ_rad → 0 ≤ Γ_in →
      (∫ E : ℝ, (4 * Γ_rad * (Γ_rad + Γ_in)) / ((α * (E - E_r)) ^ 2 + (Γ_rad + Γ_in) ^ 2)) =
        (4 * Real.pi / α) * Γ_rad) := by
  refine ⟨fun g ℏ R μ ℓ hg hℏ hR hμ hℓ => passiveDtN_highL_sharp_T0_ceiling g ℏ R μ ℓ hg hℏ hR hμ hℓ,
    finiteRange_pwave_const_eq, pwave_fr_numeric_bracket, ?_,
    fun E_r α Γ_rad Γ_in hα hΓr hΓi => robin_resonance_lorentzian_integral E_r α Γ_rad Γ_in hα hΓr hΓi⟩
  intro g ℏ R μ hg hℏ hR hμ ε hε
  filter_upwards [self_mem_nhdsWithin, pWaveRobin_thermal_rate_saturates g ℏ R μ hg hℏ hR hμ ε hε] with kBT (hkBT : 0 < kBT) hsat
  set x_r := Real.sqrt (3 / 2) * (kThermal ℏ μ kBT * R)
  have hxr_pos : 0 < x_r := by dsimp only [x_r]; unfold kThermal; positivity
  set f : ℂ := ((1 / (1 + x_r ^ 2) : ℝ) : ℂ) + Complex.I * ((x_r ^ ((5 : ℝ) / 2) : ℝ) : ℂ)
  have hf_im_eq : f.im = x_r ^ ((5 : ℝ) / 2) := by
    dsimp only [f]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul]
  have hf_im : 0 < f.im := by rw [hf_im_eq]; exact Real.rpow_pos_of_pos hxr_pos _
  have hpoiss := (passiveDtN_causal_poisson_and_unitarity ℏ R μ 1 hℏ hR hμ (fun _ => f) (fun _ => f)
    (differentiableOn_const f) (fun _ _ => hf_im.le) (Eventually.of_forall fun _ => tendsto_const_nhds)).2.2.2.1
  have hpt : ∀ E > 0,
      0 ≤ 4 * f.im * penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R) /
            ‖f + exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ)‖ ^ 2 ∧
      4 * f.im * penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R) /
            ‖f + exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    intro E hE
    set x := Real.sqrt (2 * μ * E) / ℏ * R
    have hx_pos : 0 < x := by positivity
    have hP_pos : 0 < penetrability 1 x := ((nicholson_penetrability_bounds 1).1 x hx_pos).2.2.1
    set w : ℂ := f + exteriorLogDeriv 1 (x : ℂ)
    have hw_im : w.im = f.im + penetrability 1 x := by
      dsimp only [w]; rw [Complex.add_im, exteriorLogDeriv_ofReal_im 1 hx_pos]
    have hw_im_pos : 0 < w.im := by rw [hw_im]; linarith
    have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw_im_pos; exact lt_irrefl _ hw_im_pos
    have hnsq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    refine ⟨div_nonneg (by positivity) hnsq_pos.le, ?_⟩
    rw [div_le_one hnsq_pos]
    have hw_ge : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg w.re]
    rw [hw_im] at hw_ge
    nlinarith [sq_nonneg (f.im - penetrability 1 x)]
  have ha_eq_robin : ∀ E : ℝ,
      pWaveRobinAbsorption x_r (Real.sqrt (2 * μ * E) / ℏ * R) =
      4 * f.im * penetrability 1 (Real.sqrt (2 * μ * E) / ℏ * R) /
        ‖f + exteriorLogDeriv 1 ((Real.sqrt (2 * μ * E) / ℏ * R : ℝ) : ℂ)‖ ^ 2 := fun E => by
    dsimp only [pWaveRobinAbsorption, pWaveRobinF, f]
    rw [hf_im_eq]
  refine ⟨hf_im, hpt, fun E₀ γ hγ => ⟨(hpoiss E₀ γ hγ).1, (hpoiss E₀ γ hγ).2.1⟩, ?_, ?_⟩
  · simpa only [ha_eq_robin] using hsat.1
  · simpa only [ha_eq_robin] using hsat.2

/-! ### Theorem 3.1: Shifted Cayley--Schur, DtN Fabry--Pérot, Causal Poisson Eq. (28), and Weyl Limit-Circle `R₀ → 0⁺` -/

/-- **Theorem 3.1 Parts 1, 2, & 3 (Shifted Cayley--Schur contractivity, direct DtN derivation of
`fabryPerotS` up to the hard-sphere phase factor, scalar energy identity Eq. (26), sharp
reverse-triangle bound Eq. (27) with iff equality, and abstract scalar causal Poisson sum rule
Eq. (28) given holomorphy, boundary continuity, zero linear growth, and pointwise bounds).** -/
theorem thm_3_1_cayley_fabry_perot_and_poisson :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ),
      isPassive F → ∀ (s c₀ : ℝ), 0 < c₀ →
      IsUnit (F + ((s / 4 : ℝ) : ℂ) • 1 + ((c₀ : ℂ) * Complex.I) • 1) ∧
      isContractive (shiftedCayleyIn F s c₀)) ∧
    (∀ (F L : ℂ), 0 ≤ F.im → 0 < L.im → ∀ (s : ℝ) {c₀ : ℝ}, 0 < c₀ →
      let ρ_in : ℂ := ((F + (s / 4 : ℝ)) - Complex.I * (c₀ : ℂ)) / ((F + (s / 4 : ℝ)) + Complex.I * (c₀ : ℂ))
      let ρ_ext : ℂ := shiftedCayleyExtScalar L s c₀
      let e_phase : ℂ := (1 - ρ_ext) / (1 - starRingEnd ℂ ρ_ext)
      ‖ρ_ext‖ < 1 ∧ F + L ≠ 0 ∧ 1 - ρ_ext ≠ 0 ∧ 1 - ρ_in * ρ_ext ≠ 0 ∧ ‖e_phase‖ = 1 ∧
      (F + starRingEnd ℂ L) / (F + L) = fabryPerotS e_phase ρ_in ρ_ext) ∧
    (∀ (e_iθ ρ_in ρ_ext : ℂ), ‖e_iθ‖ = 1 → ‖ρ_in‖ ≤ 1 → ‖ρ_ext‖ < 1 →
      let S := fabryPerotS e_iθ ρ_in ρ_ext
      let S_u := univS e_iθ ρ_ext
      let r := ‖ρ_ext‖
      let T := 1 - r ^ 2
      let a := 1 - ‖S‖ ^ 2
      let G := caratheodoryScalar ρ_in ρ_ext
      0 < G.re ∧ G.re ≤ (1 + r) / (1 - r) ∧
      (1 - ‖S‖ ^ 2) + ‖S - S_u‖ ^ 2 = T * G.re ∧
      0 ≤ a ∧ a ≤ 1 ∧
      (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) ≤ G.re ∧
      ((1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) = G.re ↔
        (ρ_in * ρ_ext).im = 0 ∧ (ρ_in * ρ_ext).re ≤ r ^ 2)) ∧
    (∀ (G : ℂ → ℂ),
      DifferentiableOn ℂ G {z : ℂ | 0 < z.im} →
      ContinuousOn G {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} →
      (∀ z : ℂ, 0 < z.im → 0 ≤ (G z).re) →
      ∀ (r_c : ℂ → ℝ),
      (∀ E₀ γ : ℝ, 0 < γ → r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I) < 1) →
      (∀ E₀ γ : ℝ, 0 < γ →
        (G ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).re ≤
          (1 + r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I)) / (1 - r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I))) →
      Tendsto (fun γ : ℝ =>
        ((1 + r_c ((γ : ℂ) * Complex.I)) / (1 - r_c ((γ : ℂ) * Complex.I))) / γ) atTop (𝓝 0) →
      ∀ (r_real a : ℝ → ℝ),
      (∀ E : ℝ, 0 < E → 0 ≤ r_real E ∧ r_real E < 1) →
      (∀ E : ℝ, 0 < E → 0 ≤ a E ∧ a E ≤ 1) →
      AEStronglyMeasurable (fun E : ℝ =>
        (1 - r_real E) / (1 + r_real E) +
          (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E)))
        (volume.restrict (Ioi (0 : ℝ))) →
      (∀ E : ℝ, 0 < E →
        (1 - r_real E) / (1 + r_real E) +
          (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E)) ≤ (G (E : ℂ)).re) →
      ∀ E₀ γ : ℝ, 0 < γ →
        IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E *
          ((1 - r_real E) / (1 + r_real E) +
            (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E))))
          (Ioi (0 : ℝ)) volume ∧
        (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E *
          ((1 - r_real E) / (1 + r_real E) +
            (2 * r_real E / (1 - (r_real E) ^ 2)) * (1 - Real.sqrt (1 - a E)))) ≤
          (1 + r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I)) / (1 - r_c ((E₀ : ℂ) + (γ : ℂ) * Complex.I))) :=
  ⟨fun _ hF s _ hc₀ => shiftedCayleyIn_contractive hF s hc₀,
   fun F L hF hL s {_c₀} hc₀ =>
     ⟨(powerLaw_exterior_strict_contraction L hL s hc₀).2,
      powerLaw_fabry_perot_from_dtn F L hF hL s hc₀⟩,
   fun e_iθ ρ_in ρ_ext he hin hext => by
     have hC := powerLaw_caratheodory_re_bound ρ_in ρ_ext hin hext
     have hFP := powerLaw_fabry_perot_and_reverse_triangle e_iθ ρ_in ρ_ext he hin hext
     exact ⟨hC.2.2.1, hC.2.2.2, hFP.2.2.2.1, hFP.2.1, hFP.2.2.1, hFP.2.2.2.2.1, eq_comm.trans hFP.2.2.2.2.2.2⟩,
   powerLaw_causal_poisson_sum_rule⟩

/-- **Theorem 3.1 Part 4 (Weyl limit-circle `R₀ → 0⁺` convergence and accelerated
`O(R₀^{min(s - 2, s/2 + 1)})` squared-modulus and modulus convergence rates proved directly from
the Liouville--Green Riccati ODE with `‖ρ‖ ≤ 1`, plus `r_lim < 1` for `γ > 0` from an assumed
Green identity and limits; Eq. (29)).** -/
theorem thm_3_1_weyl_limit_circle :
    (∀ {s α r : ℝ}, 2 < s → 0 < r → HasDerivAt (wkbPhase s α) (-wkbLocalK s α r) r) ∧
    (∀ {s α r₁ : ℝ}, 2 < s → 0 < α → 0 < r₁ →
      ∀ (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ),
      (∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1) →
      (∀ r ∈ Ioc 0 r₁, HasDerivAt ρ (riccatiRHS s α ℓ E ρ r) r) →
      ∃ ρ_lim : ℂ,
        Tendsto ρ (𝓝[>] 0) (𝓝 ρ_lim) ∧
        ‖ρ_lim‖ ≤ 1 ∧
        (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ R₀ ∈ Ioc 0 r₁, ‖ρ R₀ - ρ_lim‖ ≤ C₁ * R₀ ^ (s / 2 - 1)) ∧
        (∃ C_osc C_γ : ℝ, 0 ≤ C_osc ∧ 0 ≤ C_γ ∧
          ∀ R₀ ∈ Ioc 0 (min r₁ 1),
            |‖ρ R₀‖ ^ 2 - ‖ρ_lim‖ ^ 2| ≤ C_osc * R₀ ^ (s - 2) + C_γ * |E.im| * R₀ ^ (s / 2 + 1) ∧
            |‖ρ R₀‖ ^ 2 - ‖ρ_lim‖ ^ 2| ≤
              (C_osc + C_γ * |E.im|) * R₀ ^ (min (s - 2) (s / 2 + 1)) ∧
            ((E.im = 0 ∨ s ≤ 6) →
              |‖ρ R₀‖ ^ 2 - ‖ρ_lim‖ ^ 2| ≤ (C_osc + C_γ * |E.im|) * R₀ ^ (s - 2)) ∧
            (ρ_lim ≠ 0 →
              |‖ρ R₀‖ - ‖ρ_lim‖| ≤
                (C_osc + C_γ * |E.im|) / ‖ρ_lim‖ * R₀ ^ (min (s - 2) (s / 2 + 1)) ∧
              ((E.im = 0 ∨ s ≤ 6) →
                |‖ρ R₀‖ - ‖ρ_lim‖| ≤ (C_osc + C_γ * |E.im|) / ‖ρ_lim‖ * R₀ ^ (s - 2))))) ∧
    (∀ {γ c0 I_tot : ℝ}, 0 < γ → 0 < c0 → 0 < I_tot →
      ∀ (r_ext c_minus I_tail : ℝ → ℝ) {r_lim : ℝ}, 0 ≤ r_lim →
      Tendsto r_ext (𝓝[>] 0) (𝓝 r_lim) →
      Tendsto c_minus (𝓝[>] 0) (𝓝 c0) →
      Tendsto I_tail (𝓝[>] 0) (𝓝 I_tot) →
      (∀ᶠ R₀ in 𝓝[>] 0, c_minus R₀ ^ 2 * (1 - r_ext R₀ ^ 2) = γ * I_tail R₀) →
      r_lim < 1) := by
  refine ⟨fun hs hr => hasDerivAt_wkbPhase hs hr, ?_,
    fun hγ hc0 hI r_ext c_m I_t _ hnn h1 h2 h3 h4 => weyl_limit_circle_strict_contraction hγ hc0 hI r_ext c_m I_t hnn h1 h2 h3 h4⟩
  intro s α r₁ hs hα hr₁ ℓ E ρ h1 h2
  obtain ⟨ρ_lim, ht, _, hle, C₁, hC₁, hb₁⟩ := weyl_limit_circle_convergence hs hα hr₁ ℓ E ρ h1 h2
  obtain ⟨ρ_lim', ht', _, C_osc, C_γ, hCo, hCg, hacc⟩ :=
    weyl_limit_circle_accelerated_modulus_rate hs hα hr₁ ℓ E ρ h1 h2
  have heq : ρ_lim' = ρ_lim := tendsto_nhds_unique ht' ht
  subst heq
  refine ⟨ρ_lim', ht', hle, ⟨C₁, hC₁, hb₁⟩, ⟨C_osc, C_γ, hCo, hCg, fun R₀ hR₀ => ?_⟩⟩
  have ⟨ha1, ha2, ha3⟩ := hacc R₀ hR₀
  refine ⟨ha1, ha2, ha3, fun hne => ?_⟩
  have hpos : 0 < ‖ρ_lim'‖ := norm_pos_iff.mpr hne
  refine ⟨?_, fun hcond => ?_⟩
  · simpa [div_mul_eq_mul_div] using weyl_limit_circle_norm_rate_of_sq (norm_nonneg (ρ R₀)) hpos ha2
  · simpa [div_mul_eq_mul_div] using weyl_limit_circle_norm_rate_of_sq (norm_nonneg (ρ R₀)) hpos (ha3 hcond)

/-! ### Theorem 3.2: Direct ODE + Weber--Schafheitlin Derivation of `α_ℓ, c_ℓ`, Thermal Ceilings, and Gorin--Langevin Recovery -/

/-- **Theorem 3.2 Part 1 (Zero-energy radial Schrödinger ODE with global derivative `u'`, direct
Weber--Schafheitlin `L²` integral equality for the closed form `alphaGeneral`, Gamma-function
identities for `cGeneral` matching non-integer and integer `ν`, exact `s = 6, 4` closed forms,
`p`-wave effective causal radii, and kernel-certified `p`-wave Langevin bracket; Eqs. (30)–(33),
(35)–(36)).** -/
theorem thm_3_2_ode_weber_schafheitlin_constants :
    (∀ (s : ℝ), 2 < s → ∀ (ℓ : ℕ), ∃ u' : ℝ → ℝ, ∀ (ρ : ℝ), 0 < ρ →
      HasDerivAt (zeroEnergyBesselSol s ℓ) (u' ρ) ρ ∧
      HasDerivAt u' (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 - 1 / ρ ^ s) * zeroEnergyBesselSol s ℓ ρ) ρ) ∧
    (∀ (s : ℝ), 2 < s → ∀ (ℓ : ℕ), 1 ≤ ℓ →
      (Real.pi / ((s - 2) / 2)) * ∫ ρ in Ioi (0 : ℝ), (zeroEnergyBesselSol s ℓ ρ) ^ 2 =
        alphaGeneral s ℓ) ∧
    (∀ (s : ℝ), 2 < s → ∀ (ℓ : ℕ),
      (∀ m : ℤ, (2 * (ℓ : ℝ) + 1) / (s - 2) ≠ m) →
      let ν := (2 * (ℓ : ℝ) + 1) / (s - 2)
      4 * (Real.sin (ν * Real.pi) / (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
        (s - 2) ^ (-2 * ν) * (Real.Gamma (1 - ν) / Real.Gamma (1 + ν)) = cGeneral s ℓ) ∧
    (∀ (s : ℝ), 2 < s → ∀ (ℓ n : ℕ), 1 ≤ n → (2 * (ℓ : ℝ) + 1) / (s - 2) = (n : ℝ) →
      (4 * Real.pi / (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
        (s - 2) ^ (-2 * (n : ℝ)) / ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial n : ℝ)) = cGeneral s ℓ) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → 4 * alphaGeneral 6 ℓ = alphaVdw ℓ) ∧
    (alphaVdw 1 = 8 / 5 ∧ alphaVdw 2 = 8 / 21) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → alphaGeneral 4 ℓ = alphaLang ℓ) ∧
    (alphaLang 1 = 2 * Real.pi / 15) ∧
    (8 * cGeneral 6 1 = c1Vdw ∧ cGeneral 4 0 = 4 ∧ cGeneral 4 1 = 4 / 9) ∧
    (∀ (g ℏ R_vdw R_4 μ : ℝ),
      let coeff := fun (c_1 α_1 : ℝ) =>
        g * (2 * (1 : ℝ) + 1) * (4 * Real.pi ^ ((3 : ℝ) / 2) * c_1 / α_1) *
          (((1 : ℝ) + (1 : ℝ) / 2) / Real.exp 1) ^ ((1 : ℝ) + (1 : ℝ) / 2)
      coeff c1Vdw (alphaVdw 1) = g * pWaveVdwConst ∧
      pWaveVdwConst = reff1VdwFactor * pWaveFRConst ∧
      coeff (4 / 9) (alphaLang 1) = g * pWaveLangConst ∧
      pWaveLangConst = reff1LangFactor * pWaveFRConst ∧
      pWaveLangConst * (ℏ * R_4 / μ) =
        (20 / Real.sqrt Real.pi) * (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2) * K_Langevin ℏ R_4 μ) ∧
    ((29.061 : ℝ) < pWaveLangConst ∧ pWaveLangConst < 29.063) :=
  ⟨fun s hs ℓ => ⟨zeroEnergyBesselSolDeriv s ℓ, fun _ hρ => zeroEnergyBesselSol_ode hs ℓ hρ⟩,
   fun _ hs _ hℓ => zeroEnergyBesselSol_L2_integral_eq_alphaGeneral hs hℓ,
   fun _ hs ℓ hni => cGeneral_eq_noninteger_hankel_matching hs ℓ hni,
   fun _ hs ℓ n hn hν => cGeneral_eq_integer_hankel_matching hs ℓ n hn hν,
   vdw_alpha_exact, vdw_alpha_values, langevin_alpha_exact, langevin_alpha_one,
   threshold_constants_exact, pwave_powerlaw_exact_identities, pwave_langevin_numeric_bracket⟩

/-- **Theorem 3.2 Parts 2, 3, & 4 (Zero-cancellation sharp power-law `T → 0⁺` `T^{ℓ-1}` ceiling
Eq. (34) directly from the defining threshold limits `T(E)/(E/E_s)^{ℓ+1/2} → c_ℓ`,
`(1 - r_c(γ))/(γ/E_s) → α_ℓ`, and Carathéodory Poisson Eq. (28) with no assumed window sum rule
or window integrability; Young--Born split for `1 ≤ ℓ < s - 3/2`; exact centrifugal barriers
`E_b^{(s)}(ℓ)`; classical Gorin & Langevin comparison integrals and discrete sums; and Born
elastic summability given `b ℓ ≤ C (ℓ + 1)^{2(1 - s)}`).** -/
theorem thm_3_2_thermal_gorin_langevin :
    (∀ (g ℏ R_s μ E_s c_ℓ α_ℓ : ℝ) (ℓ : ℕ),
      0 ≤ g → 0 < ℏ → 0 < R_s → 0 < μ →
      E_s = ℏ ^ 2 / (2 * μ * R_s ^ 2) → 0 < c_ℓ → 0 < α_ℓ → 1 ≤ ℓ →
      ∀ (T r_c : ℝ → ℝ),
      (∀ E > 0, 0 < T E) → (∀ γ > 0, 0 ≤ r_c γ ∧ r_c γ < 1) →
      Tendsto (fun E : ℝ => T E / (E / E_s) ^ ((ℓ : ℝ) + 1 / 2)) (𝓝[>] 0) (𝓝 c_ℓ) →
      Tendsto (fun γ : ℝ => (1 - r_c γ) / (γ / E_s)) (𝓝[>] 0) (𝓝 α_ℓ) →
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
              (((ℓ : ℝ) + 1 / 2) / Real.exp 1) ^ ((ℓ : ℝ) + 1 / 2) + ε)) ∧
    (∀ (s : ℝ) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) < s - 3 / 2 →
      (∀ (S S_u : ℂ) (ε : ℝ), 0 < ε → ‖S - 1‖ ^ 2 ≤ (1 + ε) * ‖S - S_u‖ ^ 2 + (1 + ε⁻¹) * ‖S_u - 1‖ ^ 2) ∧
      (let δ := min (s - 3 / 2 - (ℓ : ℝ)) ((ℓ : ℝ) + 3 / 2) / 2
       0 < δ ∧
       Tendsto (fun τ : ℝ => τ ^ δ) (𝓝[>] 0) (𝓝 0) ∧
       Tendsto (fun τ : ℝ => (τ ^ δ)⁻¹ * τ ^ (s - 2) / τ ^ ((ℓ : ℝ) - 1 / 2)) (𝓝[>] 0) (𝓝 0) ∧
       Tendsto (fun τ : ℝ => (τ ^ δ)⁻¹ * (τ ^ (2 * (ℓ : ℝ) + 1) * (Real.log τ) ^ 2) / τ ^ ((ℓ : ℝ) - 1 / 2))
         (𝓝[>] 0) (𝓝 0))) ∧
    (∀ (s α : ℝ), 2 < s → 0 < α → ∀ (ℓ : ℕ), 1 ≤ ℓ →
      (∀ r > 0, ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / r ^ 2 - α / r ^ s ≤ centrifugalBarrier s α ℓ) ∧
      ∃ r_b > 0, ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / r_b ^ 2 - α / r_b ^ s = centrifugalBarrier s α ℓ) ∧
    (∀ (ℏ R_vdw μ kBT : ℝ), 0 < ℏ → 0 < R_vdw → 0 < μ → 0 < kBT →
      let E_vdw := ℏ ^ 2 / (2 * μ * R_vdw ^ 2)
      let τ := kBT / E_vdw
      (K0Unit ℏ μ kBT * (∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-u ^ 3 / (6 * Real.sqrt 3 * τ))) =
        K_Gorin ℏ R_vdw μ τ) ∧
      ∀ δ : ℝ, δ < 1 →
        Tendsto (fun t : ℝ =>
          (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
            Real.exp (-((1 - δ) / (6 * Real.sqrt 3 * t)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ ((3 : ℝ) / 2))) /
          (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) * t ^ ((2 : ℝ) / 3)))
          atTop (𝓝 ((1 - δ) ^ (-(2 : ℝ) / 3)))) ∧
    (∀ (ℏ R_4 μ kBT : ℝ), 0 < ℏ → 0 < R_4 → 0 < μ → 0 < kBT →
      let E_4 := ℏ ^ 2 / (2 * μ * R_4 ^ 2)
      let τ := kBT / E_4
      (K0Unit ℏ μ kBT * (∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-u ^ 4 / (4 * τ))) =
        K_Langevin ℏ R_4 μ) ∧
      ∀ δ : ℝ, δ < 1 →
        Tendsto (fun t : ℝ =>
          (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) *
            Real.exp (-((1 - δ) / (4 * t)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ 2)) /
          Real.sqrt (Real.pi * t))
          atTop (𝓝 ((1 - δ) ^ (-(1 : ℝ) / 2)))) ∧
    (∀ (s C : ℝ), 2 < s → 0 ≤ C → ∀ (b : ℕ → ℝ),
      (∀ ℓ, 0 ≤ b ℓ) → (∀ ℓ, b ℓ ≤ C * ((ℓ : ℝ) + 1) ^ (2 * (1 - s))) →
      Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * b ℓ)) :=
  ⟨powerLaw_sharp_T0_ceiling_from_limits,
   powerLaw_born_total_split,
   fun s α hs hα ℓ hℓ =>
     ⟨(centrifugal_barrier_exact s α hs hα ℓ hℓ).1,
      ⟨(s * α / (2 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))) ^ (1 / (s - 2)),
       (centrifugal_barrier_exact s α hs hα ℓ hℓ).2⟩⟩,
   gorin_classical_capture_recovery, langevin_classical_capture_recovery,
   fun s C hs hC b hnn hle => born_elastic_sum_summable s C hs hC b hnn hle⟩

/-! ### Theorem 4.1: Non-Spherical Operator-Löwner, Push-Through, Redheffer, Coherent Minkowski, and Exact Riccati--Hankel Huygens -/

/-- **Theorem 4.1 (Finite-matrix three-line operator-Löwner Eq. (38), push-through diagonal
identity, `N → ∞` diagonal bound passage from an assumed convergent sequence and eventual bound,
finite-matrix Redheffer star-product trace & reverse-triangle bound, finite-matrix transposition
passivity & row-sum identity, infinite-`ℓ` orientation-averaged transfer given `I_mode ≤ I_max`
and `Summable`, infinite-`ℓ` monochromatic Cauchy--Schwarz Eq. (39) for PSD infinite matrices,
a.e.-summable infinite-`ℓ` thermal `L²` Minkowski Eq. (40) proved via Monotone Convergence with
derived a.e. summability and derived `Q`-integrability, and exact `2 × 2` Quantum Huygens
super-absorber `1 - Sᴴ S = huygensM` wired 100% directly to exact `exteriorLogDeriv`,
`penetrability`, `riccatiH1`, and `riccatiH2` at `k₀ R = 1/2`).** -/
theorem thm_4_1_operator_loewner_galerkin_and_huygens :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i, r i < 1) → ∀ (U : Matrix ι ι ℂ), isContractive U →
      loewnerLE (matRe (symmetrizedG r U))
        (Matrix.diagonal (fun i => (((1 + r i) / (1 - r i) : ℝ) : ℂ)))) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ},
      (∀ i, 0 ≤ r i) → (∀ i, r i < 1) → ∀ {φ_ext : ι → ℝ} {R_in : Matrix ι ι ℂ},
      isContractive R_in →
      let U_ext : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_ext i : ℂ)))
      let A : Matrix ι ι ℂ := (U_ext * diagReal r) * R_in
      ∀ i : ι, (symmetrizedG r (U_ext * R_in)) i i = ((1 + A) * (1 - A)⁻¹) i i) ∧
    (∀ {c₀ r_ℓ : ℝ}, 0 < c₀ → 0 ≤ r_ℓ → r_ℓ < 1 →
      ∀ (L_tilde res_diag : ℂ) (resN_diag : ℕ → ℂ),
      Tendsto resN_diag atTop (𝓝 res_diag) →
      (∀ᶠ N in atTop,
        0 ≤ (L_tilde / (Complex.I * (c₀ : ℂ)) +
              Complex.I * (L_tilde ^ 2 + (c₀ : ℂ) ^ 2) / (c₀ : ℂ) * resN_diag N).re ∧
        (L_tilde / (Complex.I * (c₀ : ℂ)) +
              Complex.I * (L_tilde ^ 2 + (c₀ : ℂ) ^ 2) / (c₀ : ℂ) * resN_diag N).re ≤
          (1 + r_ℓ) / (1 - r_ℓ)) →
      let g_diag : ℂ :=
        L_tilde / (Complex.I * (c₀ : ℂ)) +
          Complex.I * (L_tilde ^ 2 + (c₀ : ℂ) ^ 2) / (c₀ : ℂ) * res_diag
      0 ≤ g_diag.re ∧ g_diag.re ≤ (1 + r_ℓ) / (1 - r_ℓ)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (r : ι → ℝ), (∀ i, 0 ≤ r i) → (∀ i, r i < 1) →
      ∀ (φ_ext : ι → ℝ) (S_univ t_ext R_in : Matrix ι ι ℂ),
      (∃ t_d : ι → ℂ, t_ext = Matrix.diagonal t_d) →
      (∃ s_d : ι → ℂ, S_univ = Matrix.diagonal s_d) →
      t_extᴴ * t_ext = Matrix.diagonal (fun i => ((1 - (r i) ^ 2 : ℝ) : ℂ)) →
      S_univᴴ * S_univ + t_extᴴ * t_ext = 1 →
      S_univᴴ * t_ext + t_extᴴ *
        (Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_ext i : ℂ))) * diagReal r) = 0 →
      isContractive R_in →
      let U_ext : Matrix ι ι ℂ := Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ_ext i : ℂ)))
      let R_ext : Matrix ι ι ℂ := U_ext * diagReal r
      let A : Matrix ι ι ℂ := R_ext * R_in
      let S : Matrix ι ι ℂ := redhefferS S_univ t_ext R_ext R_in
      ((1 - Sᴴ * S) + (S - S_univ)ᴴ * (S - S_univ) =
        t_extᴴ * matRe ((1 + A) * (1 - A)⁻¹) * t_ext) ∧
      ∀ i : ι,
        let a_i := ((1 - Sᴴ * S) i i).re
        let T_i := 1 - (r i) ^ 2
        0 ≤ a_i ∧ a_i ≤ 1 ∧
        (1 - r i) / (1 + r i) + (2 * r i / T_i) * (1 - Real.sqrt (1 - a_i)) ≤
          (matRe ((1 + A) * (1 - A)⁻¹) i i).re) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}, isDissipative H → isDissipative Hᵀ) ∧
    (∀ {ι : Type*} [Fintype ι] (sign : ι → ℤ) (flip : ι ≃ ι) (S : ι → ι → ℂ) (i : ι),
      let S_tilde : ι → ι → ℂ := fun a b => ((-1 : ℂ) ^ (sign a + sign b)) * S (flip b) (flip a)
      (1 : ℝ) - ∑ j : ι, ‖S_tilde i j‖ ^ 2 = (1 : ℝ) - ∑ j : ι, ‖S j (flip i)‖ ^ 2) ∧
    (∀ {g K₀ : ℝ}, 0 ≤ g → 0 ≤ K₀ →
      ∀ (I_mode : (ℓ : ℕ) → ℤ → ℝ) (I_max : ℕ → ℝ),
      (∀ (ℓ : ℕ) m, 0 ≤ I_mode ℓ m) →
      (∀ (ℓ : ℕ) m, m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) → I_mode ℓ m ≤ I_max ℓ) →
      Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * I_max ℓ) →
      g * K₀ * (∑' ℓ : ℕ, ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ), I_mode ℓ m) ≤
        g * K₀ * (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * I_max ℓ)) ∧
    (∀ (M : ℕ → ℕ → ℂ),
      (∀ N : ℕ, (Matrix.of (fun i j : Fin N => M i.1 j.1)).PosSemidef) →
      Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (M ℓ ℓ).re) →
      let v : ℕ → ℂ := fun ℓ => Complex.I ^ ℓ * (Real.sqrt (2 * (ℓ : ℝ) + 1) : ℂ)
      Summable (fun p : ℕ × ℕ => star (v p.1) * M p.1 p.2 * v p.2) ∧
      (∑' p : ℕ × ℕ, star (v p.1) * M p.1 p.2 * v p.2).re ≤
        (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (M ℓ ℓ).re) ^ 2) ∧
    (∀ {β : ℝ}, 0 < β → ∀ (m : ℕ → ℝ → ℝ) (I_max : ℕ → ℝ) (Q : ℝ → ℝ),
      (∀ ℓ E, 0 < E → 0 ≤ m ℓ E) →
      (∀ ℓ, AEStronglyMeasurable (m ℓ) (volume.restrict (Ioi (0 : ℝ)))) →
      (∀ ℓ, 0 ≤ I_max ℓ) →
      (∀ ℓ, IntegrableOn (fun E => thermalWeight β E * m ℓ E) (Ioi 0) volume) →
      (∀ ℓ, (∫ E in Ioi (0 : ℝ), thermalWeight β E * m ℓ E) ≤ I_max ℓ) →
      Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) →
      AEStronglyMeasurable Q (volume.restrict (Ioi (0 : ℝ))) →
      (∀ E > 0, 0 ≤ Q E) →
      (∀ E > 0, Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) →
        Q E ≤ (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) →
      (∀ᵐ E ∂(volume.restrict (Ioi (0 : ℝ))),
        Summable (fun ℓ : ℕ => Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E))) ∧
      IntegrableOn (fun E => thermalWeight β E *
        (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) (Ioi 0) volume ∧
      IntegrableOn (fun E => thermalWeight β E * Q E) (Ioi 0) volume ∧
      (∫ E in Ioi (0 : ℝ), thermalWeight β E *
        (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (m ℓ E)) ^ 2) ≤
        (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2 ∧
      (∫ E in Ioi (0 : ℝ), thermalWeight β E * Q E) ≤
        (∑' ℓ : ℕ, Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (I_max ℓ)) ^ 2) ∧
    (huygensM.PosSemidef ∧
      (1 - huygensM).PosSemidef ∧
      Matrix.trace huygensM = 1 ∧
      star incidentVecZ ⬝ᵥ huygensM *ᵥ incidentVecZ = 4 ∧
      star incidentVecNegZ ⬝ᵥ huygensM *ᵥ incidentVecNegZ = 1 ∧
      isPassive robinOptF ∧
      exteriorLogDeriv 0 (1 / 2 : ℂ) = Complex.I / 2 ∧
      exteriorLogDeriv 1 (1 / 2 : ℂ) = -((4 : ℂ) / 5) + Complex.I / 10 ∧
      penetrability 0 (1 / 2 : ℝ) = 1 / 2 ∧
      penetrability 1 (1 / 2 : ℝ) = 1 / 10 ∧
      (let L : Matrix (Fin 2) (Fin 2) ℂ :=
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
       (1 : Matrix (Fin 2) (Fin 2) ℂ) - Sᴴ * S = huygensM)) := by
  refine ⟨fun _ hr0 hr1 _ hU => (operator_loewner_G_bound hr0 hr1 hU).2.2,
    (by intro ι _ _ r hr0 hr1 φ_ext R_in hRin; exact (nonspherical_push_through_and_diagonal hr0 hr1 hRin).2.2.2.2),
    fun hc₀ hr0 hr1 Lt rd rN h1 h2 => nonspherical_diagonal_resolvent_limit_and_bound hc₀ hr0 hr1 Lt rd rN h1 h2,
    fun _ hr0 hr1 _ Su t Rin ht hSu hT hL1 hL2 hRin =>
      ⟨(nonspherical_redheffer_trace_and_reverse_triangle hr0 hr1 Su t Rin ht hSu hT hL1 hL2 hRin).2.2.1,
       (nonspherical_redheffer_trace_and_reverse_triangle hr0 hr1 Su t Rin ht hSu hT hL1 hL2 hRin).2.2.2⟩,
    fun hH => transpose_isDissipative hH,
    sMatrix_transposition_diagonal_eq,
    fun hg hK₀ Im Imax h1 h2 h3 => (nonspherical_infinite_l_zero_loss hg hK₀ Im Imax h1 h2 h3).2,
    fun M hPSD hsum => coherent_monochromatic_infinite_cauchy_schwarz M hPSD hsum,
    fun hβ m Imax Q h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      coherent_infinite_l_thermal_minkowski_ae hβ m Imax Q h1 h2 h3 h4 h5 h6 h7 h8 h9,
    ?_⟩
  have hH := quantum_huygens_superabsorber_saturation
  have hE := exteriorLogDeriv_half_values
  exact ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, robinOptF_isPassive,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2, huygens_realized_by_exact_riccatiH1_H2_half⟩

section PowerLawStatement

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
variable {s α R : ℝ}

/-- Theorem 3.1 for s > 2, positive strength and radius and any natural angular
index. Assume the half-line Jost theorem and the bounded Fatou theorem. The input
is a RelativeCore on complex Hilbert spaces with a bounded trace. The kinetic
and mass forms control the squared energy norm, the closed channel is maximal
dissipative and the total relative bound is below one on the form domain,
including after any inner wall is imposed. The coupling may be defined only
on a dense core, with its Schur form extended by continuity. Operator contraction in
the upper half-plane allows mixing. A unit boundary vector with a trace lift
has the scalar law if invariant. A reducing projection gives invariance and
the full Poisson bound. At positive energies the matching identity holds for
supplied reflections of modulus at most one. Physical limits exist almost
everywhere. The drift above exponent six is a scaled difference limit. -/
theorem thm_3_1_power_law (hj : HalfLineJost) (hf : UpperFatou)
    (hs : 2 < s) (hα : 0 < α) (hR : 0 < R) (ℓ : ℕ)
    (A : RelativeCore V Q) (t : V →L[ℂ] Y) :
    Nonempty (OutgoingData s α ℓ) ∧
    ∀ D : OutgoingData s α ℓ, ∃ (P : PassiveForm V) (J : PowerJost s α ℓ),
      P.K = (fun z => (R : ℂ) • (A.T + A.U - A.C z)) ∧ P.M = (R : ℂ) • A.M ∧
      (∀ (z : ℂ) (u : V) (v : Y),
        (∀ w : V, ⟪w, (A.T + A.U - A.C z) u - z • A.M u⟫_ℂ = (R : ℂ) ^ 2 * ⟪t w, v⟫_ℂ) →
          P.Graph ((R : ℂ) • t) z ((R : ℂ) • t u) (-(R : ℂ) • (t u + (R : ℂ) • v))) ∧
      J.u = D.u ∧ J.v = D.v ∧ J.Decays ∧ J.Normalized ∧
      ScatteringLaw P ((R : ℂ) • t) J R := by
  refine ⟨outgoing_exists hj hs α ℓ, fun D => ?_⟩
  let J := D.solution hs hα
  have hd : J.Decays := fun z hz => ⟨(D.decay z hz).1, (D.decay z hz).2.1⟩
  have hn : J.Normalized := fun E hE => D.radiation E hE rfl
  refine ⟨(A.core.radialScale hR).effective, J, ?_, rfl, ?_, rfl, rfl, hd, hn,
    scattering_law _ _ hs hα hR J hd hn hf⟩
  · funext z
    exact (smul_sub (R : ℂ) (A.T + A.U) (A.C z)).symm
  · exact A.core.radial_graph_of_green t hR

end PowerLawStatement
end QuantumScattering

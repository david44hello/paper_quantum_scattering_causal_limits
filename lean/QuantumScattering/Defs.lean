-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Core Definitions for Universal Causal Limits on 3D Quantum Scattering

All definitions referenced by the formal statements of Theorems 2.1, 2.2, 3.1, 3.2, and 4.1
live in this single file so that statement comparison and verification share one canonical
trust surface.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder Nat

namespace QuantumScattering

/-! ### 1. Complex Matrix Hermitian Parts, Passivity, Contractivity, and Löwner Order -/

/-- Hermitian real part `Re(A) = (A + Aᴴ) / 2` of a complex matrix. -/
def matRe {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((2 : ℂ)⁻¹) • (A + Aᴴ)

/-- Hermitian imaginary part `Im(A) = (A - Aᴴ) / (2i)` of a complex matrix. -/
def matIm {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((2 * Complex.I : ℂ)⁻¹) • (A - Aᴴ)

/-- Matrix Löwner order `A ≤_L B`, defined as positive semidefiniteness of `B - A`. -/
def loewnerLE {ι : Type*} (A B : Matrix ι ι ℂ) : Prop :=
  (B - A).PosSemidef

/-- A Dirichlet-to-Neumann (DtN) operator `F` is passive iff `Im(F) ≥ 0`. -/
def isPassive {ι : Type*} (F : Matrix ι ι ℂ) : Prop :=
  (matIm F).PosSemidef

/-- A Hamiltonian `H` is dissipative (passive) iff `Im(H) ≤ 0`, i.e. `-Im(H) ≥ 0`. -/
def isDissipative {ι : Type*} (H : Matrix ι ι ℂ) : Prop :=
  (-matIm H).PosSemidef

/-- A complex matrix `R` is contractive (`‖R‖_op ≤ 1`) iff `I - Rᴴ R ≥ 0`. -/
def isContractive {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℂ) : Prop :=
  (1 - Rᴴ * R).PosSemidef

/-- A complex matrix `R` is strictly contractive (`‖R‖_op < 1`) iff `I - Rᴴ R > 0`. -/
def isStrictlyContractive {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℂ) : Prop :=
  (1 - Rᴴ * R).PosDef

/-! ### 2. Finite-Range Scattering Operators & Nonlinear Envelopes (Theorem 2.1) -/

/-- Effective entrance-channel Schur-complement Hamiltonian
`H_eff(E) = H_PP - H_PQ (H_QQ - E I)⁻¹ H_PQᴴ` obtained by eliminating the closed-channel
Hilbert space `ℋ_Q`. -/
def schurEffHamiltonian {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (H_PP : Matrix ι ι ℂ) (H_QQ : Matrix κ κ ℂ) (H_PQ : Matrix ι κ ℂ) (E : ℂ) :
    Matrix ι ι ℂ :=
  H_PP - H_PQ * (H_QQ - E • (1 : Matrix κ κ ℂ))⁻¹ * H_PQᴴ

/-- Finite-range operator-Herglotz function `H(E) = -(F(E) + L(E))⁻¹`. -/
def herglotzOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F L : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  -(F + L)⁻¹

/-- Resonant transition operator `T_res = U_φᴴ P^{1/2} H P^{1/2} U_φ`. -/
def resTMatrix {ι : Type*} [Fintype ι]
    (U_phi P_sqrt H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  U_phiᴴ * P_sqrt * H * P_sqrt * U_phi

/-- On-shell finite-range scattering matrix `S = (I + 2i T_res) S_HS`. -/
def finiteRangeS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_HS T_res : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 + (2 * Complex.I) • T_res) * S_HS

/-- Concave, non-decreasing nonlinear absorption envelope
`ψ(x) = 4 x (1 - x)` for `x ≤ 1/2` and `ψ(x) = 1` for `x > 1/2`. -/
def psiAbsorption (x : ℝ) : ℝ :=
  if x ≤ (1 : ℝ) / 2 then 4 * x * (1 - x) else 1

/-- Sharp concave chord upper bound for `½ (1 - Re s_{ℓm})` in terms of the hard-sphere
phase shift `δ` and causal weight `x = P_ℓ Im H_{ℓm,ℓm}`. -/
def phiTotalChord (δ x : ℝ) : ℝ :=
  (Real.sqrt (1 - min x 1) * |Real.sin δ| + Real.sqrt (min x 1) * |Real.cos δ|) ^ 2

/-- Non-decreasing concave envelope of the chord bound `Φ_tot(x; δ)` on `[0, 1]`. -/
def phiTotalChordEnvelope (δ x : ℝ) : ℝ :=
  if x ≤ (Real.cos δ) ^ 2 then phiTotalChord δ x else 1

/-! ### 3. Physical Scales, Thermal Weights, and Exact Universal Constants (Theorems 2.2 & 3.2) -/

/-- Normalized Poisson / Lorentzian kernel `(γ / π) / ((E - E₀)² + γ²)`. -/
def poissonKernel (E₀ γ E : ℝ) : ℝ :=
  (γ / Real.pi) / ((E - E₀) ^ 2 + γ ^ 2)

/-- Maxwell--Boltzmann exponential energy weight `β e^{-β E}`. -/
def thermalWeight (β E : ℝ) : ℝ :=
  β * Real.exp (-β * E)

/-- Thermal wavenumber `k_th = √(2 μ k_B T) / ℏ`. -/
def kThermal (ℏ μ kBT : ℝ) : ℝ :=
  Real.sqrt (2 * μ * kBT) / ℏ

/-- Mean relative speed `⟨v⟩_T = √(8 k_B T / (π μ))`. -/
def meanRelSpeed (μ kBT : ℝ) : ℝ :=
  Real.sqrt (8 * kBT / (Real.pi * μ))

/-- Unitarity thermal rate scale `K₀^unit(T) = (ℏ² / μ) √(2 π / (μ k_B T))`. -/
def K0Unit (ℏ μ kBT : ℝ) : ℝ :=
  (ℏ ^ 2 / μ) * Real.sqrt (2 * Real.pi / (μ * kBT))

/-- Optimal water-filling survival amplitude `s_ℓ^*(E) = min(1, phi / (2 β e^{-β E}))`. -/
def sStarInelastic (β E phi : ℝ) : ℝ :=
  min 1 (phi / (2 * thermalWeight β E))

/-- Pointwise water-filling dual integrand
`β e^{-β E} (1 - s*²) - phi (1 - s*)`. -/
def wfIntegrandInelastic (β E phi : ℝ) : ℝ :=
  thermalWeight β E * (1 - (sStarInelastic β E phi) ^ 2) - phi * (1 - sStarInelastic β E phi)

/-- Exact Nicholson positive-coefficient polynomial
`ĵ_ℓ(z)² + ŷ_ℓ(z)² = ∑_{m=0}^ℓ [(ℓ+m)! / (m!(ℓ-m)!)] [(2m)! / (m!(2z)^{2m})]`. -/
def nicholsonPoly (ℓ : ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (ℓ + 1),
    ((Nat.factorial (ℓ + m) : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (ℓ - m) : ℝ))) *
    ((Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) * (2 * z) ^ (2 * m)))

/-- Finite-range centrifugal penetrability `P_ℓ(z) = z / (ĵ_ℓ(z)² + ŷ_ℓ(z)²)`. -/
def penetrability (ℓ : ℕ) (z : ℝ) : ℝ :=
  z / nicholsonPoly ℓ z

/-- Exact `T → 0⁺` asymptotic prefactor for the `ℓ`-th partial wave in Theorem 2.2(4):
`g (2ℓ + 1) [8 π^{3/2} (2ℓ - 1) / ((2ℓ - 1)!!)²] ((ℓ + 1/2) / e)^{ℓ + 1/2}`. -/
def finiteRangeHighLConst (g : ℝ) (ℓ : ℕ) : ℝ :=
  g * (2 * (ℓ : ℝ) + 1) *
    (8 * Real.pi ^ ((3 : ℝ) / 2) * (2 * (ℓ : ℝ) - 1) / (((2 * ℓ - 1)‼ : ℝ) ^ 2)) *
    (((ℓ : ℝ) + (1 : ℝ) / 2) / Real.exp 1) ^ ((ℓ : ℝ) + (1 : ℝ) / 2)

/-- Exact finite-range `p`-wave (`ℓ = 1`, `g = 1`) universal `T → 0⁺` constant
`24 π^{3/2} (3 / (2 e))^{3/2} ≈ 54.781`. -/
def pWaveFRConst : ℝ :=
  24 * Real.pi ^ ((3 : ℝ) / 2) * (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2)

/-! ### 4. Power-Law Shifted Cayley--Schur, Carathéodory, and Chemistry Constants (Theorems 3.1 & 3.2) -/

/-- WKB-shifted interior Cayley--Schur reflection operator
`R_in(E; R₀) = (F + (s/4)I - i c₀ I)(F + (s/4)I + i c₀ I)⁻¹`. -/
def shiftedCayleyIn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℂ) (s c₀ : ℝ) : Matrix ι ι ℂ :=
  (F + ((s / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ((c₀ : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ)) *
  (F + ((s / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((c₀ : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ))⁻¹

/-- Scalar shifted exterior Cayley--Schur reflection
`ρ_{ext,ℓ} = ((L - s/4) - i c₀) / ((L - s/4) + i c₀)`. -/
def shiftedCayleyExtScalar (L : ℂ) (s c₀ : ℝ) : ℂ :=
  ((L - (s / 4 : ℝ)) - Complex.I * (c₀ : ℂ)) / ((L - (s / 4 : ℝ)) + Complex.I * (c₀ : ℂ))

/-- Scalar Carathéodory function `G = (1 + ρ_in ρ_ext) / (1 - ρ_in ρ_ext)`. -/
def caratheodoryScalar (ρ_in ρ_ext : ℂ) : ℂ :=
  (1 + ρ_in * ρ_ext) / (1 - ρ_in * ρ_ext)

/-- Scalar Fabry--Pérot scattering matrix `S = e^{iθ} (ρ_in - conj(ρ_ext)) / (1 - ρ_in ρ_ext)`. -/
def fabryPerotS (e_iθ ρ_in ρ_ext : ℂ) : ℂ :=
  e_iθ * ((ρ_in - starRingEnd ℂ ρ_ext) / (1 - ρ_in * ρ_ext))

/-- Complete short-range absorption (`ρ_in = 0`) universal scattering matrix `S^univ = -e^{iθ} conj(ρ_ext)`. -/
def univS (e_iθ ρ_ext : ℂ) : ℂ :=
  -e_iθ * starRingEnd ℂ ρ_ext

/-- General Weber--Schafheitlin exterior causal slope `α_ℓ^{(s,β)}` in units `(β_s, E_{β_s})`
(Theorem 3.2 Eq. (20)), with `p = (s - 2) / 2` and `ν = (2ℓ + 1) / (s - 2)`. -/
def alphaGeneral (s : ℝ) (ℓ : ℕ) : ℝ :=
  (2 * Real.pi / (s - 2) ^ (2 + 4 / (s - 2))) *
    (Real.Gamma (1 + 4 / (s - 2)) * Real.Gamma ((2 * (ℓ : ℝ) + 1) / (s - 2) - 2 / (s - 2))) /
    ((Real.Gamma (1 + 2 / (s - 2))) ^ 2 * Real.Gamma ((2 * (ℓ : ℝ) + 1) / (s - 2) + 1 + 2 / (s - 2)))

/-- General Idziaszek--Julienne--Gao threshold transmission coefficient `c_ℓ^{(s,β)}`
in units `(β_s, E_{β_s})` (Theorem 3.2 Eq. (21)). -/
def cGeneral (s : ℝ) (ℓ : ℕ) : ℝ :=
  (4 * Real.pi / (((2 * ℓ + 1)‼ : ℝ) * ((2 * ℓ - 1)‼ : ℝ))) *
    (s - 2) ^ (-2 * ((2 * (ℓ : ℝ) + 1) / (s - 2))) /
    (Real.Gamma ((2 * (ℓ : ℝ) + 1) / (s - 2)) * Real.Gamma (1 + (2 * (ℓ : ℝ) + 1) / (s - 2)))

/-- Exact closed-form van der Waals (`s = 6`) exterior causal slope `α_ℓ^{(6)} = 8 / ((2ℓ - 1)(2ℓ + 3))`. -/
def alphaVdw (ℓ : ℕ) : ℝ :=
  8 / ((2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3))

/-- Exact closed-form Langevin (`s = 4`) exterior causal slope `α_ℓ^{(4)} = 2π / ((2ℓ - 1)(2ℓ + 1)(2ℓ + 3))`. -/
def alphaLang (ℓ : ℕ) : ℝ :=
  2 * Real.pi / ((2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 3))

/-- Exact van der Waals `p`-wave threshold transmission constant `c_1^{(6)} = π / Γ(7/4)²`. -/
def c1Vdw : ℝ :=
  Real.pi / (Real.Gamma (7 / 4)) ^ 2

/-- Exact van der Waals `p`-wave (`ℓ = 1`, `g = 1`) universal `T → 0⁺` constant
`(15 π^{5/2} / (2 Γ(7/4)²)) (3 / (2 e))^{3/2} ≈ 63.671`. -/
def pWaveVdwConst : ℝ :=
  (15 * Real.pi ^ ((5 : ℝ) / 2) / (2 * (Real.Gamma (7 / 4)) ^ 2)) *
    (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2)

/-- Exact Langevin `p`-wave (`ℓ = 1`, `g = 1`) universal `T → 0⁺` constant
`40 √π (3 / (2 e))^{3/2} ≈ 29.062`. -/
def pWaveLangConst : ℝ :=
  40 * Real.sqrt Real.pi * (3 / (2 * Real.exp 1)) ^ ((3 : ℝ) / 2)

/-- Effective van der Waals `p`-wave causal radius ratio `R_{eff,1}^{vdW} / R_vdW = 5π / (16 Γ(7/4)²)`. -/
def reff1VdwFactor : ℝ :=
  5 * Real.pi / (16 * (Real.Gamma (7 / 4)) ^ 2)

/-- Effective Langevin `p`-wave causal radius ratio `R_{eff,1}^{(4)} / R_4 = 5 / (3π)`. -/
def reff1LangFactor : ℝ :=
  5 / (3 * Real.pi)

/-- Exact centrifugal barrier height `E_b^{(s)}(ℓ)` of `V_eff(r) = ℓ(ℓ+1)/r² - α/r^s`. -/
def centrifugalBarrier (s α : ℝ) (ℓ : ℕ) : ℝ :=
  ((s - 2) / 2) * (2 / s) ^ (s / (s - 2)) * α ^ (-2 / (s - 2)) *
    ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ^ (s / (s - 2))

/-- Classical Gorin capture rate for van der Waals (`s = 6`) interactions. -/
def K_Gorin (ℏ R_vdw μ τ : ℝ) : ℝ :=
  6 * Real.sqrt Real.pi * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (5 / 3) *
    (ℏ * R_vdw / μ) * τ ^ ((1 : ℝ) / 6)

/-- Classical Langevin capture rate `K_Lang = 2π ℏ R_4 / μ` for `s = 4` interactions. -/
def K_Langevin (ℏ R_4 μ : ℝ) : ℝ :=
  2 * Real.pi * (ℏ * R_4 / μ)

/-! ### 5. Non-Spherical Operator-Löwner, Redheffer, and Quantum Huygens Definitions (Theorem 4.1) -/

/-- Diagonal complex matrix with real diagonal entries `r : ι → ℝ`. -/
def diagReal {ι : Type*} [DecidableEq ι] (r : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (r i : ℂ))

/-- Diagonal complex matrix with entries `√(r i)`. -/
def diagSqrt {ι : Type*} [DecidableEq ι] (r : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ))

/-- Symmetrized strict contraction `W = R^{1/2} U R^{1/2}` (Theorem 4.1 Step 1). -/
def symmetrizedW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  diagSqrt r * U * diagSqrt r

/-- Symmetrized operator-Carathéodory matrix `G_sym = (I + W)(I - W)⁻¹`. -/
def symmetrizedG {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 + symmetrizedW r U) * (1 - symmetrizedW r U)⁻¹

/-- Redheffer star-product scattering matrix `S = S_univ + t_ext R_in (I - R_ext R_in)⁻¹ t_ext`. -/
def redhefferS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_univ t_ext R_ext R_in : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  S_univ + t_ext * R_in * (1 - R_ext * R_in)⁻¹ * t_ext

/-- Parity-breaking unit vector `û = (1/2, i√3/2)ᵀ` on `{Y_{00}, Y_{10}}` (Theorem 4.1(3)). -/
def huygensU : Fin 2 → ℂ :=
  ![((1 : ℂ) / 2), Complex.I * (Real.sqrt 3 : ℂ) / 2]

/-- Rank-1 quantum Huygens super-absorber matrix `M = û ûᴴ` on `{Y_{00}, Y_{10}}`. -/
def huygensM : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j => huygensU i * starRingEnd ℂ (huygensU j))

/-- Incident plane-wave amplitude vector along `+ẑ` on `{Y_{00}, Y_{10}}`: `(1, i√3)ᵀ`. -/
def incidentVecZ : Fin 2 → ℂ :=
  ![(1 : ℂ), Complex.I * (Real.sqrt 3 : ℂ)]

/-- Incident plane-wave amplitude vector along `-ẑ` on `{Y_{00}, Y_{10}}`: `(1, -i√3)ᵀ`. -/
def incidentVecNegZ : Fin 2 → ℂ :=
  ![(1 : ℂ), -Complex.I * (Real.sqrt 3 : ℂ)]

/-- Explicit constant passive rank-1-dissipation `2 × 2` Robin DtN matrix `F_opt`
realizing the Quantum Huygens super-absorber at `k₀ R = 0.5` (Section 5.2). -/
def robinOptF : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![Complex.I / 8, (Real.sqrt 3 : ℂ) * (2 - Complex.I) / 40],
    ![-(Real.sqrt 3 : ℂ) * (2 + Complex.I) / 40, (4 : ℂ) / 5 + 3 * Complex.I / 40]]

/-! ### 6. Exact Riccati--Bessel/Hankel Functions, Liouville--Green Riccati ODE, and Zero-Energy Bessel Solution -/

/-- Exact Bessel-polynomial coefficient `c(ℓ, k) = (ℓ + k)! / (k! (ℓ - k)!)` (for `k ≤ ℓ`, `0` if `k > ℓ`). -/
def besselPolyCoeff (ℓ k : ℕ) : ℝ :=
  if k ≤ ℓ then
    (Nat.factorial (ℓ + k) : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (ℓ - k) : ℝ))
  else 0

/-- Reversed Bessel polynomial `θ_ℓ(w) = ∑_{k=0}^ℓ c(ℓ, k) / (2 w)^k`. -/
def besselTheta (ℓ : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (ℓ + 1), ((besselPolyCoeff ℓ k : ℂ) / (2 * w) ^ k)

/-- Exact outgoing Riccati--Hankel function `ĥ_ℓ^{(1)}(z) = (-i)^{ℓ+1} e^{iz} θ_ℓ(-iz)`. -/
def riccatiH1 (ℓ : ℕ) (z : ℂ) : ℂ :=
  (-Complex.I) ^ (ℓ + 1) * Complex.exp (Complex.I * z) * besselTheta ℓ (-Complex.I * z)

/-- Exact incoming Riccati--Hankel function `ĥ_ℓ^{(2)}(z) = i^{ℓ+1} e^{-iz} θ_ℓ(iz)`. -/
def riccatiH2 (ℓ : ℕ) (z : ℂ) : ℂ :=
  (Complex.I) ^ (ℓ + 1) * Complex.exp (-Complex.I * z) * besselTheta ℓ (Complex.I * z)

/-- Exact Riccati--Bessel function of the first kind `ĵ_ℓ(z) = (ĥ_ℓ^{(1)}(z) + ĥ_ℓ^{(2)}(z)) / 2`. -/
def riccatiJ (ℓ : ℕ) (z : ℂ) : ℂ :=
  (riccatiH1 ℓ z + riccatiH2 ℓ z) / 2

/-- Exact Riccati--Neumann function `ŷ_ℓ(z) = (ĥ_ℓ^{(1)}(z) - ĥ_ℓ^{(2)}(z)) / (2i)`. -/
def riccatiY (ℓ : ℕ) (z : ℂ) : ℂ :=
  (riccatiH1 ℓ z - riccatiH2 ℓ z) / (2 * Complex.I)

/-- Exact algebraic derivative of `ĥ_ℓ^{(1)}(z)`: `((ℓ + 1)/z) ĥ_ℓ^{(1)}(z) - ĥ_{ℓ+1}^{(1)}(z)`. -/
def riccatiH1Deriv (ℓ : ℕ) (z : ℂ) : ℂ :=
  (((ℓ : ℂ) + 1) / z) * riccatiH1 ℓ z - riccatiH1 (ℓ + 1) z

/-- Exact algebraic derivative of `ĥ_ℓ^{(2)}(z)`: `((ℓ + 1)/z) ĥ_ℓ^{(2)}(z) - ĥ_{ℓ+1}^{(2)}(z)`. -/
def riccatiH2Deriv (ℓ : ℕ) (z : ℂ) : ℂ :=
  (((ℓ : ℂ) + 1) / z) * riccatiH2 ℓ z - riccatiH2 (ℓ + 1) z

/-- Exact algebraic derivative of `ĵ_ℓ(z)`. -/
def riccatiJDeriv (ℓ : ℕ) (z : ℂ) : ℂ :=
  (riccatiH1Deriv ℓ z + riccatiH2Deriv ℓ z) / 2

/-- Exact algebraic derivative of `ŷ_ℓ(z)`. -/
def riccatiYDeriv (ℓ : ℕ) (z : ℂ) : ℂ :=
  (riccatiH1Deriv ℓ z - riccatiH2Deriv ℓ z) / (2 * Complex.I)

/-- Exact exterior logarithmic derivative `L_ℓ(z) = z * ĥ_ℓ^{(1)'}(z) / ĥ_ℓ^{(1)}(z)`. -/
def exteriorLogDeriv (ℓ : ℕ) (z : ℂ) : ℂ :=
  z * riccatiH1Deriv ℓ z / riccatiH1 ℓ z

/-- Energy-independent WKB phase `Φ_s(r) = 2 √α / ((s - 2) r^{(s - 2) / 2})` for `-α / r^s` (`s > 2`). -/
def wkbPhase (s α r : ℝ) : ℝ :=
  2 * Real.sqrt α / ((s - 2) * r ^ ((s - 2) / 2))

/-- Local WKB wavenumber `q(r) = √α / r^{s / 2}`. -/
def wkbLocalK (s α r : ℝ) : ℝ :=
  Real.sqrt α / r ^ (s / 2)

/-- Nonsingular Liouville--Green Riccati RHS for `ρ̃'(r)` (Theorem 3.1 Step 5). -/
def riccatiRHS (s α : ℝ) (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ) (r : ℝ) : ℂ :=
  (Complex.I / 2) *
    (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16) / r ^ 2 : ℝ) : ℂ) - E) *
    ((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) *
    (Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ))) +
      2 * ρ r +
      (ρ r) ^ 2 * Complex.exp (2 * Complex.I * (wkbPhase s α r : ℂ)))

/-- Exact zero-energy decaying radial solution `u_ℓ(ρ; 0) = √ρ J_ν((p ρ^p)⁻¹)` of
`-u'' + (ℓ(ℓ+1)/ρ² - 1/ρ^s) u = 0` on `(0, ∞)` (with `p = (s - 2)/2`, `ν = (2ℓ + 1)/(s - 2)`),
defined directly via Mathlib's `Complex.besselJ`. -/
def zeroEnergyBesselSol (s : ℝ) (ℓ : ℕ) (ρ : ℝ) : ℝ :=
  Real.sqrt ρ *
    (Complex.besselJ (((2 * (ℓ : ℝ) + 1) / (s - 2) : ℝ) : ℂ)
      ((((s - 2) / 2 * ρ ^ ((s - 2) / 2))⁻¹ : ℝ) : ℂ)).re

end QuantumScattering

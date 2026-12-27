-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Analysis.Complex.LocallyUniformLimit

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

-- Earlier portions retain the terms stated in NOTICE. The power-law definitions are grouped for comparison.
/-!
# Theorem 3.1 of the paper, version 2

A self-contained statement using the energy-space forms, radial ordinary
differential equation, and explicit Jost and Fatou inputs. The compared theorem
is at the end. The positive-axis assertions distinguish pointwise scattering
with prescribed data from almost-everywhere boundary limits.
-/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory Asymptotics
open scoped InnerProductSpace ComplexConjugate Topology
open Complex (I)
namespace QuantumScattering

/-! ## Exterior waves, flux and the two background results -/

/-- Normalized Poisson / Lorentzian kernel `(γ / π) / ((E - E₀)² + γ²)`. -/
def poissonKernel (E₀ γ E : ℝ) : ℝ :=
  (γ / Real.pi) / ((E - E₀) ^ 2 + γ ^ 2)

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

/-- Energy-independent WKB phase `Φ_s(r) = 2 √α / ((s - 2) r^{(s - 2) / 2})` for `-α / r^s` (`s > 2`). -/
def wkbPhase (s α r : ℝ) : ℝ :=
  2 * Real.sqrt α / ((s - 2) * r ^ ((s - 2) / 2))

/-- Local WKB wavenumber `q(r) = √α / r^{s / 2}`. -/
def wkbLocalK (s α r : ℝ) : ℝ :=
  Real.sqrt α / r ^ (s / 2)

/-- Outward current of a radial solution with derivative `v`. -/
def radialCurrent (u v : ℝ → ℂ) (r : ℝ) : ℝ := (conj (u r) * v r).im

/-- Exterior Jost data with energy first and radius second. The positive real
axis is included in the radial equation and outgoing conditions. -/
structure PowerJost (s α : ℝ) (ℓ : ℕ) where
  u : ℂ → ℝ → ℂ
  v : ℂ → ℝ → ℂ
  hu : ∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
    ∀ r > 0, HasDerivAt (u z) (v z r) r
  hv : ∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
    ∀ r > 0, HasDerivAt (v z)
      (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - α / r ^ s : ℝ) : ℂ) - z) * u z r) r
  outgoing : ∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
    (0 < z.im ∧ Tendsto (radialCurrent (u z) (v z)) atTop (𝓝 0) ∧
      ∀ r : ℝ, ∃ x > r, u z x ≠ 0) ∨
    (z.im = 0 ∧ ∃ k : ℝ, 0 < k ∧ Tendsto (radialCurrent (u z) (v z)) atTop (𝓝 k))
  u_hol : ∀ R > 0, DifferentiableOn ℂ (fun z => u z R) {z : ℂ | 0 < z.im}
  v_hol : ∀ R > 0, DifferentiableOn ℂ (fun z => v z R) {z : ℂ | 0 < z.im}
  u_cont : ∀ R > 0, ContinuousOn (fun z => u z R) {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}
  v_cont : ∀ R > 0, ContinuousOn (fun z => v z R) {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}
  /-- High-energy limit on the imaginary axis, derived by comparing the two currents. -/
  high : ∀ R > 0, Tendsto (fun γ : ℝ =>
      (v ((γ : ℂ) * I) R / u ((γ : ℂ) * I) R) / (Real.sqrt γ : ℂ))
    atTop (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 + I)))

namespace PowerJost

/-- The unit outgoing wave in the normalization of the paper. -/
def planeWave (ℓ : ℕ) (k r : ℝ) : ℂ :=
  (-I) ^ (ℓ + 1) * Complex.exp (((k * r : ℝ) : ℂ) * I)

end PowerJost

/-- Classical outgoing solution and its radial derivative on every half-line
with positive left endpoint. There is no assumption at radius zero. -/
structure OutgoingData (s α : ℝ) (ℓ : ℕ) where
  u : ℂ → ℝ → ℂ
  v : ℂ → ℝ → ℂ
  hu : ∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
    ∀ r > 0, HasDerivAt (u z) (v z r) r
  hv : ∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
    ∀ r > 0, HasDerivAt (v z)
      (((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - α / r ^ s : ℝ) : ℂ) - z) * u z r) r
  decay : ∀ z : ℂ, 0 < z.im →
    Tendsto (u z) atTop (𝓝 0) ∧ Tendsto (v z) atTop (𝓝 0) ∧
      ∀ r : ℝ, ∃ x > r, u z x ≠ 0
  radiation : ∀ z : ℂ, 0 < z.re → z.im = 0 →
    let k := Real.sqrt z.re
    Tendsto (fun r => u z r - PowerJost.planeWave ℓ k r) atTop (𝓝 0) ∧
    Tendsto (fun r => v z r - I * (k : ℂ) * PowerJost.planeWave ℓ k r) atTop (𝓝 0)
  u_hol : ∀ R > 0, DifferentiableOn ℂ (fun z => u z R) {z : ℂ | 0 < z.im}
  v_hol : ∀ R > 0, DifferentiableOn ℂ (fun z => v z R) {z : ℂ | 0 < z.im}
  u_cont : ∀ R > 0, ContinuousOn (fun z => u z R) {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}
  v_cont : ∀ R > 0, ContinuousOn (fun z => v z R) {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}

/-- The standard scalar outgoing family for an arbitrary continuous real
potential integrable on every tail. No behavior at the singular end is specified. -/
def HalfLineJost : Prop :=
  ∀ V : ℝ → ℝ, ContinuousOn V (Ioi 0) → (∀ R > 0, IntegrableOn V (Ioi R) volume) →
  ∀ ℓ : ℕ, ∃ u v : ℂ → ℝ → ℂ,
    (∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
      ∀ r > 0, HasDerivAt (u z) (v z r) r) ∧
    (∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
      ∀ r > 0, HasDerivAt (v z) (((V r : ℂ) - z) * u z r) r) ∧
    (∀ z : ℂ, 0 < z.im →
      Tendsto (u z) atTop (𝓝 0) ∧ Tendsto (v z) atTop (𝓝 0) ∧
        ∀ r : ℝ, ∃ x > r, u z x ≠ 0) ∧
    (∀ z : ℂ, 0 < z.re → z.im = 0 →
      let k := Real.sqrt z.re
      Tendsto (fun r => u z r - PowerJost.planeWave ℓ k r) atTop (𝓝 0) ∧
      Tendsto (fun r => v z r - I * (k : ℂ) * PowerJost.planeWave ℓ k r) atTop (𝓝 0)) ∧
    (∀ R > 0, DifferentiableOn ℂ (fun z => u z R) {z : ℂ | 0 < z.im}) ∧
    (∀ R > 0, DifferentiableOn ℂ (fun z => v z R) {z : ℂ | 0 < z.im}) ∧
    (∀ R > 0, ContinuousOn (fun z => u z R) {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}) ∧
    (∀ R > 0, ContinuousOn (fun z => v z R) {z : ℂ | 0 < z.re ∧ 0 ≤ z.im})

def VerticalLimit (H : ℂ → ℂ) (E : ℝ) (a : ℂ) : Prop :=
  Tendsto (fun η : ℝ => H ((E : ℂ) + (η : ℂ) * I)) (𝓝[>] 0) (𝓝 a)

/-- The classical Fatou theorem in its unit-bounded upper-half-plane form, restricted
to the vertical approach on positive real energies. An explicit outside input. -/
def UpperFatou : Prop :=
  ∀ H : ℂ → ℂ, DifferentiableOn ℂ H {z : ℂ | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ 1) →
    ∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∃ a, VerticalLimit H E a

/-! ## Interior form and the radial boundary graph -/

/-- The entrance form is the sum of a real nonnegative kinetic form and a
dissipative perturbation. The coupling is linear on a dense subspace. Its Schur pairing
extends to the form space. A hard wall restricts the domain and the strict
bound is imposed on the remaining interaction. -/
structure RelativeCore (V Q : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  T : V →L[ℂ] V
  U : V →L[ℂ] V
  M : V →L[ℂ] V
  domain : Submodule ℂ V
  dense : Dense (domain : Set V)
  B : domain →ₗ[ℂ] Q
  G : Submodule ℂ (Q × Q)
  C : ℂ → V →L[ℂ] V
  kinetic : ∀ x, (⟪x, T x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪x, T x⟫_ℂ).re
  mass : ∀ x, (⟪x, M x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪x, M x⟫_ℂ).re
  energy : ∀ x, ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re + (⟪x, M x⟫_ℂ).re
  dissipative : ∀ x, (⟪x, U x⟫_ℂ).im ≤ 0
  closed : ∀ x y, (x, y) ∈ G → (⟪x, y⟫_ℂ).im ≤ 0
  maximal : ∀ z : ℂ, 0 < z.im → ∀ f : Q, ∃ x, (x, f + z • x) ∈ G
  schur : ∀ z : ℂ, 0 < z.im → ∀ (x y : domain) (q : Q), (q, B y + z • q) ∈ G →
    ⟪(x : V), C z (y : V)⟫_ℂ = ⟪B x, q⟫_ℂ
  relative : ∀ z : ℂ, 0 < z.im → ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧
    ∀ x, |(⟪x, U x⟫_ℂ).re| + |(⟪x, C z x⟫_ℂ).re| ≤
      a * (⟪x, T x⟫_ℂ).re + b * (⟪x, M x⟫_ℂ).re

/-- Form hypotheses before solving the interior problem. The mass form represents
the bulk squared norm. The real lower bound allows a multiple of this mass to be
added to the kinetic and interaction energy, with constants depending on z. -/
structure PassiveForm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  K : ℂ → V →L[ℂ] V
  M : V →L[ℂ] V
  mass : ∀ x, (⟪x, M x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪x, M x⟫_ℂ).re
  analytic : DifferentiableOn ℂ K {z : ℂ | 0 < z.im}
  passive : ∀ z : ℂ, 0 < z.im → ∀ x, (⟪x, K z x⟫_ℂ).im ≤ 0
  lower : ∀ z : ℂ, 0 < z.im → ∃ δ g : ℝ, 0 < δ ∧
    ∀ x, δ * ‖x‖ ^ 2 ≤ (⟪x, K z x⟫_ℂ).re + g * (⟪x, M x⟫_ℂ).re

namespace PassiveForm

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
variable (P : PassiveForm V) (t : V →L[ℂ] Y)

def A (z : ℂ) := P.K z - z • P.M

/-- The weak radial Dirichlet-to-Neumann graph, with the surface factor absorbed
in the trace. In particular, ψ need only exist for φ in the graph domain. -/
def Graph (z : ℂ) (φ ψ : Y) : Prop :=
  ∃ u : V, t u = φ ∧ P.A z u = -t.adjoint (φ + ψ)

/-- Shifted Robin pencil. The shift b in the form is s/4 - 1 for the power law. -/
def robin (b c : ℝ) (z : ℂ) :=
  P.A z - ((b : ℂ) + I * c) • (t.adjoint.comp t)

/-- Interior reflection on the entire boundary Hilbert space. -/
def reflect (s c : ℝ) (z : ℂ) : Y →L[ℂ] Y :=
  1 + (2 * I * (c : ℂ)) • t.comp ((Ring.inverse (P.robin t (s / 4 - 1) c z)).comp t.adjoint)

/-- For a unit boundary vector in an invariant channel the diagonal pairing is the scalar response. -/
def mode (e : Y) (s c : ℝ) (z : ℂ) : ℂ := ⟪e, P.reflect t s c z e⟫_ℂ

def Invariant (e : Y) (s c : ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.im → P.reflect t s c z e = P.mode t e s c z • e

def dirichlet (e : Y) (s c : ℝ) (z : ℂ) : ℂ :=
  (2 * I * c) / (1 - P.mode t e s c z) - ((s / 4 : ℝ) : ℂ) - I * c

/-- An interior orthogonal projection reduces the two forms and induces the
projection onto the line spanned by `e` on boundary traces. -/
def Reduces (e : Y) : Prop :=
  ∃ S : V →L[ℂ] V, IsStarProjection S ∧ t.comp S = (ℂ ∙ e).starProjection.comp t ∧
    (∀ z : ℂ, 0 < z.im → Commute (P.K z) S) ∧ Commute P.M S

end PassiveForm

/-! ## Finite-radius scattering and the scalar integral -/

/-- The physical and complete-absorption coefficients solve their respective
boundary equations uniquely. The unit-phase norm gives the absorption used
in the scalar boundary sum rule. -/
def PowerMatching (s c R : ℝ) (u v η : ℂ) : Prop :=
  let L := (R : ℂ) * v / u
  let e := shiftedCayleyExtScalar L s c
  let SHA := -conj u / u
  let phase := SHA * ((1 - e) / (1 - conj e))
  let w (X : ℂ) := conj u + X * u
  let ψ (X : ℂ) := -(R : ℂ) * (conj v + X * v)
  let matchesAt (z X : ℂ) :=
    z * (ψ X + (s / 4 : ℝ) * w X + Complex.I * c * w X) =
      ψ X + (s / 4 : ℝ) * w X - Complex.I * c * w X
  let S := fabryPerotS phase η e
  let S_univ := univS phase e
  let r := ‖e‖
  let T := 1 - r ^ 2
  let a := 1 - ‖S‖ ^ 2
  let G := caratheodoryScalar η e
  ‖e‖ < 1 ∧ 1 - e ≠ 0 ∧ 1 - conj e ≠ 0 ∧ 1 - η * e ≠ 0 ∧
  ‖SHA‖ = 1 ∧ (∀ X : ℂ, w X = 0 ↔ X = SHA) ∧ ‖phase‖ = 1 ∧
  matchesAt η S ∧ (∃! X, matchesAt η X) ∧
  matchesAt 0 S_univ ∧ (∃! X, matchesAt 0 X) ∧
  S_univ = fabryPerotS phase 0 e ∧
  (η = 0 → S = S_univ) ∧ (η = 1 → S = SHA) ∧
  (e = 0 → S = SHA * η ∧ S_univ = 0) ∧
  ‖S‖ = ‖fabryPerotS 1 η e‖ ∧ ‖S_univ‖ = r ∧
  0 < T ∧ 0 < G.re ∧ G.re ≤ (1 + r) / (1 - r) ∧
  1 - ‖S_univ‖ ^ 2 = T ∧
  0 ≤ a ∧ a ≤ 1 ∧
  (1 - ‖S‖ ^ 2) + ‖S - S_univ‖ ^ 2 = T * G.re ∧
  (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) ≤ G.re ∧
  (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) =
    (1 - r) / (1 + r) + (2 * r / T) * (1 - Real.sqrt (1 - a)) ∧
  (G.re = (1 + r ^ 2 - 2 * r * Real.sqrt (1 - a)) / (1 - r ^ 2) ↔
    (η * e).im = 0 ∧ (η * e).re ≤ r ^ 2)

/-- The finite-radius Carathéodory law and nonlinear Poisson bound for interior
reflection `H` with boundary data `Hb`. The absorption uses unit phase since the
hard-sphere phase drops out of its norm. -/
def PowerBoundaryLaw (s c₀ : ℝ) (L H : ℂ → ℂ) (Hb : ℝ → ℂ) : Prop :=
  let e (z : ℂ) := shiftedCayleyExtScalar (L z) s c₀
  let G (z : ℂ) := caratheodoryScalar (H z) (e z)
  let r (z : ℂ) := ‖e z‖
  let a (E : ℝ) := 1 - ‖fabryPerotS 1 (Hb E) (e E)‖ ^ 2
  let f (E : ℝ) := (1 - r E) / (1 + r E) +
    (2 * r E / (1 - r E ^ 2)) * (1 - Real.sqrt (1 - a E))
  DifferentiableOn ℂ e {z : ℂ | 0 < z.im} ∧
  (∀ z : ℂ, 0 < z.im → r z < 1) ∧
  DifferentiableOn ℂ G {z : ℂ | 0 < z.im} ∧
  (∀ z : ℂ, 0 < z.im → 0 < (G z).re ∧ (G z).re ≤ (1 + r z) / (1 - r z)) ∧
  Tendsto (fun γ : ℝ => (G ((γ : ℂ) * Complex.I)).re / γ) atTop (𝓝 0) ∧
  (∃ μ : Measure ℝ,
    Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ ∧
    (∀ E₀ γ : ℝ, 0 < γ →
      (G ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).re =
        (1 / Real.pi) * ∫ ω : ℝ, (γ / (γ ^ 2 + (E₀ - ω) ^ 2)) ∂μ) ∧
    μ.restrict (Ioi (0 : ℝ)) ≪ volume.restrict (Ioi (0 : ℝ))) ∧
  (∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖Hb E‖ ≤ 1) ∧
  ∀ E₀ γ : ℝ, 0 < γ →
    IntegrableOn (fun E => poissonKernel E₀ γ E * f E) (Ioi (0 : ℝ)) volume ∧
    (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * f E) ≤
      (1 + r ((E₀ : ℂ) + (γ : ℂ) * Complex.I)) / (1 - r ((E₀ : ℂ) + (γ : ℂ) * Complex.I))

/-! ## Radial coefficients and scaled convergence rates -/

/-- Exterior reflection at radius `r` with logarithmic derivative `r v / u`. -/
def powerExterior (s α : ℝ) (u v : ℝ → ℂ) (r : ℝ) : ℂ :=
  shiftedCayleyExtScalar ((r : ℂ) * v r / u r) s (r * wkbLocalK s α r)

/-- The WKB amplitude coordinate. -/
def wkbY (s α : ℝ) (u : ℝ → ℂ) (r : ℝ) : ℂ :=
  (Real.sqrt (wkbLocalK s α r) : ℂ) * u r

/-- The WKB momentum coordinate with the amplitude derivative removed. -/
def wkbP (s α : ℝ) (u v : ℝ → ℂ) (r : ℝ) : ℂ :=
  (v r - ((s / (4 * r) : ℝ) : ℂ) * u r) / (Real.sqrt (wkbLocalK s α r) : ℂ)

/-- The coefficient of the wave with phase `-Φ`. -/
def wkbMinusCoeff (s α : ℝ) (u v : ℝ → ℂ) (r : ℝ) : ℂ :=
  Complex.exp (I * (wkbPhase s α r : ℂ)) * (wkbY s α u r - I * wkbP s α u v r) / 2

/-- The coefficient of the wave with phase `+Φ`. -/
def wkbPlusCoeff (s α : ℝ) (u v : ℝ → ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-(I * (wkbPhase s α r : ℂ))) * (wkbY s α u r + I * wkbP s α u v r) / 2

/-- The energy-independent WKB wave with phase `-Φ`. -/
def wkbMinusWave (s α r : ℝ) : ℂ :=
  (Real.sqrt (wkbLocalK s α r) : ℂ)⁻¹ * Complex.exp (-(I * (wkbPhase s α r : ℂ)))

/-- The energy-independent WKB wave with phase `+Φ`. -/
def wkbPlusWave (s α r : ℝ) : ℂ :=
  (Real.sqrt (wkbLocalK s α r) : ℂ)⁻¹ * Complex.exp (I * (wkbPhase s α r : ℂ))

/-- The modulus bounds and leading drift in Theorem 3.1(4), with
`β_s = α^(1/(s-2))` and `Eβ = 1/β_s²` in units `ℏ = 2μ = 1`. -/
def WeylRates (s α : ℝ) (E : ℂ) (ρ : ℝ → ℂ) (ρ₀ : ℂ) : Prop :=
  let β_s : ℝ := α ^ (1 / (s - 2))
  let Eβ : ℝ := 1 / β_s ^ 2
  ((fun r => ‖ρ r‖ - ‖ρ₀‖) =O[𝓝[>] 0] fun r => (r / β_s) ^ (min (s - 2) (s / 2 + 1))) ∧
  ((E.im = 0 ∨ s ≤ 6) →
    (fun r => ‖ρ r‖ - ‖ρ₀‖) =O[𝓝[>] 0] fun r => (r / β_s) ^ (s - 2)) ∧
  (6 < s →
    Tendsto (fun r => (‖ρ r‖ - ‖ρ₀‖) / (r / β_s) ^ (s / 2 + 1)) (𝓝[>] 0)
      (𝓝 (‖ρ₀‖ * 2 / (s + 2) * (E.im / Eβ))))

namespace PowerJost
variable {s α : ℝ} {ℓ : ℕ} (J : PowerJost s α ℓ)

/-- Scaled logarithmic derivative at the matching radius. -/
def L (R : ℝ) (z : ℂ) : ℂ := (R : ℂ) * J.v z R / J.u z R

/-- The positive Cayley scale at a given matching radius. -/
def scale (s α R : ℝ) := R * wkbLocalK s α R

def ext (R : ℝ) (z : ℂ) := powerExterior s α (J.u z) (J.v z) R

/-- The phase is fixed by the very same incoming and outgoing waves used at R. -/
def scattering (R E : ℝ) (a : ℂ) : ℂ :=
  let e := J.ext R E
  let u := J.u E R
  fabryPerotS ((-conj u / u) * ((1 - e) / (1 - conj e))) a e

def absorptionCost (R E : ℝ) (a : ℂ) : ℝ :=
  let r := ‖J.ext R E‖
  let loss := 1 - ‖J.scattering R E a‖ ^ 2
  (1 - r) / (1 + r) + 2 * r / (1 - r ^ 2) * (1 - Real.sqrt (1 - loss))

def CausalBound (R : ℝ) (B : ℝ → ℂ) : Prop :=
  ∀ E₀ γ : ℝ, 0 < γ →
    let f := fun E => poissonKernel E₀ γ E * J.absorptionCost R E (B E)
    let r := ‖J.ext R ((E₀ : ℂ) + (γ : ℂ) * I)‖
    IntegrableOn f (Ioi (0 : ℝ)) volume ∧
      (∫ E in Ioi (0 : ℝ), f E) ≤ (1 + r) / (1 - r)

def ScalarLaw (R : ℝ) (H : ℂ → ℂ) : Prop :=
  (∀ E : ℝ, 0 < E → ∀ a : ℂ, ‖a‖ ≤ 1 →
    PowerMatching s (scale s α R) R (J.u E R) (J.v E R) a) ∧
  ∃ B : ℝ → ℂ, (∀ E, ‖B E‖ ≤ 1) ∧ (∀ E a, VerticalLimit H E a → B E = a) ∧
    (∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)), VerticalLimit H E (B E)) ∧
    PowerBoundaryLaw s (scale s α R) (J.L R) H B ∧ J.CausalBound R B

/-- The full numerator in the scattering identity divided by the transmission. -/
def scatteringCost (R E : ℝ) (a : ℂ) : ℝ :=
  let S := J.scattering R E a
  let S_univ := J.scattering R E 0
  (1 - ‖S‖ ^ 2 + ‖S - S_univ‖ ^ 2) / (1 - ‖J.ext R E‖ ^ 2)

/-- The boundary formula wherever the interior limit exists at positive energy,
and both full Poisson inequalities for any real center and positive width. -/
def FullBudget (R : ℝ) (H : ℂ → ℂ) (B : ℝ → ℂ) : Prop :=
  let G (z : ℂ) := caratheodoryScalar (H z) (J.ext R z)
  (∀ E : ℝ, 0 < E → VerticalLimit H E (B E) →
    VerticalLimit G E (caratheodoryScalar (B E) (J.ext R E))) ∧
  ∀ E₀ γ : ℝ, 0 < γ →
    let f := fun E => poissonKernel E₀ γ E * J.scatteringCost R E (B E)
    let z := (E₀ : ℂ) + (γ : ℂ) * I
    let r := ‖J.ext R z‖
    IntegrableOn f (Ioi (0 : ℝ)) volume ∧
      (∫ E in Ioi (0 : ℝ), f E) ≤ (G z).re ∧ (G z).re ≤ (1 + r) / (1 - r)

/-- The radial equation is used on the open upper half-plane and the positive real axis. -/
def energy (z : ℂ) : Prop := 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)

/-- The reflection with its energy-independent phase removed. -/
def phased (r : ℝ) (z : ℂ) :=
  Complex.exp (-(2 * I * (wkbPhase s α r : ℂ))) * powerExterior s α (J.u z) (J.v z) r

def limitReflection (z : ℂ) := limUnder (𝓝[>] (0 : ℝ)) (fun r => J.phased r z)

def minus (z : ℂ) := limUnder (𝓝[>] 0) (wkbMinusCoeff s α (J.u z) (J.v z))
def plus (z : ℂ) := limUnder (𝓝[>] 0) (wkbPlusCoeff s α (J.u z) (J.v z))

/-- All quantities in this limit are evaluated on the same exterior solution.
The flux inequality is uniform down to zero and covers positive real energies as well. -/
def LimitLaw (z : ℂ) : Prop :=
  let cm := J.minus z
  let cp := J.plus z
  let ρ := J.limitReflection z
  Tendsto (fun r => J.phased r z) (𝓝[>] 0) (𝓝 ρ) ∧
  Tendsto (wkbMinusCoeff s α (J.u z) (J.v z)) (𝓝[>] 0) (𝓝 cm) ∧
  Tendsto (wkbPlusCoeff s α (J.u z) (J.v z)) (𝓝[>] 0) (𝓝 cp) ∧
  cm ≠ 0 ∧ 0 < ‖cm‖ ^ 2 - ‖cp‖ ^ 2 ∧ ρ = -(cp / cm) ∧ ‖ρ‖ < 1 ∧
  WeylRates s α z (powerExterior s α (J.u z) (J.v z)) ρ

/-- The decaying branch in the open half-plane. -/
def Decays : Prop := ∀ z : ℂ, 0 < z.im →
  Tendsto (J.u z) atTop (𝓝 0) ∧ Tendsto (J.v z) atTop (𝓝 0)

/-- The leading outgoing asymptotics for positive real energy in the partial-wave convention. -/
def Normalized : Prop := ∀ E : ℝ, 0 < E →
  let k := Real.sqrt E
  Tendsto (fun r => J.u E r - planeWave ℓ k r) atTop (𝓝 0) ∧
  Tendsto (fun r => J.v E r - I * (k : ℂ) * planeWave ℓ k r) atTop (𝓝 0)

/-- Physical incoming plus reflected wave, also applied to the derivative. -/
def incident (X : ℂ) (u : ℝ → ℂ) (r : ℝ) := conj (u r) + X * u r

/-- Unity short-range loss means that no outgoing wave emerges at the origin. -/
def NoReturn (E : ℝ) (X : ℂ) : Prop :=
  Tendsto (wkbMinusCoeff s α (incident X (J.u E)) (incident X (J.v E))) (𝓝[>] 0) (𝓝 0)

/-- The exact unit-loss probability, with flux fixed by the outgoing normalization. -/
def TransmissionLaw (E : ℝ) : Prop :=
  (∃! X, J.NoReturn E X) ∧
  (∀ X, J.NoReturn E X →
    1 - ‖X‖ ^ 2 = 1 - ‖J.limitReflection E‖ ^ 2) ∧
  1 - ‖J.limitReflection E‖ ^ 2 = Real.sqrt E / ‖J.minus E‖ ^ 2 ∧
  0 < 1 - ‖J.limitReflection E‖ ^ 2 ∧ 1 - ‖J.limitReflection E‖ ^ 2 ≤ 1

/-- The full phase-limit statement for one fixed exterior. -/
def UniversalLaw : Prop :=
  TendstoLocallyUniformlyOn J.phased J.limitReflection (𝓝[>] 0) {z : ℂ | 0 < z.im} ∧
  DifferentiableOn ℂ J.limitReflection {z : ℂ | 0 < z.im} ∧
  (∀ z, energy z → J.LimitLaw z ∧
    (fun r => J.u z r - (J.minus z * wkbMinusWave s α r + J.plus z * wkbPlusWave s α r))
      =o[𝓝[>] 0] fun r : ℝ => r ^ (s / 4)) ∧
  (∀ K : PowerJost s α ℓ, K.Decays → ∀ z, energy z →
    J.limitReflection z = K.limitReflection z) ∧
  ∀ E : ℝ, 0 < E → J.TransmissionLaw E

end PowerJost

/-! ## Combined conclusions -/
open PowerJost
variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
variable {s α R : ℝ} {ℓ : ℕ}

/-- The full boundary operator, including all non-spherical couplings. The graph
equalities in both directions express exactly the shifted Cayley transform. -/
def InteriorLaw (P : PassiveForm V) (t : V →L[ℂ] Y) (s c : ℝ) : Prop :=
  let U := P.reflect t s c
  DifferentiableOn ℂ U {z : ℂ | 0 < z.im} ∧
  ∀ z : ℂ, 0 < z.im → ‖U z‖ ≤ 1 ∧
    (∀ φ ψ, P.Graph t z φ ψ → 0 ≤ (⟪φ, ψ⟫_ℂ).im ∧
      U z (ψ + ((s / 4 : ℝ) : ℂ) • φ + (I * c) • φ) =
        ψ + ((s / 4 : ℝ) : ℂ) • φ - (I * c) • φ) ∧
    ∀ y, ∃ φ ψ, P.Graph t z φ ψ ∧
      y = ψ + ((s / 4 : ℝ) : ℂ) • φ + (I * c) • φ ∧
      U z y = ψ + ((s / 4 : ℝ) : ℂ) • φ - (I * c) • φ

/-- The scalar case for each invariant angular mode in the range of the trace.
The radius is any positive real number. The same reflection enters the interior Cayley formula,
the Fabry–Pérot identity, and the nonlinear integral. -/
def ChannelLaw (P : PassiveForm V) (t : V →L[ℂ] Y) (J : PowerJost s α ℓ) (R : ℝ) : Prop :=
  let c := scale s α R
  ∀ e : Y, ‖e‖ = 1 → (∃ x, t x = e) → P.Invariant t e s c →
    let F := P.dirichlet t e s c
    let H := P.mode t e s c
    let H' := fun z => Complex.exp (2 * I * (wkbPhase s α R : ℂ)) * H z
    DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
    (∀ z : ℂ, 0 < z.im → P.Graph t z e (F z • e) ∧ 0 ≤ (F z).im ∧
      H z = (F z + ((s / 4 : ℝ) : ℂ) - I * c) / (F z + ((s / 4 : ℝ) : ℂ) + I * c)) ∧
    DifferentiableOn ℂ H' {z : ℂ | 0 < z.im} ∧
    (∀ z : ℂ, 0 < z.im → ‖H' z‖ ≤ 1) ∧
    (∀ z : ℂ, 0 < z.im → H' z * J.phased R z = H z * J.ext R z) ∧ J.ScalarLaw R H

/-- All parts of the finite-radius result, with the limit law for the same J. -/
def PowerLaw (P : PassiveForm V) (t : V →L[ℂ] Y) (J : PowerJost s α ℓ) (R : ℝ) : Prop :=
  0 < scale s α R ∧ scale s α R = Real.sqrt α * R ^ (1 - s / 2) ∧
  InteriorLaw P t s (scale s α R) ∧
  (∀ z, energy z → 0 < (J.L R z).im ∧ ‖J.ext R z‖ < 1) ∧
  ChannelLaw P t J R ∧ J.UniversalLaw

/-- The exact operator law, its scalar consequences, and the exterior limit.
A reducing projection is a symmetry of the input forms and the trace. -/
def ScatteringLaw (P : PassiveForm V) (t : V →L[ℂ] Y) (J : PowerJost s α ℓ) (R : ℝ) : Prop :=
  PowerLaw P t J R ∧
  ContinuousOn J.limitReflection {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} ∧
  (∀ E : ℝ, 0 < E → ∃ S, Tendsto (fun r => J.scattering r E 0) (𝓝[>] 0) (𝓝 S) ∧
    J.NoReturn E S ∧ 1 - ‖S‖ ^ 2 = 1 - ‖J.limitReflection E‖ ^ 2) ∧
  ∀ e : Y, ‖e‖ = 1 → (∃ x, t x = e) → P.Reduces t e →
    let c := scale s α R
    let H := P.mode t e s c
    P.Invariant t e s c ∧
    ∃ B : ℝ → ℂ, (∀ E, ‖B E‖ ≤ 1) ∧ (∀ E a, VerticalLimit H E a → B E = a) ∧
      (∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)), VerticalLimit H E (B E)) ∧
      PowerBoundaryLaw s c (J.L R) H B ∧ J.CausalBound R B ∧ J.FullBudget R H B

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
  sorry

end QuantumScattering

end

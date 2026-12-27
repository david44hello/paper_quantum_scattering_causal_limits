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

end QuantumScattering
end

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

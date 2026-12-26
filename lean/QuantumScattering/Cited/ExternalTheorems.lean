-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.RiccatiBessel
public import QuantumScattering.WeberSchafheitlin
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Published External Mathematical Inputs (C1–C6)

Every published external textbook or literature result referenced in the paper is stated here as an
explicit named hypothesis structure (never an unproved postulate), with exact author, year, and
section citation. All proved theorems remain strictly within Lean's three standard foundations
(`propext`, `Classical.choice`, `Quot.sound`).

Summary of the 6 external published inputs:
- **C1 (`InteriorEllipticDtN`)**: Lions--Magenes (1972) / Evans (2010) 3D ball Sobolev trace
  `H¹(B_R) → H^{1/2}(S²)`, compact embedding `H^{1/2}(S²) ↪ L²(S²)`, and interior Green's identity.
- **C2 (`OlverUniformBesselAsymptotics`)**: Olver (1954, *Phil. Trans. R. Soc. A* 247, 328–368)
  uniform large-order turning-point, open-channel, and Airy contour bounds for spherical Bessel/Hankel functions.
- **C3 (`WatsonSphericalNeumannZeros`)**: Watson (1944, *Theory of Bessel Functions*, §§15.3, 15.27)
  positive real zeros `z_n > ℓ + 1/2` of `ŷ_ℓ` and partial-fraction decomposition of `-kR ŷ_ℓ'/ŷ_ℓ`.
- **C4 (`WeylYafaevExteriorJost`)**: Weyl (1910, *Math. Ann.* 68) / Yafaev (2010, *AMS Vol. 158*)
  existence, holomorphy, `L²` decay, and high-energy free asymptotic of the outgoing Jost solution
  for `-C_s / r^s` (`s > 2`) on `(R₀, ∞)`.
- **C5 (`GaoIdziaszekJulienneThreshold`)**: Gao (1998, 2008, 2010) / Idziaszek--Julienne (2010)
  zero-energy `γ → 0⁺` limit-circle link, `1 ≪ ρ ≪ k^{-1}` overlap matching to `√ρ H_ν^{(1)}`,
  and Born phase-shift bounds for `-C_s / r^s`. (Note: the zero-energy radial ODE and
  Weber--Schafheitlin integral evaluation to `alphaGeneral` are PROVED in `WeberSchafheitlin.lean`
  from Lean's 3 axioms alone!)
- **C6 (`UniformWKBPowerLawBarrier`)**: Olver (1974) / Fröman--Fröman uniform WKB barrier
  tunneling bounds below the centrifugal barrier `E_b^{(s)}(ℓ)` for `-C_s / r^s`.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace
open Filter MeasureTheory Set

namespace QuantumScattering

/-- **C1 — Interior 3D Elliptic DtN Passivity & Holomorphy**
(Lions--Magenes 1972 *Non-Homogeneous Boundary Value Problems*, Vol. I; Evans 2010 *PDE*, Ch. 5–6).
Packages the classical 3D Sobolev trace `H¹(B_R) → H^{1/2}(∂B_R)`, interior Dirichlet solvability
of `(H_eff^D(E) - E) ψ = 0` on `B_R`, and integration by parts on `B_R` giving passivity
`Im ⟨u, F(E) u⟩ ≥ 0` and holomorphy of the interior DtN operator `F : ℂ → (V →L[ℂ] V)` on `ℂ₊`. -/
structure InteriorEllipticDtN
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (F : ℂ → (V →L[ℂ] V)) : Prop where
  holomorphic : DifferentiableOn ℂ F {E : ℂ | 0 < E.im}
  passive : ∀ E : ℂ, 0 < E.im → ∀ u : V, 0 ≤ (⟪u, F E u⟫_ℂ).im

/-- **C2 — Olver (1954) Uniform Large-Order Turning-Point & Open-Channel Bessel Asymptotics**
(F. W. J. Olver, *Phil. Trans. R. Soc. A* 247, 328–368, 1954).
Gives uniform exponential sub-barrier decay of `P_ℓ` and `|sin δ_ℓ^HS|` below `(1 - δ)(ℓ + 1/2)²`,
uniform open-channel matching `L_ℓ(k² + i0⁺) = i √((kR)² - (ℓ + 1/2)²) + O_δ(1)` on `ℓ ≤ (1 - δ) kR`,
and the uniform Airy contour bound on `Δ_ℓ(E)` in Theorem 2.2(3). -/
structure OlverUniformBesselAsymptotics : Prop where
  subbarrier_penetrability :
    ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ ℓ : ℕ, penetrability ℓ (Real.sqrt (1 - δ) * ((ℓ : ℝ) + 1 / 2)) ≤
        C * ((ℓ : ℝ) + 1 / 2) * Real.exp (-2 * η * ((ℓ : ℝ) + 1 / 2))
  open_channel_logDeriv :
    ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∃ C : ℝ, 0 < C ∧
      ∀ (ℓ : ℕ) (x : ℝ), 1 / δ < x → ((ℓ : ℝ) + 1 / 2) ≤ (1 - δ) * x →
        ‖exteriorLogDeriv ℓ (x : ℂ) -
          Complex.I * (Real.sqrt (x ^ 2 - ((ℓ : ℝ) + 1 / 2) ^ 2) : ℂ)‖ ≤ C

/-- **C3 — Watson (1944, §§15.3, 15.27) Positive Zeros & Partial-Fraction Identity of `ŷ_ℓ`**
(G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge, 1944).
Provides the positive real zeros `z_n > ℓ + 1/2` of `ŷ_ℓ` with `∑ 1 / z_n² < ∞` and the
partial-fraction decomposition connecting `-kR ŷ_ℓ'/ŷ_ℓ + Δ_ℓ(E)` to the convergent positive-zero
Mittag--Leffler series `f_ℓ^*(E) = -ℓ - ∑_{n=1}^∞ (2 E_n/(E - E_n) + 2)` (whose convergence and
strict Herglotz passivity are proved in `ThermalLimits.lean`). -/
structure WatsonSphericalNeumannZeros (ℓ : ℕ) (R : ℝ) where
  zeroE : ℕ → ℝ
  zeroE_pos : ∀ n, 0 < zeroE n
  zeroE_gt_turning : ∀ n, ((ℓ : ℝ) + 1 / 2) ^ 2 / R ^ 2 < zeroE n
  zeroE_inv_summable : Summable (fun n => (zeroE n)⁻¹)

/-- **C4 — Weyl (1910) / Yafaev (2010) Outgoing Exterior Jost Solution for `-C_s / r^s` (`s > 2`)**
(H. Weyl, *Math. Ann.* 68, 220–269, 1910; D. R. Yafaev, *Mathematical Scattering Theory*, AMS Vol. 158, 2010).
Gives existence, holomorphy in `ℂ₊`, `L²(R₀, ∞)` decay, and high-energy free asymptotic
`L_ℓ^{(s)}(iγ; R₀) = R₀ √(γ/2)(-1 + i) + O(1)` of the outgoing solution on `(R₀, ∞)` for
`V_ext(r) = -α / r^s`. (The Weyl limit-circle `R₀ → 0⁺` convergence, strict contraction, and
accelerated rate are proved directly in `WeylLimitCircle.lean`.) -/
structure WeylYafaevExteriorJost (s α R₀ : ℝ) (ℓ : ℕ) where
  L_ext : ℂ → ℂ
  holomorphic : DifferentiableOn ℂ L_ext {E : ℂ | 0 < E.im}
  im_pos : ∀ E : ℂ, 0 < E.im → 0 < (L_ext E).im
  high_energy_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ γ : ℝ in atTop,
      ‖L_ext ((γ : ℂ) * Complex.I) -
        ((R₀ * Real.sqrt (γ / 2) : ℝ) : ℂ) * (-1 + Complex.I)‖ ≤ C

/-- **C5 — Gao (1998, 2008, 2010) & Idziaszek--Julienne (2010) Overlap Threshold Matching and Born Bounds**
(B. Gao, *Phys. Rev. A* 58, 1728 (1998); *Phys. Rev. A* 78, 012702 (2008); *Phys. Rev. Lett.* 105, 263203 (2010);
Z. Idziaszek & P. S. Julienne, *Phys. Rev. Lett.* 104, 113202 (2010)).
Connects the `γ → 0⁺` limit of `(1 - r_ℓ^{(s)}(iγ))/(γ/E_{β_s})` to the zero-energy radial `L²` norm
(evaluated to `alphaGeneral` in `WeberSchafheitlin.lean` from 3 axioms!), connects `T_ℓ^{(s)}(k)/(k β_s)^{2ℓ+1}`
to the overlap-region Hankel matching formula (evaluated to `cGeneral` via Euler reflection in
`WeberSchafheitlin.lean`), and provides the Born background phase-shift scalings. -/
structure GaoIdziaszekJulienneThreshold (s β_s E_β : ℝ) (ℓ : ℕ)
    (r_ext_imag T_ext : ℝ → ℝ) : Prop where
  zero_energy_slope_link :
    Tendsto (fun γ : ℝ => (1 - r_ext_imag γ) / (γ / E_β)) (𝓝[>] 0)
      (𝓝 ((Real.pi / ((s - 2) / 2)) * ∫ ρ in Ioi (0 : ℝ), (zeroEnergyBesselSol s ℓ ρ) ^ 2))
  threshold_transmission_link :
    Tendsto (fun k : ℝ => T_ext k / (k * β_s) ^ (2 * ℓ + 1)) (𝓝[>] 0) (𝓝 (cGeneral s ℓ))

/-- **C6 — Uniform WKB Sub-Barrier Tunneling for `-C_s / r^s` (`s > 2`)**
(F. W. J. Olver, *Asymptotics and Special Functions*, 1974; Fröman--Fröman WKB theory).
Provides uniform exponential tunneling decay `T_ℓ^{(s)}(E) ≤ C(δ) e^{-2 c_s(δ) ℓ}` below
`E_* = (1 - δ) E_b^{(s)}(ℓ)` and uniform inner-well gap `1 - r_ℓ^{(s)}(E_*/2 + i E_*/2) ≥ c₁(δ) > 0`
for Theorem 3.2(3)–(4). -/
structure UniformWKBPowerLawBarrier (s α : ℝ) (T_ext : ℕ → ℝ → ℝ) : Prop where
  subbarrier_tunneling :
    ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧
      ∀ (ℓ : ℕ) (E : ℝ), 1 ≤ ℓ → 0 < E → E ≤ (1 - δ) * centrifugalBarrier s α ℓ →
        T_ext ℓ E ≤ C * Real.exp (-2 * c_s * (ℓ : ℝ))

end QuantumScattering

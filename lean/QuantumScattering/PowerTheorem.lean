-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.CoupledCore
public import QuantumScattering.PowerFinite
public import QuantumScattering.WeylTransmission

/-!
# Shifted reflection for a power-law exterior

The interior is specified by its weak forms, closed-channel graph, coupling and
trace. The exterior is a single family of outgoing radial solutions. The
analytic and high-energy Jost facts and the upper-half-plane Fatou theorem are
explicit inputs. No interior reflection, absorption, or Poisson bound is an input.
-/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open Complex (I)
open scoped InnerProductSpace Topology
namespace QuantumScattering
open PowerJost

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
variable {s α R : ℝ} {ℓ : ℕ}

/-- The two equivalent expressions for the physical scale at R. -/
theorem power_scale (s α : ℝ) (hR : 0 < R) :
    scale s α R = Real.sqrt α * R ^ (1 - s / 2) := by
  rw [scale, wkbLocalK, Real.rpow_sub hR, Real.rpow_one]
  ring

theorem power_law_of_form (P : PassiveForm V) (t : V →L[ℂ] Y)
    (hs : 2 < s) (hα : 0 < α) (hR : 0 < R) (J : PowerJost s α ℓ)
    (hd : J.Decays) (hn : J.Normalized) (hf : UpperFatou) :
    PowerLaw P t J R := by
  have hc := scale_pos s hα hR
  refine ⟨hc, power_scale _ _ hR, ?_, fun z hz =>
    ⟨J.L_pos hR z hz, J.exterior_lt_one hα hR z hz⟩, ?_, J.universal hs hα hd hn⟩
  · exact ⟨P.reflect_analytic t s hc, fun z hz =>
      ⟨P.reflect_contractive t s hc hz, fun φ ψ h =>
        ⟨P.graph_passive t hz h, P.reflect_of_graph t s hc hz h⟩,
        P.reflect_graph t s hc hz⟩⟩
  · unfold ChannelLaw
    intro c e he ht hi F H H'
    have hdtn := P.dirichlet_law t he ht (c := c) hc hi
    have hph := P.phased_mode t he s hc (wkbPhase s α R)
    refine ⟨hdtn.1, hdtn.2, hph.1, hph.2, ?_,
      J.scalar_law hα hR hf H (P.mode_analytic t e s hc) (P.mode_bound t he s hc)⟩
    intro z _
    dsimp only [H', phased, PowerJost.ext]
    rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Coupled-channel form of the result. UpperFatou concerns arbitrary bounded
analytic functions and contains no scattering estimate. -/
theorem power_law_of_coupled_core (P : CoupledCore V Q) (t : V →L[ℂ] Y)
    (hs : 2 < s) (hα : 0 < α) (hR : 0 < R) (J : PowerJost s α ℓ)
    (hd : J.Decays) (hn : J.Normalized) (hf : UpperFatou) :
    PowerLaw P.effective t J R :=
  power_law_of_form P.effective t hs hα hR J hd hn hf

end QuantumScattering

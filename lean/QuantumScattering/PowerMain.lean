-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.PowerBudget
public import QuantumScattering.ModeSymmetry
public import QuantumScattering.PowerNoReturn
public import QuantumScattering.WeylContinuity
public import QuantumScattering.RelativeCore
public import QuantumScattering.ExteriorInput
public import QuantumScattering.JostSlope
public import QuantumScattering.RadialTrace

/-!
# Theorem 3.1 in the energy-space formulation

The angular boundary space and the form space are arbitrary complex Hilbert
spaces. The interior is allowed to mix channels. The scalar assertions concern
a channel that reduces the forms and admits a unit trace lift. At each positive
energy matching is pointwise for specified contractive data. Vertical boundary
values of the physical interior reflection are asserted almost everywhere.

The two background results are the bounded-function Fatou theorem and the
scalar Jost theorem for potentials integrable on every positive tail. The
conclusion includes existence of an exterior family and applies to every such
family. No estimate for either reflection or for its limit is supplied.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace Topology ComplexConjugate
open Filter Set MeasureTheory
namespace QuantumScattering
open PowerJost

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
variable {s α R : ℝ} {ℓ : ℕ}

theorem scattering_law (P : PassiveForm V) (t : V →L[ℂ] Y)
    (hs : 2 < s) (hα : 0 < α) (hR : 0 < R) (J : PowerJost s α ℓ)
    (hd : J.Decays) (hn : J.Normalized) (hf : UpperFatou) :
    ScatteringLaw P t J R := by
  have law := power_law_of_form P t hs hα hR J hd hn hf
  refine ⟨law, J.limit_continuous hs hα, fun _ hE => J.scattering_zero_tendsto hs hα hE, ?_⟩
  intro e he ht hr
  have hi := P.invariant_of_reduces t he hr s (scale_pos s hα hR)
  have hch := law.2.2.2.2.1 e he ht hi
  exact ⟨hi, (J.scalarLaw_fullBudget hα hR hch.2.2.2.2.2).2⟩

end QuantumScattering

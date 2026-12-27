-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.OutgoingData
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# External input for the exterior ordinary differential equation

The scalar Jost theorem concerns real potentials integrable at infinity, away
from zero spectral parameter. The half-line may start at any positive point.
The solutions on overlapping tails are normalized by the same outgoing wave.
See Demirel and Usman, section 2.2, and Weder, section 3. Energy is k², with
the square root in the upper half-plane. The leading asymptotic of the
logarithmic derivative at high energy is proved separately.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open Complex (I)
namespace QuantumScattering

/-- Check the half-line input for both the centrifugal and the interaction term.
A finite first moment at infinity would be too restrictive for the former. -/
theorem outgoing_exists (hj : HalfLineJost) {s : ℝ} (hs : 2 < s) (α : ℝ) (ℓ : ℕ) :
    Nonempty (OutgoingData s α ℓ) := by
  let A := (ℓ : ℝ) * ((ℓ : ℝ) + 1)
  let V := fun r : ℝ => A / r ^ 2 - α / r ^ s
  have hc : ContinuousOn V (Ioi 0) := by
    have hi : ContinuousOn (fun r : ℝ => r) (Ioi 0) := continuousOn_id
    exact ((continuousOn_const (c := A)).div (hi.pow 2) (fun r hr =>
      pow_ne_zero 2 (show 0 < r from hr).ne')).sub
        ((continuousOn_const (c := α)).div
          (hi.rpow_const (p := s) fun _ _ => Or.inr (by linarith))
          fun r hr => (Real.rpow_pos_of_pos hr _).ne')
  have hi (R : ℝ) (hR : 0 < R) : IntegrableOn V (Ioi R) volume := by
    have h2 := (integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num) hR).const_mul A
    have h := (integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) hR).const_mul α
    refine (h2.sub h).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hR.trans hr
    simp only [V, Pi.sub_apply, Real.rpow_neg hp.le, Real.rpow_two, div_eq_mul_inv]
  obtain ⟨u,v,hu,hv,hd,hr,hu',hv',huc,hvc⟩ := hj V hc hi ℓ
  exact ⟨⟨u,v,hu,hv,hd,hr,hu',hv',huc,hvc⟩⟩

end QuantumScattering

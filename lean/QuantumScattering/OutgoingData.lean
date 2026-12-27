-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.PowerJost

/-!
# Exterior inputs for the power-law calculation

Only the standard outgoing solution data at positive radii are supplied.
The logarithmic derivative, current, high-energy estimate and singular
endpoint behavior are conclusions of the calculation.
-/

@[expose] public section
noncomputable section
open Filter Set
open Complex (I)
open scoped Topology
namespace QuantumScattering

namespace OutgoingData
variable {s α R : ℝ} {ℓ : ℕ} (D : OutgoingData s α ℓ)

theorem nonzero (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) (hR : 0 < R) :
    D.u z R ≠ 0 := by
  have h := PowerJost.outgoing_of_radiation D.decay D.radiation z hz
  exact ((powerLaw_radial_flux (D.hu z hz) (D.hv z hz) h).2.1 R hR).2.1

/-- A uniform bound on the whole exterior starting at R. -/
theorem bounded (ℓ : ℕ) (hs : 2 < s) (hα : 0 < α) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≥ R,
      |(ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - α / r ^ s| ≤ B := by
  refine ⟨(ℓ : ℝ) * ((ℓ : ℝ) + 1) / R ^ 2 + α / R ^ s, by positivity, fun r hr => ?_⟩
  have hpos := hR.trans_le hr
  have hp : R ^ s ≤ r ^ s := Real.rpow_le_rpow hR.le hr (by linarith)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hR.le hr 2)) (div_le_div_of_nonneg_left hα.le (by positivity) hp)

end OutgoingData
end QuantumScattering

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.OutgoingData
public import QuantumScattering.JostCompare
public import QuantumScattering.FreeOutgoing
public import QuantumScattering.SlopeControl

/-! # High energy at fixed positive radius by direct comparison -/

@[expose] public section
noncomputable section
open scoped Topology
open Filter
open Complex (I)
namespace QuantumScattering
namespace OutgoingData
variable {s α R : ℝ} {ℓ : ℕ} (D : OutgoingData s α ℓ)

/-- The leading term of the outgoing logarithmic derivative is independent
of the exterior interaction. No high-energy asymptotic is assumed. -/
theorem high (hs : 2 < s) (hα : 0 < α) (hR : 0 < R) :
    Tendsto (fun γ : ℝ => (D.v ((γ : ℂ) * I) R / D.u ((γ : ℂ) * I) R) / (Real.sqrt γ : ℂ))
      atTop (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 + I))) := by
  obtain ⟨B, hB, hbound⟩ := bounded ℓ hs hα hR
  refine slope_tendsto hB _ ?_
  intro γ hγ
  let z := (γ : ℂ) * I
  have hz : 0 < z.im := by simpa [z] using hγ
  obtain ⟨f, g, hf, hg, tf, tg, ef, eg⟩ := free_outgoing hγ R (D.u z R)
  obtain ⟨tu, tv, -⟩ := D.decay z hz
  have hw := jost_compare hR hB hγ _ hbound (D.u z) (D.v z) f g
    (D.hu z (.inl hz)) (D.hv z (.inl hz)) hf hg tu tv tf tg
  unfold radialCurrent at hw
  rw [ef, eg] at hw
  exact slope_comparison (D.nonzero z (.inl hz) hR) _ hw

/-- Supply the derived flux conditions and asymptotic to the reflection proofs. -/
def solution (hs : 2 < s) (hα : 0 < α) : PowerJost s α ℓ where
  u := D.u
  v := D.v
  hu := D.hu
  hv := D.hv
  outgoing := PowerJost.outgoing_of_radiation D.decay D.radiation
  u_hol := D.u_hol
  v_hol := D.v_hol
  u_cont := D.u_cont
  v_cont := D.v_cont
  high := fun _ hR => D.high hs hα hR

end OutgoingData
end QuantumScattering

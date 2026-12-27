-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.PowerBoundary
public import QuantumScattering.PowerMatching
public import QuantumScattering.WeakScalar
public import QuantumScattering.PowerJost

/-!
# Finite-radius law for a weak interior and a fixed exterior solution

The scalar case concerns an invariant angular channel. At exceptional energies
where a vertical boundary value is absent, no limiting value is asserted.
The matching theorem applies at every positive energy for each prescribed
contractive boundary reflection. The integral does not depend on the choice
of representative on a null set.
-/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open Complex (I)
open scoped InnerProductSpace Topology ComplexConjugate
namespace QuantumScattering

/-- Choose a contractive representative agreeing with every existing limit. -/
lemma upper_trace (hf : UpperFatou) (H : ℂ → ℂ)
    (hh : DifferentiableOn ℂ H {z : ℂ | 0 < z.im})
    (hb : ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ 1) :
    ∃ B : ℝ → ℂ, (∀ E, ‖B E‖ ≤ 1) ∧ (∀ E a, VerticalLimit H E a → B E = a) ∧
      ∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)), VerticalLimit H E (B E) := by
  classical
  have sel (E : ℝ) : ∃ b : ℂ, ‖b‖ ≤ 1 ∧ ∀ a, VerticalLimit H E a → b = a := by
    by_cases h : ∃ a, VerticalLimit H E a
    · obtain ⟨a, ha⟩ := h
      refine ⟨a, ?_, fun b hb' => tendsto_nhds_unique ha hb'⟩
      unfold VerticalLimit at ha
      refine le_of_tendsto ha.norm ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact hb _ (by simpa using (show 0 < η from hη))
    exact ⟨0, by simp, fun a ha => (h ⟨a,ha⟩).elim⟩
  choose B hB using sel
  refine ⟨B, fun E => (hB E).1, fun E => (hB E).2, ?_⟩
  filter_upwards [hf H hh hb] with E h
  obtain ⟨a, ha⟩ := h
  rwa [(hB E).2 a ha]

namespace PowerJost
variable {s α : ℝ} {ℓ : ℕ} (J : PowerJost s α ℓ)

lemma scale_pos (s : ℝ) (hα : 0 < α) {R : ℝ} (hR : 0 < R) : 0 < scale s α R :=
  mul_pos hR (div_pos (Real.sqrt_pos.mpr hα) (Real.rpow_pos_of_pos hR _))

/-- The full boundary equation and the sum rule use the same loss, including
at zeros of the exterior reflection. -/
theorem physical_bound {R : ℝ} (hα : 0 < α) (hR : 0 < R)
    {H : ℂ → ℂ} {B : ℝ → ℂ} (h : PowerBoundaryLaw s (scale s α R) (J.L R) H B) :
    J.CausalBound R B := by
  obtain ⟨_, _, _, _, _, _, hb, hbound⟩ := h
  intro E₀ γ hγ
  let f := fun E : ℝ => poissonKernel E₀ γ E * J.absorptionCost R E (B E)
  let g := fun E : ℝ =>
    let e := J.ext R E
    let a := 1 - ‖fabryPerotS 1 (B E) e‖ ^ 2
    poissonKernel E₀ γ E * ((1 - ‖e‖) / (1 + ‖e‖) +
      2 * ‖e‖ / (1 - ‖e‖ ^ 2) * (1 - Real.sqrt (1 - a)))
  have heq : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hb] with E hE hBE
    have hz : 0 < (E : ℂ).im ∨ (0 < (E : ℂ).re ∧ 0 ≤ (E : ℂ).im) := Or.inr ⟨hE, le_rfl⟩
    have hm := powerLaw_matching s (scale_pos s hα hR) hR (J.u E R) (J.v E R) (B E)
      (J.u_ne_zero hR E hz) (J.L_pos hR E hz) hBE
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he, _⟩ := hm
    have hn : ‖J.scattering R E (B E)‖ = ‖fabryPerotS 1 (B E) (J.ext R E)‖ := he
    dsimp only [f, g, absorptionCost]
    rw [hn]
  change Integrable f _ ∧ (∫ E in Ioi (0 : ℝ), f E) ≤ _
  rw [integrable_congr heq, integral_congr_ae heq]
  exact hbound E₀ γ hγ

theorem scalar_law {R : ℝ} (hα : 0 < α) (hR : 0 < R)
    (hf : UpperFatou) (H : ℂ → ℂ)
    (hh : DifferentiableOn ℂ H {z : ℂ | 0 < z.im})
    (hb : ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ 1) :
    J.ScalarLaw R H := by
  have hc := scale_pos s hα hR
  constructor
  · intro E hE a ha
    have hz : 0 < (E : ℂ).im ∨ (0 < (E : ℂ).re ∧ 0 ≤ (E : ℂ).im) := Or.inr ⟨hE, le_rfl⟩
    exact powerLaw_matching s hc hR _ _ _ (J.u_ne_zero hR E hz) (J.L_pos hR E hz) ha
  obtain ⟨B, hB, huniq, htrace⟩ := upper_trace hf H hh hb
  have hl := powerLaw_boundary_law s hc hR (J.L R) H B (J.L_hol hR)
    (fun z hz => J.L_pos hR z (Or.inl hz)) (J.L_cont hR)
    (fun z hz => J.L_pos hR z (Or.inr hz)) (J.L_high hR) hh hb htrace
  exact ⟨B, hB, huniq, htrace, hl, J.physical_bound hα hR hl⟩

end PowerJost
end QuantumScattering

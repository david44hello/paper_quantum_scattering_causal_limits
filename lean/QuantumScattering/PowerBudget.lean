-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.PowerFinite

/-!
# Theorem 3.1(2–3). The full finite-radius Poisson bound

The exact Fabry–Pérot identity retains both the absorption and the squared
distance to complete absorption. Both scattering coefficients use the same
physical phase. The vertical limit identifies their normalized sum with the
boundary real part of the Carathéodory function wherever the interior trace exists.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open Complex (I)
open scoped Topology

namespace QuantumScattering
namespace PowerJost

variable {s α : ℝ} {ℓ : ℕ} (J : PowerJost s α ℓ)

/-- Matching gives the exact quotient for every contractive reflection at positive energy. -/
theorem scatteringCost_eq_re {R E : ℝ} (hα : 0 < α) (hR : 0 < R) (hE : 0 < E)
    {a : ℂ} (ha : ‖a‖ ≤ 1) :
    J.scatteringCost R E a = (caratheodoryScalar a (J.ext R E)).re := by
  have hz : 0 < (E : ℂ).im ∨ (0 < (E : ℂ).re ∧ 0 ≤ (E : ℂ).im) := Or.inr ⟨hE, le_rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hzero, _, _, _, _, _, hT, _, _, _, _, _, hid, _⟩ :=
    powerLaw_matching s (scale_pos s hα hR) hR (J.u E R) (J.v E R) a
      (J.u_ne_zero hR E hz) (J.L_pos hR E hz) ha
  rw [hzero] at hid
  exact (div_eq_iff hT.ne').mpr (hid.trans (mul_comm _ _))

/-- At each positive energy with a contractive interior limit, the exterior
continuity and strict contraction allow passage through the Cayley quotient. -/
theorem verticalLimit_caratheodory {R E : ℝ} (hα : 0 < α) (hR : 0 < R) (hE : 0 < E)
    {H : ℂ → ℂ} {a : ℂ} (ha : ‖a‖ ≤ 1) (ht : VerticalLimit H E a) :
    VerticalLimit (fun z => caratheodoryScalar (H z) (J.ext R z)) E
      (caratheodoryScalar a (J.ext R E)) := by
  have hz : 0 < (E : ℂ).re ∧ 0 ≤ (E : ℂ).im := ⟨hE, le_rfl⟩
  have hpath : Tendsto (fun η : ℝ => (E : ℂ) + (η : ℂ) * I) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 < z.re ∧ 0 ≤ z.im}] (E : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := (E : ℂ))).add
        (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const I)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simpa using And.intro hE (show 0 < η from hη).le
  unfold VerticalLimit at ht ⊢
  have hw := ht.mul ((J.exterior_cont hα hR E hz).tendsto.comp hpath)
  have hne := (powerLaw_caratheodory_re_bound a (J.ext R E) ha
    (J.exterior_lt_one hα hR E (Or.inr hz))).1
  exact (tendsto_const_nhds.add hw).div (tendsto_const_nhds.sub hw) hne

/-- Apply the Herglotz inequality to `I * G` and identify its boundary imaginary
part by physical matching. The trace need only exist almost everywhere. -/
theorem fullBudget {R : ℝ} (hα : 0 < α) (hR : 0 < R) {H : ℂ → ℂ} {B : ℝ → ℂ}
    (hB : ∀ E, ‖B E‖ ≤ 1)
    (hb : ∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)), VerticalLimit H E (B E))
    (h : PowerBoundaryLaw s (scale s α R) (J.L R) H B) : J.FullBudget R H B := by
  unfold FullBudget
  intro G
  have hlim (E : ℝ) (hE : 0 < E) (ht : VerticalLimit H E (B E)) :
      VerticalLimit G E (caratheodoryScalar (B E) (J.ext R E)) :=
    J.verticalLimit_caratheodory hα hR hE (hB E) ht
  refine ⟨hlim, ?_⟩
  obtain ⟨_, _, hhol, hpos, hslope, _⟩ := h
  let Gb (E : ℝ) := caratheodoryScalar (B E) (J.ext R E)
  have hh : DifferentiableOn ℂ (fun z => I * G z) {z : ℂ | 0 < z.im} :=
    (differentiableOn_const I).mul hhol
  obtain ⟨-, -, hInt, hLe⟩ := herglotz_upperHalfPlane_ae_poisson_le
    (h_bdy := fun E => I * Gb E) hh
    (fun z hz => by rw [Complex.I_mul_im]; exact (hpos z hz).1.le)
    (by simp only [Complex.I_mul_im]; exact hslope) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hb] with E hE ht
      have hG := hlim E hE ht
      unfold VerticalLimit at hG
      exact hG.const_mul I)
  simp only [Complex.I_mul_im] at hInt hLe
  intro E₀ γ hγ f z r
  have heq : EqOn f (fun E => poissonKernel E₀ γ E * (Gb E).re) (Ioi (0 : ℝ)) :=
    fun E hE => congrArg (poissonKernel E₀ γ E * ·) (J.scatteringCost_eq_re hα hR hE (hB E))
  exact ⟨(hInt E₀ γ hγ).congr_fun heq.symm measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi heq).le.trans (hLe E₀ γ hγ),
    (hpos z (by simpa [z] using hγ)).2⟩

/-- Strengthen the scalar law while keeping its matching result and the very
same representative for the nonlinear and full Poisson bounds. -/
theorem scalarLaw_fullBudget {R : ℝ} (hα : 0 < α) (hR : 0 < R) {H : ℂ → ℂ}
    (h : J.ScalarLaw R H) :
    (∀ E : ℝ, 0 < E → ∀ a : ℂ, ‖a‖ ≤ 1 →
      PowerMatching s (scale s α R) R (J.u E R) (J.v E R) a) ∧
    ∃ B : ℝ → ℂ, (∀ E, ‖B E‖ ≤ 1) ∧ (∀ E a, VerticalLimit H E a → B E = a) ∧
      (∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)), VerticalLimit H E (B E)) ∧
      PowerBoundaryLaw s (scale s α R) (J.L R) H B ∧ J.CausalBound R B ∧ J.FullBudget R H B := by
  obtain ⟨hm, B, hB, hu, hb, hl, hc⟩ := h
  exact ⟨hm, B, hB, hu, hb, hl, hc, J.fullBudget hα hR hB hb hl⟩

end PowerJost
end QuantumScattering

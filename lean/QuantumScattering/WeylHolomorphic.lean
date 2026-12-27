-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section

noncomputable section

open Filter Metric
open scoped Topology

namespace QuantumScattering

/-! ## Theorem 3.1(4) — Holomorphy of the Weyl limit

Here `H r` is the phase-adjusted exterior reflection at radius `r`. For each fixed
energy in the upper half-plane we assume convergence as `r → 0⁺`. -/

variable (H : ℝ → ℂ → ℂ) (ρ_lim : ℂ → ℂ)
  (hhol : ∀ r : ℝ, 0 < r → DifferentiableOn ℂ (H r) {z : ℂ | 0 < z.im})
  (hbound : ∀ r : ℝ, 0 < r → ∀ z : ℂ, 0 < z.im → ‖H r z‖ ≤ 1)
  (hlim : ∀ z : ℂ, 0 < z.im → Tendsto (fun r => H r z) (𝓝[>] 0) (𝓝 (ρ_lim z)))

include hhol hbound hlim

/-- The unit bound upgrades pointwise convergence to locally uniform convergence in energy. -/
theorem weyl_limit_circle_locally_uniform :
    TendstoLocallyUniformlyOn H ρ_lim (𝓝[>] 0) {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr ?_
  intro ε hε z hz
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  -- The unit disk has diameter two, so Schwarz's lemma gives a bound independent of r.
  have hdist (r : ℝ) (hr : 0 < r) (w : ℂ) (hw : w ∈ ball z R) :
      dist (H r w) (H r z) ≤ 2 / R * dist w z := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hhol r hr).mono hball) ?_ hw
    intro u hu
    apply mem_closedBall.mpr
    exact (dist_le_norm_add_norm _ _).trans
      ((add_le_add (hbound r hr u (hball hu)) (hbound r hr z hz)).trans_eq one_add_one_eq_two)
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε₃ (2 / R)
  refine ⟨ball z R ∩ ball z δ,
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds z hR) (ball_mem_nhds z hδ)), ?_⟩
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (hlim z hz) _ hε₃]
    with r hr hcenter w hw
  have hnear : 2 / R * dist w z < ε / 3 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mem_ball.mp hw.2).le (by positivity)) hsmall
  -- The same estimate passes to the pointwise limit at w and z.
  have hlimit : dist (ρ_lim w) (ρ_lim z) ≤ 2 / R * dist w z := by
    apply le_of_tendsto ((hlim w (hball hw.1)).dist (hlim z hz))
    filter_upwards [self_mem_nhdsWithin] with s hs using hdist s hs w hw.1
  rw [dist_comm] at hcenter
  calc
    dist (ρ_lim w) (H r w)
        ≤ dist (ρ_lim w) (ρ_lim z) + dist (H r w) (H r z) + dist (ρ_lim z) (H r z) :=
          dist_triangle4_right _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 :=
          add_lt_add (add_lt_add (hlimit.trans_lt hnear) ((hdist r hr w hw.1).trans_lt hnear))
            hcenter
    _ = ε := add_thirds ε

/-- The limiting phase-adjusted reflection is holomorphic on the upper half-plane. -/
theorem weyl_limit_circle_holomorphic :
    DifferentiableOn ℂ ρ_lim {z : ℂ | 0 < z.im} := by
  apply (weyl_limit_circle_locally_uniform H ρ_lim hhol hbound hlim).differentiableOn
  · filter_upwards [self_mem_nhdsWithin] with r hr using hhol r hr
  · exact isOpen_lt continuous_const Complex.continuous_im

end QuantumScattering

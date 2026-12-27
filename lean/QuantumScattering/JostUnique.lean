-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.PowerJost

/-!
# Theorem 3.1(4) — independence of the outgoing family

Decay of both radial data at infinity forces the Wronskian to vanish in the
upper half-plane. The scaled logarithmic derivative therefore agrees at every
positive radius, and continuity in energy gives the positive real axis as well.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set
open Complex (I)

namespace QuantumScattering
namespace PowerJost

variable {s α R : ℝ} {ℓ : ℕ} (J K : PowerJost s α ℓ)
    (hJ : ∀ z : ℂ, 0 < z.im → Tendsto (J.u z) atTop (𝓝 0) ∧ Tendsto (J.v z) atTop (𝓝 0))
    (hK : ∀ z : ℂ, 0 < z.im → Tendsto (K.u z) atTop (𝓝 0) ∧ Tendsto (K.v z) atTop (𝓝 0))

include hJ hK

private theorem wronskian_eq_zero (hR : 0 < R) (z : ℂ) (hz : 0 < z.im) :
    J.u z R * K.v z R - J.v z R * K.u z R = 0 := by
  let W (r : ℝ) := J.u z r * K.v z r - J.v z r * K.u z r
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt W 0 r := by
    refine (((J.hu z (.inl hz) r hr).mul (K.hv z (.inl hz) r hr)).sub
      ((J.hv z (.inl hz) r hr).mul (K.hu z (.inl hz) r hr))).congr_deriv ?_
    ring
  obtain ⟨huJ, hvJ⟩ := hJ z hz
  obtain ⟨huK, hvK⟩ := hK z hz
  have hlim : Tendsto W atTop (𝓝 0) := by
    simpa only [zero_mul, sub_zero] using (huJ.mul hvK).sub (hvJ.mul huK)
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := W R)) hlim ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hR hr

/-- The scaled logarithmic derivative is independent of the decaying family,
including at positive real boundary energies. -/
theorem L_unique (hR : 0 < R) (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) :
    J.L R z = K.L R z := by
  have upper (w : ℂ) (hw : 0 < w.im) : J.L R w = K.L R w := by
    have hW := sub_eq_zero.mp (J.wronskian_eq_zero K hJ hK hR w hw)
    rw [L, L, div_eq_div_iff (J.u_ne_zero hR w (.inl hw)) (K.u_ne_zero hR w (.inl hw)),
      mul_assoc, mul_assoc, ← hW, mul_comm (J.u w R)]
  rcases hz with hz | hz
  · exact upper z hz
  have heq : EqOn (J.L R) (K.L R) ({w : ℂ | 0 < w.re} ∩ {w : ℂ | 0 < w.im}) :=
    fun w hw => upper w hw.2
  refine heq.of_subset_closure (J.L_cont hR) (K.L_cont hR)
    (fun _ hw => ⟨hw.1, le_of_lt hw.2⟩) ?_ hz
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  simpa only [Complex.closure_setOfPred_lt_im] using!
    hopen.inter_closure (t := {w : ℂ | 0 < w.im})

/-- Equality of the shifted exterior reflections at every positive radius. -/
theorem powerExterior_unique (hR : 0 < R) (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) :
    powerExterior s α (J.u z) (J.v z) R = powerExterior s α (K.u z) (K.v z) R :=
  congrArg (fun d => shiftedCayleyExtScalar d s (R * wkbLocalK s α R))
    (J.L_unique K hJ hK hR z hz)

/-- The same equality in the Riccati convention of Step 5. -/
theorem powerRatio_unique (hR : 0 < R) (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) :
    powerRatio s α (J.u z) (J.v z) R = powerRatio s α (K.u z) (K.v z) R := by
  rw [powerRatio, powerRatio, J.powerExterior_unique K hJ hK hR z hz]

/-- The limits supplied by `weyl_limit_circle_convergence` agree across families. -/
theorem powerRatio_limit_unique (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im))
    {a b : ℂ} (ha : Tendsto (powerRatio s α (J.u z) (J.v z)) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (powerRatio s α (K.u z) (K.v z)) (𝓝[>] 0) (𝓝 b)) : a = b := by
  refine tendsto_nhds_unique_of_eventuallyEq ha hb ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact J.powerRatio_unique K hJ hK hr z hz

/-- The two phase-adjusted reflections define the same `limUnder` because only
positive radii enter the filter. Convergence itself is a separate statement. -/
theorem phase_limUnder_eq (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im)) :
    limUnder (𝓝[>] 0) (fun r => Complex.exp (-(2 * I * (wkbPhase s α r : ℂ))) *
      powerExterior s α (J.u z) (J.v z) r) =
    limUnder (𝓝[>] 0) (fun r => Complex.exp (-(2 * I * (wkbPhase s α r : ℂ))) *
      powerExterior s α (K.u z) (K.v z) r) := by
  unfold limUnder
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [J.powerExterior_unique K hJ hK hr z hz]

/-- The phase-adjusted exterior limit in Theorem 3.1(4) is independent of the
decaying family. The paper takes the limit of `-powerRatio`. -/
theorem phase_limit_unique (z : ℂ) (hz : 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im))
    {a b : ℂ}
    (ha : Tendsto (fun r => Complex.exp (-(2 * I * (wkbPhase s α r : ℂ))) *
      powerExterior s α (J.u z) (J.v z) r) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun r => Complex.exp (-(2 * I * (wkbPhase s α r : ℂ))) *
      powerExterior s α (K.u z) (K.v z) r) (𝓝[>] 0) (𝓝 b)) : a = b := by
  rw [← ha.limUnder_eq, ← hb.limUnder_eq, J.phase_limUnder_eq K hJ hK z hz]

end PowerJost
end QuantumScattering

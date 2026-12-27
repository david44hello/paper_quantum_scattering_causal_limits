-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.WeylLaw

/-! # Theorem 3.1(4). Continuity of the Weyl limit up to positive real energies -/

@[expose] public section
noncomputable section
open scoped Topology
open Filter Set

namespace QuantumScattering
namespace PowerJost

/-- Compare on `[δ,r]` and let `δ` decrease to zero. This keeps the constant explicit
even when the derivative bound is singular at the left endpoint. -/
private lemma norm_le_rpow_of_deriv {f f' : ℝ → ℂ} {C p r : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f' t‖ ≤ C * t ^ (p - 1))
    (hr : r ∈ Ioc (0 : ℝ) 1) : ‖f r‖ ≤ C / p * r ^ p := by
  have hlim : Tendsto (fun δ => ‖f δ‖ + C / p * r ^ p) (𝓝[>] 0) (𝓝 (C / p * r ^ p)) := by
    simpa using hf.norm.add_const (C / p * r ^ p)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT hr.1] with δ hδ
  have hI : Icc δ r ⊆ Ioc 0 1 := fun _ ht => ⟨hδ.1.trans_le ht.1, ht.2.trans hr.2⟩
  let B (t : ℝ) := ‖f δ‖ + C / p * t ^ p
  have hB (t : ℝ) (ht : t ∈ Icc δ r) : HasDerivAt B (C * t ^ (p - 1)) t := by
    have hpow := Real.hasDerivAt_rpow_const (p := p) (Or.inl (hI ht).1.ne')
    refine ((hpow.const_mul (C / p)).const_add ‖f δ‖).congr_deriv ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f' := f') (B := B)
    (B' := fun t => C * t ^ (p - 1))
    (fun t ht => (hd t (hI ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (hI (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg hC hp.le) (Real.rpow_nonneg hδ.1.le _)))
    (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hb t (hI (Ico_subset_Icc_self ht))) (right_mem_Icc.mpr hδ.2)

variable {s α : ℝ} {ℓ : ℕ} (J : PowerJost s α ℓ)

/-- The Riccati estimate is uniform on bounded energy sets, including the real axis. -/
theorem limit_locally_uniform (hs : 2 < s) (hα : 0 < α) :
    TendstoLocallyUniformlyOn J.phased J.limitReflection (𝓝[>] 0)
      {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} := by
  have hp : 0 < s / 2 - 1 := by linarith
  let C (z : ℂ) := 2 * (|(ℓ : ℝ) * (ℓ + 1) - s * (s - 4) / 16| + ‖z‖) / Real.sqrt α
  have bound (z : ℂ) (hz : energy z) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      dist (J.limitReflection z) (J.phased r z) ≤ C z / (s / 2 - 1) * r ^ (s / 2 - 1) := by
    let ρ := powerRatio s α (J.u z) (J.v z)
    have hρ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ‖ρ t‖ ≤ 1 :=
      (norm_powerRatio_lt_one s hα ht.1 (J.L_pos ht.1 z hz)).le
    obtain ⟨hC, hb⟩ := norm_riccatiRHS_le hα zero_lt_one ℓ z ρ hρ
    simp only [one_pow, mul_one] at hC hb
    -- Since `J.phased t z = -ρ t`, the error in this order has derivative `ρ'`.
    rw [dist_eq_norm_sub]
    refine norm_le_rpow_of_deriv (f := fun t => J.limitReflection z - J.phased t z)
      (f' := riccatiRHS s α ℓ z ρ) hp hC ?_ ?_ ?_ hr
    · simpa only [sub_self] using (J.limit_law hs hα z hz).1.const_sub (J.limitReflection z)
    · intro t ht
      have hd := hasDerivAt_powerRatio hs hα ℓ z _ _ (J.hu z hz) (J.hv z hz)
        (fun _ h => J.u_ne_zero h z hz) (fun _ h => J.L_pos h z hz) t ht.1
      simpa only [ρ, phased, powerRatio, sub_eq_add_neg, neg_mul] using
        hd.const_add (J.limitReflection z)
    · rw [show s / 2 - 1 - 1 = s / 2 - 2 by ring]
      exact hb
  -- The majorant extends continuously to zero in the joint variables (radius, energy).
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun z _ =>
    tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_
  let B (x : ℝ × ℂ) := C x.2 / (s / 2 - 1) * x.1 ^ (s / 2 - 1)
  refine squeeze_zero' (g := B) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [tendsto_fst.eventually (Ioc_mem_nhdsGT zero_lt_one),
      tendsto_snd.eventually self_mem_nhdsWithin] with x hr hz using bound x.2 (Or.inr hz) x.1 hr
  · have hB : Continuous B := by unfold B C; fun_prop (disch := positivity)
    have ht := hB.tendsto (0, z)
    rw [show B (0, z) = 0 by simp [B, Real.zero_rpow hp.ne'], nhds_prod_eq] at ht
    exact ht.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)

/-- In particular the positive real value agrees with the limit from above in energy. -/
theorem limit_continuous (hs : 2 < s) (hα : 0 < α) :
    ContinuousOn J.limitReflection {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} := by
  apply (J.limit_locally_uniform hs hα).continuousOn
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact continuousOn_const.mul (J.exterior_cont hα hr)

end PowerJost
end QuantumScattering

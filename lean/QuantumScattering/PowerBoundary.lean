-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.PowerGrowth
public import QuantumScattering.PassiveDtNPoisson

/-! # Theorem 3.1, parts 1–3. The power-law sum rule with a.e. interior boundary data -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QuantumScattering

/-- Theorem 3.1, parts 1–3. Strict exterior contraction controls the Herglotz
measure locally. Almost-everywhere vertical limits suffice for the sum rule. -/
theorem powerLaw_boundary_law (s : ℝ) {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R)
    (L H : ℂ → ℂ) (Hb : ℝ → ℂ)
    (hLhol : DifferentiableOn ℂ L {z : ℂ | 0 < z.im})
    (hL : ∀ z : ℂ, 0 < z.im → 0 < (L z).im)
    (hcont : ContinuousOn L {z : ℂ | 0 < z.re ∧ 0 ≤ z.im})
    (hpos : ∀ z : ℂ, 0 < z.re ∧ 0 ≤ z.im → 0 < (L z).im)
    (hasymp : Tendsto (fun γ : ℝ => L ((γ : ℂ) * Complex.I) / (Real.sqrt γ : ℂ))
      atTop (𝓝 (((R / Real.sqrt 2 : ℝ) : ℂ) * (-1 + Complex.I))))
    (hhol : DifferentiableOn ℂ H {z : ℂ | 0 < z.im})
    (hH : ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ 1)
    (hbdy : ∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun η : ℝ => H ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (Hb E))) :
    PowerBoundaryLaw s c₀ L H Hb := by
  unfold PowerBoundaryLaw
  intro e G r a f
  have he (z : ℂ) (hz : 0 < z.im) :=
    powerLaw_exterior_strict_contraction (L z) (hL z hz) s hc₀
  have hehol : DifferentiableOn ℂ e {z : ℂ | 0 < z.im} := by
    have hl := hLhol.sub_const (s / 4 : ℝ)
    exact (hl.sub_const _).div (hl.add_const _) (fun z hz => (he z hz).1)
  have hcar (z : ℂ) (hz : 0 < z.im) :=
    powerLaw_caratheodory_re_bound (H z) (e z) (hH z hz) (he z hz).2
  have hGhol : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} := by
    have hw := hhol.mul hehol
    exact (hw.const_add 1).div (hw.const_sub 1) (fun z hz => (hcar z hz).1)
  have hG (z : ℂ) (hz : 0 < z.im) :
      0 < (G z).re ∧ (G z).re ≤ (1 + r z) / (1 - r z) := (hcar z hz).2.2
  have hslope : Tendsto (fun γ : ℝ => (G ((γ : ℂ) * Complex.I)).re / γ) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (powerLaw_exterior_bound_sublinear s hc₀ hR hL hasymp)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      exact div_nonneg (hG _ (by simpa using hγ)).1.le hγ.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      exact div_le_div_of_nonneg_right (hG _ (by simpa using hγ)).2 hγ.le
  let h (z : ℂ) := Complex.I * G z
  have hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im} :=
    (differentiableOn_const Complex.I).mul hGhol
  have hnn : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im := fun z hz => by
    simpa only [h, Complex.I_mul_im] using (hG z hz).1.le
  have hs : Tendsto (fun γ : ℝ => (h ((γ : ℂ) * Complex.I)).im / γ) atTop (𝓝 0) := by
    simpa only [h, Complex.I_mul_im] using hslope
  refine ⟨hehol, fun z hz => (he z hz).2, hGhol, hG, hslope, ?_, ?_⟩
  · obtain ⟨μ, hw, hrep, hac, -⟩ := herglotz_upperHalfPlane_posAxis_ac hh hnn hs (by
      intro a b ha hab
      obtain ⟨M, hM, hbound⟩ := powerLaw_exterior_bound_loc_bdd s hc₀ hcont hpos a b ha hab
      refine ⟨M, hM, ?_⟩
      intro E hE γ hγ
      simp only [h, Complex.I_mul_im]
      exact (hG _ (by simpa using hγ.1)).2.trans (hbound E hE γ hγ))
    simp only [h, Complex.I_mul_im] at hrep
    exact ⟨μ, hw, hrep, hac⟩
  -- Pass the Schur bound and the quotient to vertical limits on the positive axis.
  have hHb : ∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖Hb E‖ ≤ 1 := by
    filter_upwards [hbdy] with E hE
    refine le_of_tendsto hE.norm ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact hH _ (by simpa using hη)
  refine ⟨hHb, ?_⟩
  let D := {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}
  have haxis : MapsTo Complex.ofReal (Ioi (0 : ℝ)) D := fun E hE => ⟨hE, le_rfl⟩
  have hecont : ContinuousOn e D := by
    have hl : ContinuousOn (fun z => L z - ((s / 4 : ℝ) : ℂ)) D := hcont.sub continuousOn_const
    exact (hl.sub continuousOn_const).div (hl.add continuousOn_const)
      fun z hz => (powerLaw_exterior_strict_contraction _ (hpos z hz) s hc₀).1
  have her (E : ℝ) (hE : E ∈ Ioi (0 : ℝ)) : r E < 1 :=
    (powerLaw_exterior_strict_contraction _ (hpos _ (haxis hE)) s hc₀).2
  let Gb (E : ℝ) := caratheodoryScalar (Hb E) (e E)
  have hlim : ∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun η : ℝ => h ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0)
        (𝓝 (Complex.I * Gb E)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hbdy, hHb] with E hE ht hnorm
    have hpath : Tendsto (fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝[D] (E : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (tendsto_const_nhds (x := (E : ℂ))).add
          (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const Complex.I)
      · filter_upwards [self_mem_nhdsWithin] with η hη
        simpa [D] using And.intro (show 0 < E from hE) (show 0 < η from hη).le
    have hw := ht.mul ((hecont _ (haxis hE)).tendsto.comp hpath)
    have hne := (powerLaw_caratheodory_re_bound _ _ hnorm (her E hE)).1
    exact ((tendsto_const_nhds.add hw).div (tendsto_const_nhds.sub hw) hne).const_mul Complex.I
  obtain ⟨-, -, hInt, hLe⟩ := herglotz_upperHalfPlane_ae_poisson_le
    (h_bdy := fun E => Complex.I * Gb E) hh hnn hs hlim
  simp only [h, Complex.I_mul_im] at hInt hLe
  -- Recover measurability from horizontal slices, without regularity assumptions on Hb.
  have hHbM : AEMeasurable Hb (volume.restrict (Ioi (0 : ℝ))) := by
    obtain ⟨u, -, hu, hu0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have hu' : Tendsto u atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0 (Eventually.of_forall hu)
    refine (aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n (E : ℝ) => H ((E : ℂ) + (u n : ℂ) * Complex.I)) ?_ ?_).aemeasurable
    · intro n
      exact (hhol.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
        (fun E => by simp; exact hu n)).aestronglyMeasurable
    · filter_upwards [hbdy] with E hE
      exact hE.comp hu'
  have heM : AEMeasurable (fun E : ℝ => e E) (volume.restrict (Ioi (0 : ℝ))) :=
    (hecont.comp Complex.continuous_ofReal.continuousOn haxis).aemeasurable measurableSet_Ioi
  have haM : AEMeasurable a (volume.restrict (Ioi (0 : ℝ))) := by
    have hconj := Complex.continuous_conj.measurable.comp_aemeasurable heM
    have hS : AEMeasurable (fun E : ℝ => fabryPerotS 1 (Hb E) (e E))
        (volume.restrict (Ioi (0 : ℝ))) :=
      aemeasurable_const.mul ((hHbM.sub hconj).div (aemeasurable_const.sub (hHbM.mul heM)))
    exact aemeasurable_const.sub (hS.norm.pow_const 2)
  have hfM : AEMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
    have hrM : AEMeasurable (fun E : ℝ => r E) (volume.restrict (Ioi (0 : ℝ))) := heM.norm
    exact ((aemeasurable_const.sub hrM).div (aemeasurable_const.add hrM)).add
      (((aemeasurable_const.mul hrM).div (aemeasurable_const.sub (hrM.pow_const 2))).mul
        (aemeasurable_const.sub (aemeasurable_const.sub haM).sqrt))
  -- The nonlinear integrand is a.e. nonnegative and dominated by the boundary real part.
  have hf : ∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f E ∧ f E ≤ (Gb E).re := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hHb] with E hE hnorm
    have hr : 0 ≤ r E := norm_nonneg _
    have hr1 := her E hE
    obtain ⟨-, ha, -, -, hle, heq, -⟩ :=
      powerLaw_fabry_perot_and_reverse_triangle 1 (Hb E) (e E) norm_one hnorm hr1
    rw [heq] at hle
    refine ⟨?_, hle⟩
    have hT : 0 < 1 - r E ^ 2 := by nlinarith
    have hsqrt : 0 ≤ 1 - Real.sqrt (1 - a E) :=
      sub_nonneg.mpr (Real.sqrt_le_one.mpr (sub_le_self _ ha))
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hr1.le) (by positivity))
      (mul_nonneg (div_nonneg (by positivity) hT.le) hsqrt)
  intro E₀ γ hγ
  have hK (E : ℝ) : 0 ≤ poissonKernel E₀ γ E := by unfold poissonKernel; positivity
  have hKm : Continuous (poissonKernel E₀ γ) :=
    continuous_const.div (by fun_prop) (fun E => by positivity)
  have hdom : ∀ᵐ E : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      poissonKernel E₀ γ E * f E ≤ poissonKernel E₀ γ E * (Gb E).re :=
    hf.mono fun E hE => mul_le_mul_of_nonneg_left hE.2 (hK E)
  have hint : IntegrableOn (fun E => poissonKernel E₀ γ E * f E) (Ioi (0 : ℝ)) volume :=
    (hInt E₀ γ hγ).mono_nonneg (hKm.aestronglyMeasurable.mul hfM.aestronglyMeasurable)
      (hf.mono fun E hE => mul_nonneg (hK E) hE.1) hdom
  exact ⟨hint, (integral_mono_ae hint (hInt E₀ γ hγ) hdom).trans
    ((hLe E₀ γ hγ).trans (hG _ (by simpa using hγ)).2)⟩

end QuantumScattering

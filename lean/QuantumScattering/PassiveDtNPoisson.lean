-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import QuantumScattering.Defs
public import QuantumScattering.HerglotzPoisson
public import QuantumScattering.RiccatiBessel
public import QuantumScattering.FiniteRangeThermal
public import QuantumScattering.SharpPWaveAndLowT

/-!
# Shifted-Poisson Fatou Inequality and Passive DtN Derivation of Causal Bounds

Proves:
1. `herglotz_upperHalfPlane_ae_poisson_le`: For any holomorphic Herglotz function `h : ℂ → ℂ`
   on `ℂ₊` (`Im h ≥ 0`, `(Im h(iγ))/γ → 0`) admitting `a.e.` radial boundary limits `h_bdy` on
   `(0, ∞)` (with NO continuity up to `(0, ∞)` and NO assumed boundary integrability), applying
   `herglotz_upperHalfPlane_posAxis_poisson_le` to the shifted function `z ↦ h(z + i/(n+1))`
   and passing to the limit via Fatou's lemma yields `0 ≤ (h_bdy E).im` a.e.,
   `IntegrableOn (poissonKernel E₀ γ * Im h_bdy) (Ioi 0)`, and
   `∫ E in Ioi 0, poissonKernel E₀ γ E * (h_bdy E).im ≤ (h (E₀ + i γ)).im`.
2. `passiveDtN_causal_poisson_and_unitarity`: For any passive holomorphic partial-wave DtN
   function `F : ℂ → ℂ` on `ℂ₊` with `a.e.` radial boundary values `F_bdy` on `(0, ∞)`, derives
   exact unitarity (`0 ≤ a_ℓ ≤ 1`, `a_ℓ ≤ p_res ≤ 4` a.e.), the exact nonlinear Eq. (2.8)
   causal Poisson sum rule, the linear causal Poisson bounds, and thermal integrability.
3. `passiveDtN_highL_sharp_T0_ceiling`: Connects directly to `finiteRange_highL_sharp_T0_ceiling`
   to prove Eq. (2.13) for any passive holomorphic partial-wave DtN function `F` with `a.e.`
   radial boundary limits `F_bdy` on `(0, ∞)` (with zero assumed Poisson or unitarity hypotheses).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Nat Real BigOperators Topology
open Filter MeasureTheory Set

namespace QuantumScattering

/-! ### 1. Shifted-Poisson + Fatou inequality for `a.e.` radial boundary limits -/

/-- **Shifted-Poisson + Fatou Herglotz inequality on `(0, ∞)` (no `ContinuousOn` needed):**
For any holomorphic `h : ℂ → ℂ` on `ℂ₊` with `Im h ≥ 0`, `(Im h(iγ))/γ → 0`, and `a.e.` radial
boundary limits `h(E + iη) → h_bdy E` as `η → 0⁺` on `(0, ∞)`:
1. `0 ≤ (h_bdy E).im` for `a.e. E > 0`,
2. `E ↦ (h_bdy E).im` is `AEStronglyMeasurable` on `(0, ∞)`,
3. `E ↦ poissonKernel E₀ γ E * (h_bdy E).im` is `IntegrableOn (Ioi 0)` for all `E₀ ∈ ℝ`, `γ > 0`,
4. `∫ E in Ioi 0, poissonKernel E₀ γ E * (h_bdy E).im ≤ (h (E₀ + i γ)).im`. -/
theorem herglotz_upperHalfPlane_ae_poisson_le {h : ℂ → ℂ} {h_bdy : ℝ → ℂ}
    (hholo : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hpos : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im)
    (hslope : Tendsto (fun γ : ℝ => (h ((γ : ℂ) * Complex.I)).im / γ) atTop (𝓝 0))
    (hbdy : ∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun η : ℝ => h ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (h_bdy E))) :
    (∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ (h_bdy E).im) ∧
    AEStronglyMeasurable (fun E : ℝ => (h_bdy E).im) (volume.restrict (Ioi (0 : ℝ))) ∧
    (∀ E₀ γ : ℝ, 0 < γ →
      IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * (h_bdy E).im) (Ioi (0 : ℝ)) volume) ∧
    (∀ E₀ γ : ℝ, 0 < γ →
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (h_bdy E).im) ≤
        (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcont_UHP : ContinuousOn h {z : ℂ | 0 < z.im} := hholo.continuousOn
  have hseq0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact Eventually.of_forall fun n => show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity
  -- 1. Nonnegativity of Im h_bdy a.e.
  have hnn_ae : ∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ (h_bdy E).im := by
    filter_upwards [hbdy] with E hE
    have hE_im : Tendsto (fun η : ℝ => (h ((E : ℂ) + (η : ℂ) * Complex.I)).im)
        (𝓝[>] 0) (𝓝 (h_bdy E).im) :=
      (Complex.continuous_im.tendsto _).comp hE
    refine ge_of_tendsto hE_im ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact hpos _ (by simp [Complex.add_im, Complex.mul_im]; exact hη)
  -- 2. AEStronglyMeasurable of Im h_bdy via sequential limit of continuous shifted functions
  have hmeas_n : ∀ n : ℕ,
      AEStronglyMeasurable (fun E : ℝ =>
        (h ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)).im)
        (volume.restrict (Ioi (0 : ℝ))) := by
    intro n
    have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hcont_fn : Continuous (fun E : ℝ =>
        (h ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)).im) := by
      refine Complex.continuous_im.comp ?_
      refine continuous_iff_continuousAt.mpr fun E => ?_
      have hmem : (E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I ∈ {z : ℂ | 0 < z.im} := by
        show 0 < ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I).im
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
        exact hε
      have hlin : Continuous (fun x : ℝ => (x : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)
        (g := h) (hcont_UHP.continuousAt (hopen.mem_nhds hmem)) hlin.continuousAt
    exact hcont_fn.aestronglyMeasurable
  have hlim_ae : ∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun n : ℕ => (h ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)).im)
        atTop (𝓝 (h_bdy E).im) := by
    filter_upwards [hbdy] with E hE
    exact ((Complex.continuous_im.tendsto _).comp hE).comp hseq0
  have hmeas_bdy : AEStronglyMeasurable (fun E : ℝ => (h_bdy E).im)
      (volume.restrict (Ioi (0 : ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_n hlim_ae
  -- 3 & 4. Shifted Poisson bound for every ε > 0, then Fatou as ε_n = 1/(n+1) → 0⁺
  have hshift_bound : ∀ (ε : ℝ), 0 < ε → ∀ E₀ γ : ℝ, 0 < γ →
      IntegrableOn (fun E : ℝ =>
        poissonKernel E₀ γ E * (h ((E : ℂ) + (ε : ℂ) * Complex.I)).im) (Ioi (0 : ℝ)) volume ∧
      (∫ E in Ioi (0 : ℝ),
        poissonKernel E₀ γ E * (h ((E : ℂ) + (ε : ℂ) * Complex.I)).im) ≤
        (h ((E₀ : ℂ) + ((γ + ε : ℝ) : ℂ) * Complex.I)).im := by
    intro ε hε E₀ γ hγ
    let hε_fn : ℂ → ℂ := fun z => h (z + (ε : ℂ) * Complex.I)
    have hε_holo : DifferentiableOn ℂ hε_fn {z : ℂ | 0 < z.im} := by
      refine hholo.comp (differentiableOn_id.add (differentiableOn_const _)) fun z hz => ?_
      have hz' : 0 < z.im := hz
      show 0 < (z + (ε : ℂ) * Complex.I).im
      simp [Complex.add_im, Complex.mul_im]; linarith
    have hε_cont : ContinuousOn hε_fn {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} := by
      refine hcont_UHP.comp (continuousOn_id.add continuousOn_const) fun z hz => ?_
      show 0 < (z + (ε : ℂ) * Complex.I).im
      simp [Complex.add_im, Complex.mul_im]; linarith [hz.2]
    have hε_pos : ∀ z : ℂ, 0 < z.im → 0 ≤ (hε_fn z).im := fun z hz =>
      hpos _ (by simp [Complex.add_im, Complex.mul_im]; linarith)
    have hε_slope : Tendsto (fun t : ℝ => (hε_fn ((t : ℂ) * Complex.I)).im / t) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (h (((t + ε : ℝ) : ℂ) * Complex.I)).im / (t + ε))
          atTop (𝓝 0) :=
        hslope.comp (tendsto_id.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun t : ℝ => (t + ε) / t) atTop (𝓝 1) := by
        have : ∀ᶠ t : ℝ in atTop, (t + ε) / t = 1 + ε * t⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          field_simp [ht.ne']
        refine Tendsto.congr' (this.mono fun _ h => h.symm) ?_
        have hlim : Tendsto (fun t : ℝ => (1 : ℝ) + ε * t⁻¹) atTop (𝓝 (1 + ε * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
        simpa using hlim
      have hprod : Tendsto (fun t : ℝ =>
          ((h (((t + ε : ℝ) : ℂ) * Complex.I)).im / (t + ε)) * ((t + ε) / t)) atTop (𝓝 0) := by
        simpa using h1.mul h2
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htε : t + ε ≠ 0 := by linarith
      have harg : (t : ℂ) * Complex.I + (ε : ℂ) * Complex.I = ((t + ε : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      dsimp only [hε_fn]; rw [harg]
      field_simp [ht.ne', htε]
    have ⟨_, hint, hle⟩ := herglotz_upperHalfPlane_posAxis_poisson_le hε_holo hε_cont hε_pos hε_slope
    have hpt : (E₀ : ℂ) + (γ : ℂ) * Complex.I + (ε : ℂ) * Complex.I =
        (E₀ : ℂ) + ((γ + ε : ℝ) : ℂ) * Complex.I := by push_cast; ring
    refine ⟨hint E₀ γ hγ, ?_⟩
    simpa only [hε_fn, hpt] using hle E₀ γ hγ
  have hmain : ∀ E₀ γ : ℝ, 0 < γ →
      IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * (h_bdy E).im) (Ioi (0 : ℝ)) volume ∧
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (h_bdy E).im) ≤
        (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im := by
    intro E₀ γ hγ
    set μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    have hP_cont : Continuous (fun E : ℝ => poissonKernel E₀ γ E) := by
      unfold poissonKernel
      refine continuous_const.div ?_ (fun E => by positivity)
      exact ((continuous_id.sub continuous_const).pow 2).add continuous_const
    have hP_nn : ∀ E : ℝ, 0 ≤ poissonKernel E₀ γ E := fun E => by
      unfold poissonKernel; positivity
    let fn : ℕ → ℝ → ℝ := fun n E =>
      poissonKernel E₀ γ E * (h ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)).im
    let f : ℝ → ℝ := fun E => poissonKernel E₀ γ E * (h_bdy E).im
    have hfn_nn : ∀ n E, 0 ≤ fn n E := fun n E => by
      have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      refine mul_nonneg (hP_nn E) (hpos _ ?_)
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
      exact hε
    have hfn_aem : ∀ n : ℕ, AEMeasurable (fun E => ENNReal.ofReal (fn n E)) μI := fun n =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hP_cont.aestronglyMeasurable.mul (hmeas_n n)).aemeasurable)
    have hf_aesm : AEStronglyMeasurable f μI :=
      hP_cont.aestronglyMeasurable.mul hmeas_bdy
    have hf_nn : ∀ᵐ (E : ℝ) ∂μI, 0 ≤ f E := by
      filter_upwards [hnn_ae] with E hE
      exact mul_nonneg (hP_nn E) hE
    have hlim_fn : ∀ᵐ (E : ℝ) ∂μI,
        Tendsto (fun n : ℕ => ENNReal.ofReal (fn n E)) atTop (𝓝 (ENNReal.ofReal (f E))) := by
      filter_upwards [hlim_ae] with E hE
      exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul hE)
    have hlim_rhs : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (h ((E₀ : ℂ) + ((γ + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)).im)
        atTop (𝓝 (ENNReal.ofReal (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im)) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have hmem : (E₀ : ℂ) + (γ : ℂ) * Complex.I ∈ {z : ℂ | 0 < z.im} := by
        show 0 < ((E₀ : ℂ) + (γ : ℂ) * Complex.I).im
        simp [Complex.add_im, Complex.mul_im]; exact hγ
      have hpath : Tendsto (fun n : ℕ =>
          (E₀ : ℂ) + ((γ + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)
          atTop (𝓝 ((E₀ : ℂ) + (γ : ℂ) * Complex.I)) := by
        have h1 : Tendsto (fun n : ℕ => γ + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (γ + 0)) :=
          tendsto_const_nhds.add
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at h1
        exact tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp h1).mul tendsto_const_nhds)
      exact ((Complex.continuous_im.tendsto _).comp
        ((hcont_UHP.continuousAt (hopen.mem_nhds hmem)).tendsto.comp hpath))
    have hlint_le_n : ∀ n : ℕ,
        ∫⁻ E, ENNReal.ofReal (fn n E) ∂μI ≤
          ENNReal.ofReal (h ((E₀ : ℂ) + ((γ + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)).im := by
      intro n
      have ⟨hint_n, hle_n⟩ := hshift_bound (((n : ℝ) + 1)⁻¹) (by positivity) E₀ γ hγ
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall (hfn_nn n))]
      exact ENNReal.ofReal_le_ofReal hle_n
    have hfatou : ∫⁻ E, ENNReal.ofReal (f E) ∂μI ≤
        ENNReal.ofReal (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im := by
      have hcongr : ∫⁻ E, ENNReal.ofReal (f E) ∂μI =
          ∫⁻ E, liminf (fun n : ℕ => ENNReal.ofReal (fn n E)) atTop ∂μI := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim_fn] with E hE
        exact hE.liminf_eq.symm
      rw [hcongr]
      calc ∫⁻ E, liminf (fun n : ℕ => ENNReal.ofReal (fn n E)) atTop ∂μI
          ≤ liminf (fun n : ℕ => ∫⁻ E, ENNReal.ofReal (fn n E) ∂μI) atTop :=
            lintegral_liminf_le' hfn_aem
        _ ≤ liminf (fun n : ℕ => ENNReal.ofReal
              (h ((E₀ : ℂ) + ((γ + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)).im) atTop :=
            liminf_le_liminf (Eventually.of_forall hlint_le_n)
        _ = ENNReal.ofReal (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im := hlim_rhs.liminf_eq
    have hfin : HasFiniteIntegral f μI := by
      rw [HasFiniteIntegral]
      have hcongr_norm : ∫⁻ E, ‖f E‖ₑ ∂μI = ∫⁻ E, ENNReal.ofReal (f E) ∂μI := by
        refine lintegral_congr_ae ?_
        filter_upwards [hf_nn] with E hE
        rw [Real.eNorm_eq_ofReal hE]
      rw [hcongr_norm]
      exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
    have hint_f : IntegrableOn f (Ioi (0 : ℝ)) volume := ⟨hf_aesm, hfin⟩
    refine ⟨hint_f, ?_⟩
    have hval_nn : 0 ≤ (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im :=
      hpos _ (by simp [Complex.add_im, Complex.mul_im]; exact hγ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f hf_nn] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hval_nn).mp hfatou
  exact ⟨hnn_ae, hmeas_bdy, fun E₀ γ hγ => (hmain E₀ γ hγ).1, fun E₀ γ hγ => (hmain E₀ γ hγ).2⟩

/-! ### 2. Passive Holomorphic Partial-Wave DtN ⇒ Unitarity & Causal Poisson -/

/-- **General Passive Holomorphic Partial-Wave DtN Unitarity & Causal Poisson Theorem (Theorem 2.1(2)–(3)):**
For ANY `ℏ, R, μ > 0`, `ℓ : ℕ`, and ANY passive holomorphic interior DtN response function
`F : ℂ → ℂ` on `ℂ₊` (`DifferentiableOn ℂ F {z | 0 < z.im}`, `∀ z, 0 < z.im → 0 ≤ (F z).im`)
admitting `a.e.` radial boundary values `F(E + iη) → F_bdy E` as `η → 0⁺` on `(0, ∞)`, derives
exact unitarity (`0 ≤ a_ℓ ≤ 1`, `a_ℓ ≤ p_res ≤ 4` a.e.), `AEStronglyMeasurable`, the exact
nonlinear Eq. (2.8) and linear causal Poisson sum rules at all `(E₀, γ)` (`γ > 0`), and thermal
integrability at all `kBT > 0` — with ZERO assumed Poisson or unitarity hypotheses. -/
theorem passiveDtN_causal_poisson_and_unitarity
    (ℏ R μ : ℝ) (ℓ : ℕ) (hℏ : 0 < ℏ) (hR : 0 < R) (hμ : 0 < μ)
    (F : ℂ → ℂ) (F_bdy : ℝ → ℂ)
    (hF_holo : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hF_pos : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im)
    (hF_bdy : ∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun η : ℝ => F ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (F_bdy E))) :
    let k_R : ℝ → ℝ := fun E => Real.sqrt (2 * μ * E) / ℏ * R
    let H_bdy : ℝ → ℂ := fun E => -(F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ))⁻¹
    let a_ℓ : ℝ → ℝ := fun E =>
      4 * (F_bdy E).im * penetrability ℓ (k_R E) /
        ‖F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ)‖ ^ 2
    let p_res : ℝ → ℝ := fun E => 4 * penetrability ℓ (k_R E) * (H_bdy E).im
    (∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ a_ℓ E ∧ a_ℓ E ≤ 1 ∧ a_ℓ E ≤ p_res E ∧ p_res E ≤ 4) ∧
    AEStronglyMeasurable a_ℓ (volume.restrict (Ioi (0 : ℝ))) ∧
    AEStronglyMeasurable p_res (volume.restrict (Ioi (0 : ℝ))) ∧
    (∀ E₀ γ : ℝ, 0 < γ →
      let E : ℂ := (E₀ : ℂ) + (γ : ℂ) * Complex.I
      let k_E : ℂ := (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) ^ ((1 : ℂ) / 2)
      IntegrableOn (fun t => poissonKernel E₀ γ t *
        ((1 - Real.sqrt (1 - a_ℓ t)) / (2 * penetrability ℓ (k_R t)))) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        ((1 - Real.sqrt (1 - a_ℓ t)) / (2 * penetrability ℓ (k_R t)))) ≤
          (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im⁻¹ ∧
      IntegrableOn (fun t => poissonKernel E₀ γ t *
        (p_res t / penetrability ℓ (k_R t))) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        (p_res t / penetrability ℓ (k_R t))) ≤
          4 / (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im ∧
      IntegrableOn (fun t => poissonKernel E₀ γ t *
        (a_ℓ t / penetrability ℓ (k_R t))) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        (a_ℓ t / penetrability ℓ (k_R t))) ≤
          4 / (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im) ∧
    (∀ kBT : ℝ, 0 < kBT →
      IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * a_ℓ E) (Ioi 0) volume ∧
      IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p_res E) (Ioi 0) volume) := by
  intro k_R H_bdy a_ℓ p_res
  have hsqrt_re_pos : ∀ z : ℂ, 0 < z.im ∨ (0 < z.re ∧ 0 ≤ z.im) →
      0 < (z ^ ((1 : ℂ) / 2)).re ∧ 0 ≤ (z ^ ((1 : ℂ) / 2)).im ∧
      (0 < z.im → 0 < (z ^ ((1 : ℂ) / 2)).im) ∧ (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
    intro z hz
    have hz_ne : z ≠ 0 := by
      rcases hz with h | ⟨h, _⟩
      · intro h0; rw [h0, Complex.zero_im] at h; exact lt_irrefl _ h
      · intro h0; rw [h0, Complex.zero_re] at h; exact lt_irrefl _ h
    have hsq : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
      rw [Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_natCast_mul]
      have h1 : ((2 : ℕ) : ℂ) * (Complex.log z * ((1 : ℂ) / 2)) = Complex.log z := by push_cast; ring
      rw [h1, Complex.exp_log hz_ne]
    have harg_nn : 0 ≤ z.arg := by
      rcases hz with h | ⟨_, h⟩
      · exact Complex.arg_nonneg_iff.mpr h.le
      · exact Complex.arg_nonneg_iff.mpr h
    have harg_lt_pi : z.arg < Real.pi := by
      rcases hz with h | ⟨hre, him⟩
      · exact lt_of_le_of_ne (Complex.arg_le_pi z) (fun hpi => by
          have := Complex.arg_eq_pi_iff.mp hpi; linarith)
      · exact lt_of_le_of_ne (Complex.arg_le_pi z) (fun hpi => by
          have := Complex.arg_eq_pi_iff.mp hpi; linarith)
    have hcpow_eq : z ^ ((1 : ℂ) / 2) =
        ((Real.exp (Real.log ‖z‖ / 2) : ℝ) : ℂ) *
          (((Real.cos (z.arg / 2) : ℝ) : ℂ) + Complex.I * ((Real.sin (z.arg / 2) : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hz_ne]
      have hlog : Complex.log z * ((1 : ℂ) / 2) =
          ((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((z.arg / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [Complex.mul_re, Complex.log_re, Complex.log_im]; ring
        · simp [Complex.mul_im, Complex.log_re, Complex.log_im]; ring
      rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have hre_eq : (z ^ ((1 : ℂ) / 2)).re = Real.exp (Real.log ‖z‖ / 2) * Real.cos (z.arg / 2) := by
      rw [hcpow_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
    have him_eq : (z ^ ((1 : ℂ) / 2)).im = Real.exp (Real.log ‖z‖ / 2) * Real.sin (z.arg / 2) := by
      rw [hcpow_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
    have hcos_pos : 0 < Real.cos (z.arg / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin_nn : 0 ≤ Real.sin (z.arg / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    refine ⟨by rw [hre_eq]; positivity, by rw [him_eq]; positivity, fun hzim => ?_, hsq⟩
    have harg_pos : 0 < z.arg := by
      refine lt_of_le_of_ne harg_nn (Ne.symm fun h0 => ?_)
      have := Complex.arg_eq_zero_iff.mp h0; linarith
    have hsin_pos : 0 < Real.sin (z.arg / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [him_eq]; positivity
  set c_mass : ℝ := 2 * μ / ℏ ^ 2
  have hcm_pos : 0 < c_mass := by positivity
  set k_fn : ℂ → ℂ := fun E => ((c_mass : ℂ) * E) ^ ((1 : ℂ) / 2)
  set L_fn : ℂ → ℂ := fun E => exteriorLogDeriv ℓ (k_fn E * (R : ℂ))
  set H_fn : ℂ → ℂ := fun E => -(F E + L_fn E)⁻¹
  have hL_props : ∀ E : ℂ, (0 < E.im ∨ (0 < E.re ∧ 0 ≤ E.im)) →
      k_fn E * (R : ℂ) ≠ 0 ∧ riccatiH1 ℓ (k_fn E * (R : ℂ)) ≠ 0 ∧ 0 < (L_fn E).im := by
    intro E hE
    have hcE : 0 < ((c_mass : ℂ) * E).im ∨ (0 < ((c_mass : ℂ) * E).re ∧ 0 ≤ ((c_mass : ℂ) * E).im) := by
      rcases hE with h1 | ⟨h1, h2⟩
      · left; simp [Complex.mul_im]; positivity
      · right; exact ⟨by simp [Complex.mul_re]; positivity, by simp [Complex.mul_im]; positivity⟩
    have ⟨hre, _, him_pos, hsq⟩ := hsqrt_re_pos _ hcE
    have hz_re : 0 < (k_fn E * (R : ℂ)).re := by
      dsimp only [k_fn]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos hre hR
    have hz_ne : k_fn E * (R : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith
    refine ⟨hz_ne, ?_⟩
    rcases hE with hEim | ⟨hEre, hEim⟩
    · have hk_im : 0 < (k_fn E).im := him_pos (by simp [Complex.mul_im]; exact mul_pos hcm_pos hEim)
      have hG := exact_riccatiH1_exterior_green_identity R μ ℏ hR hμ hℏ ℓ E (k_fn E) hEim hsq hk_im
      exact ⟨hG.1, hG.2.2⟩
    · by_cases hEim0 : E.im = 0
      · have hE_eq : E = (E.re : ℂ) := Complex.ext rfl (by simp [hEim0])
        have hk_eq : k_fn E * (R : ℂ) = ((k_R E.re : ℝ) : ℂ) := by
          dsimp only [k_fn, k_R]; rw [hE_eq, ← Complex.ofReal_mul,
            show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (mul_nonneg hcm_pos.le hEre.le), ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul]
          congr 1; dsimp only [c_mass]
          have h1 : 2 * μ / ℏ ^ 2 * E.re = (2 * μ * E.re) / ℏ ^ 2 := by ring
          rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hℏ.le]; simp only [Complex.ofReal_re]
        have hkR_pos : 0 < k_R E.re := by dsimp only [k_R]; positivity
        dsimp only [L_fn]; rw [hk_eq]
        refine ⟨riccatiH1_ofReal_ne_zero ℓ hkR_pos.ne', ?_⟩
        rw [exteriorLogDeriv_ofReal_im ℓ hkR_pos]
        exact ((nicholson_penetrability_bounds ℓ).1 _ hkR_pos).2.2.1
      · have hEim_pos : 0 < E.im := lt_of_le_of_ne hEim (Ne.symm hEim0)
        have hk_im : 0 < (k_fn E).im := him_pos (by simp [Complex.mul_im]; exact mul_pos hcm_pos hEim_pos)
        have hG := exact_riccatiH1_exterior_green_identity R μ ℏ hR hμ hℏ ℓ E (k_fn E) hEim_pos hsq hk_im
        exact ⟨hG.1, hG.2.2⟩
  have hreal_k : ∀ E : ℝ, 0 < E → k_fn (E : ℂ) * (R : ℂ) = ((k_R E : ℝ) : ℂ) := fun E hE => by
    dsimp only [k_fn, k_R]
    rw [← Complex.ofReal_mul,
        show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (mul_nonneg hcm_pos.le hE.le), ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul]
    congr 1; dsimp only [c_mass]
    have h1 : 2 * μ / ℏ ^ 2 * E = (2 * μ * E) / ℏ ^ 2 := by ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hℏ.le]
  have hcont_k : ContinuousOn k_fn {E : ℂ | 0 < E.re ∧ 0 ≤ E.im} := by
    refine ContinuousOn.comp (t := Complex.slitPlane)
      (fun w hw => (Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.continuousAt.continuousWithinAt)
      (continuousOn_const.mul continuousOn_id) (fun E hE => ?_)
    exact Or.inl (by simp [Complex.mul_re]; exact mul_pos hcm_pos hE.1)
  have hdiff_k : DifferentiableOn ℂ k_fn {E : ℂ | 0 < E.im} := by
    intro E hE
    have hmem : (c_mass : ℂ) * E ∈ Complex.slitPlane :=
      Or.inr (by simp [Complex.mul_im]; exact ⟨hcm_pos.ne', hE.ne'⟩)
    have hlin : HasDerivAt (fun z : ℂ => (c_mass : ℂ) * z) (c_mass : ℂ) E := by
      simpa using (hasDerivAt_id E).const_mul (c_mass : ℂ)
    exact (hlin.cpow_const hmem).differentiableAt.differentiableWithinAt
  have hdiff_L_at : ∀ z : ℂ, z ≠ 0 → riccatiH1 ℓ z ≠ 0 →
      DifferentiableAt ℂ (exteriorLogDeriv ℓ) z := by
    intro z hz hH1
    have hd1 : DifferentiableAt ℂ (riccatiH1 ℓ) z := (hasDerivAt_riccatiH1 ℓ hz).differentiableAt
    have hd2 : DifferentiableAt ℂ (riccatiH1Deriv ℓ) z := (hasDerivAt_riccatiH1Deriv ℓ hz).differentiableAt
    change DifferentiableAt ℂ (fun w => w * riccatiH1Deriv ℓ w / riccatiH1 ℓ w) z
    exact (differentiableAt_id.mul hd2).div hd1 hH1
  have hdiff_L : DifferentiableOn ℂ L_fn {E : ℂ | 0 < E.im} := by
    intro E hE
    have ⟨hz_ne, hH1_ne, _⟩ := hL_props E (Or.inl hE)
    have hkR_d : DifferentiableWithinAt ℂ (fun w => k_fn w * (R : ℂ)) {w : ℂ | 0 < w.im} E :=
      (hdiff_k E hE).mul_const (R : ℂ)
    exact (hdiff_L_at _ hz_ne hH1_ne).comp_differentiableWithinAt E hkR_d
  have hcont_L_real : ContinuousOn L_fn {E : ℂ | 0 < E.re ∧ 0 ≤ E.im} := by
    intro E hE
    have ⟨hz_ne, hH1_ne, _⟩ := hL_props E (Or.inr hE)
    have hkR_c : ContinuousWithinAt (fun w => k_fn w * (R : ℂ)) {w : ℂ | 0 < w.re ∧ 0 ≤ w.im} E :=
      (hcont_k E hE).mul continuousWithinAt_const
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => k_fn w * (R : ℂ))
      (g := exteriorLogDeriv ℓ) (hdiff_L_at _ hz_ne hH1_ne).continuousAt hkR_c
  have hH_im_bounds : ∀ E : ℂ, 0 < E.im →
      F E + L_fn E ≠ 0 ∧ 0 < (H_fn E).im ∧ (H_fn E).im ≤ (L_fn E).im⁻¹ := by
    intro E hE
    have ⟨_, _, hLim⟩ := hL_props E (Or.inl hE)
    have hFim := hF_pos E hE
    set w : ℂ := F E + L_fn E
    have hw_im : 0 < w.im := by dsimp only [w]; rw [Complex.add_im]; linarith
    have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw_im; exact lt_irrefl _ hw_im
    have hHim : (H_fn E).im = w.im / ‖w‖ ^ 2 := by
      dsimp only [H_fn]; change (-w⁻¹).im = _
      rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]; ring
    have hw_sq_ge : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg w.re]
    have hw_im_ge : (L_fn E).im ≤ w.im := by dsimp only [w]; rw [Complex.add_im]; linarith
    refine ⟨hw_ne, by rw [hHim]; positivity, ?_⟩
    rw [hHim, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))]
    calc w.im = w.im ^ 2 * w.im⁻¹ := by field_simp [hw_im.ne']
      _ ≤ ‖w‖ ^ 2 * (L_fn E).im⁻¹ := by
        refine mul_le_mul hw_sq_ge ((inv_le_inv₀ hw_im hLim).mpr hw_im_ge) (inv_nonneg.mpr hw_im.le) (sq_nonneg _)
      _ = (L_fn E).im⁻¹ * ‖w‖ ^ 2 := mul_comm _ _
  have hdiff_H : DifferentiableOn ℂ H_fn {E : ℂ | 0 < E.im} := by
    intro E hE
    have ⟨hw_ne, _, _⟩ := hH_im_bounds E hE
    exact ((hF_holo E hE).add (hdiff_L E hE)).inv hw_ne |>.neg
  have hpos_H : ∀ E : ℂ, 0 < E.im → 0 ≤ (H_fn E).im := fun E hE => (hH_im_bounds E hE).2.1.le
  have hslope_H : Tendsto (fun γ : ℝ => (H_fn ((γ : ℂ) * Complex.I)).im / γ) atTop (𝓝 0) := by
    have hR_eff : 0 < Real.sqrt (2 * μ) / ℏ * R := by positivity
    have hL_top := (tendsto_exteriorLogDeriv_im_atTop ℓ hR_eff).2
    have hscale : ∀ γ : ℝ, 0 < γ →
        k_fn ((γ : ℂ) * Complex.I) * (R : ℂ) =
          (((Real.sqrt (γ / 2) : ℝ) : ℂ) * (1 + Complex.I)) *
            ((Real.sqrt (2 * μ) / ℏ * R : ℝ) : ℂ) := by
      intro γ hγ
      set z : ℂ := ((γ : ℂ) * Complex.I)
      have hcz_im : 0 < ((c_mass : ℂ) * z).im := by
        simp [z, Complex.mul_im]; exact mul_pos hcm_pos hγ
      have ⟨hre, _, _, hsq⟩ := hsqrt_re_pos _ (Or.inl hcz_im)
      set w0 : ℂ := ((Real.sqrt (γ / 2) : ℝ) : ℂ) * (1 + Complex.I) *
          ((Real.sqrt (2 * μ) / ℏ : ℝ) : ℂ)
      have hw0_sq : w0 ^ 2 = (c_mass : ℂ) * z := by
        dsimp only [w0, z, c_mass]
        have h1I : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
        have hsq1 : ((Real.sqrt (γ / 2) : ℝ) : ℂ) ^ 2 = ((γ / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
        have hsq2 : ((Real.sqrt (2 * μ) / ℏ : ℝ) : ℂ) ^ 2 = ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by positivity)]
        calc (((Real.sqrt (γ / 2) : ℝ) : ℂ) * (1 + Complex.I) * ((Real.sqrt (2 * μ) / ℏ : ℝ) : ℂ)) ^ 2
            = ((Real.sqrt (γ / 2) : ℝ) : ℂ) ^ 2 * (1 + Complex.I) ^ 2 *
                ((Real.sqrt (2 * μ) / ℏ : ℝ) : ℂ) ^ 2 := by ring
          _ = ((γ / 2 : ℝ) : ℂ) * (2 * Complex.I) * ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) := by rw [hsq1, h1I, hsq2]
          _ = ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * ((γ : ℂ) * Complex.I) := by push_cast; ring
      have hdiff0 : (k_fn z - w0) * (k_fn z + w0) = 0 := by
        have : (k_fn z - w0) * (k_fn z + w0) = (k_fn z) ^ 2 - w0 ^ 2 := by ring
        rw [this, hsq, hw0_sq, sub_self]
      have hsum_ne : k_fn z + w0 ≠ 0 := by
        intro h0
        have hw0_re : 0 < w0.re := by
          have heq : w0.re = Real.sqrt (γ / 2) * (Real.sqrt (2 * μ) / ℏ) := by
            dsimp only [w0]
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                Complex.add_re, Complex.one_re, Complex.I_re, add_zero, mul_one]
          rw [heq]; positivity
        have := congrArg Complex.re h0
        rw [Complex.add_re, Complex.zero_re] at this; linarith
      have hk_eq_w0 : k_fn z = w0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right hsum_ne)
      rw [hk_eq_w0]; dsimp only [w0]; push_cast; ring
    refine squeeze_zero' ?_ ?_ hL_top
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      have hγ_im : 0 < ((γ : ℂ) * Complex.I).im := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero]
        exact hγ
      exact div_nonneg (hpos_H _ hγ_im) hγ.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      have hγ_im : 0 < ((γ : ℂ) * Complex.I).im := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero]
        exact hγ
      have hle := (hH_im_bounds _ hγ_im).2.2
      dsimp only [L_fn] at hle
      rw [hscale γ hγ] at hle
      exact div_le_div_of_nonneg_right hle hγ.le
  have hFbdy_nn : ∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ (F_bdy E).im := by
    filter_upwards [hF_bdy] with E hE
    refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp hE) ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact hF_pos _ (by simp [Complex.add_im, Complex.mul_im]; exact hη)
  have hH_bdy_lim : ∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun η : ℝ => H_fn ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (H_bdy E)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hF_bdy, hFbdy_nn] with E hE hFE hFnn
    have hE_pos : 0 < E := hE
    have hpath : Tendsto (fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 < z.re ∧ 0 ≤ z.im}] (E : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (tendsto_const_nhds (x := (E : ℂ))).add
          (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact ⟨by simp [Complex.add_re, Complex.mul_re]; exact hE_pos,
               by simp [Complex.add_im, Complex.mul_im]; exact hη.le⟩
    have hL_lim : Tendsto (fun η : ℝ => L_fn ((E : ℂ) + (η : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (exteriorLogDeriv ℓ (k_R E : ℂ))) := by
      have h1 := (hcont_L_real (E : ℂ) ⟨by simp [hE_pos], by simp⟩).tendsto.comp hpath
      change Tendsto (fun η : ℝ => L_fn ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (L_fn (E : ℂ))) at h1
      have hEq : L_fn (E : ℂ) = exteriorLogDeriv ℓ (k_R E : ℂ) := by
        dsimp only [L_fn]; rw [hreal_k E hE_pos]
      rwa [hEq] at h1
    have hLim_pos : 0 < (exteriorLogDeriv ℓ (k_R E : ℂ)).im := by
      have hkR_pos : 0 < k_R E := by dsimp only [k_R]; positivity
      rw [exteriorLogDeriv_ofReal_im ℓ hkR_pos]
      exact ((nicholson_penetrability_bounds ℓ).1 _ hkR_pos).2.2.1
    have hden_ne : F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      rw [Complex.add_im, Complex.zero_im] at this; linarith
    exact ((hFE.add hL_lim).inv₀ hden_ne).neg
  have ⟨_, hHbdy_meas, hHbdy_int, hHbdy_le⟩ :=
    herglotz_upperHalfPlane_ae_poisson_le hdiff_H hpos_H hslope_H hH_bdy_lim
  have hFbdy_meas : AEStronglyMeasurable F_bdy (volume.restrict (Ioi (0 : ℝ))) := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hseq0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n => show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity)
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (n : ℕ) (E : ℝ) => F ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)) ?_ ?_
    · intro n
      have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hcont_n : Continuous (fun E : ℝ =>
          F ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)) := by
        refine continuous_iff_continuousAt.mpr fun E => ?_
        have hmem : (E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I ∈ {z : ℂ | 0 < z.im} := by
          show 0 < ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I).im
          simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
          exact hε
        have hlin : Continuous (fun x : ℝ => (x : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.add continuous_const
        exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)
          (g := F) (hF_holo.continuousOn.continuousAt (hopen.mem_nhds hmem)) hlin.continuousAt
      exact hcont_n.aestronglyMeasurable
    · filter_upwards [hF_bdy] with E hE
      exact hE.comp hseq0
  have hkR_cont : ContinuousOn k_R (Ioi (0 : ℝ)) := by
    dsimp only [k_R]; fun_prop
  have hP_cont : ContinuousOn (fun E => penetrability ℓ (k_R E)) (Ioi (0 : ℝ)) := by
    intro E hE
    have hE_pos : 0 < E := hE
    have hkR_pos : 0 < k_R E := by dsimp only [k_R]; positivity
    have hN_pos : 0 < nicholsonPoly ℓ (k_R E) := by
      have hbd := ((nicholson_penetrability_bounds ℓ).1 (k_R E) hkR_pos).2.2.1
      unfold penetrability at hbd
      exact (div_pos_iff_of_pos_left hkR_pos).mp hbd
    have hN_cont : ContinuousAt (nicholsonPoly ℓ) (k_R E) := by
      have hN_on : ContinuousOn (nicholsonPoly ℓ) (Ioi (0 : ℝ)) := by
        unfold nicholsonPoly
        have hsum : ∀ s : Finset ℕ, ContinuousOn (fun z : ℝ => ∑ m ∈ s,
            ((Nat.factorial (ℓ + m) : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (ℓ - m) : ℝ))) *
            ((Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) * (2 * z) ^ (2 * m)))) (Ioi (0 : ℝ)) := by
          intro s; refine Finset.induction_on s ?_ ?_
          · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ioi (0 : ℝ)))
          · intro a s' ha ih
            have hterm : ContinuousOn (fun z : ℝ =>
                ((Nat.factorial (ℓ + a) : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial (ℓ - a) : ℝ))) *
                ((Nat.factorial (2 * a) : ℝ) / ((Nat.factorial a : ℝ) * (2 * z) ^ (2 * a)))) (Ioi (0 : ℝ)) :=
              continuousOn_const.mul (continuousOn_const.div
                (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).pow _))
                (fun z hz => by have hz_pos : 0 < z := hz; positivity))
            have hadd := hterm.add ih
            exact hadd.congr fun z _ => by simp [Finset.sum_insert ha]
        exact hsum (Finset.range (ℓ + 1))
      exact hN_on.continuousAt (isOpen_Ioi.mem_nhds hkR_pos)
    have hP_at : ContinuousAt (penetrability ℓ) (k_R E) :=
      continuousAt_id.div hN_cont hN_pos.ne'
    exact hP_at.comp_continuousWithinAt (hkR_cont E hE)
  have hL_real_cont : ContinuousOn (fun E : ℝ => exteriorLogDeriv ℓ (k_R E : ℂ)) (Ioi (0 : ℝ)) := by
    intro E hE
    have hE_pos : 0 < E := hE
    have hkR_pos : 0 < k_R E := by dsimp only [k_R]; positivity
    have hz_ne : (k_R E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkR_pos.ne'
    have hH1_ne : riccatiH1 ℓ (k_R E : ℂ) ≠ 0 := riccatiH1_ofReal_ne_zero ℓ hkR_pos.ne'
    have hcomp : ContinuousWithinAt (fun x : ℝ => (k_R x : ℂ)) (Ioi (0 : ℝ)) E :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hkR_cont E hE)
    exact ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ => (k_R x : ℂ))
      (g := exteriorLogDeriv ℓ) (hdiff_L_at _ hz_ne hH1_ne).continuousAt hcomp
  have ha_meas : AEStronglyMeasurable a_ℓ (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : AEStronglyMeasurable (fun E => (F_bdy E).im) (volume.restrict (Ioi (0 : ℝ))) :=
      Complex.continuous_im.comp_aestronglyMeasurable hFbdy_meas
    have h2 : AEStronglyMeasurable (fun E => penetrability ℓ (k_R E)) (volume.restrict (Ioi (0 : ℝ))) :=
      hP_cont.aestronglyMeasurable measurableSet_Ioi
    have h3 : AEStronglyMeasurable (fun E => ‖F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ)‖ ^ 2)
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((hFbdy_meas.add (hL_real_cont.aestronglyMeasurable measurableSet_Ioi)).norm).pow 2
    have heq : a_ℓ = fun E => (4 * (F_bdy E).im * penetrability ℓ (k_R E)) *
        (‖F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ)‖ ^ 2)⁻¹ := by
      ext E; dsimp only [a_ℓ]; rw [div_eq_mul_inv]
    rw [heq]
    exact ((aestronglyMeasurable_const.mul h1).mul h2).mul h3.aemeasurable.inv.aestronglyMeasurable
  have hpres_meas : AEStronglyMeasurable p_res (volume.restrict (Ioi (0 : ℝ))) := by
    have h2 : AEStronglyMeasurable (fun E => penetrability ℓ (k_R E)) (volume.restrict (Ioi (0 : ℝ))) :=
      hP_cont.aestronglyMeasurable measurableSet_Ioi
    exact (aestronglyMeasurable_const.mul h2).mul hHbdy_meas
  have hunit_ae : ∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ a_ℓ E ∧ a_ℓ E ≤ 1 ∧ a_ℓ E ≤ p_res E ∧ p_res E ≤ 4 ∧
      (1 - Real.sqrt (1 - a_ℓ E)) / (2 * penetrability ℓ (k_R E)) ≤ (H_bdy E).im ∧
      p_res E / penetrability ℓ (k_R E) = 4 * (H_bdy E).im ∧
      a_ℓ E / penetrability ℓ (k_R E) ≤ 4 * (H_bdy E).im := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hFbdy_nn] with E hE hFnn
    have hE_pos : 0 < E := hE
    have hkR_pos : 0 < k_R E := by dsimp only [k_R]; positivity
    have hP_pos : 0 < penetrability ℓ (k_R E) := ((nicholson_penetrability_bounds ℓ).1 _ hkR_pos).2.2.1
    have hLim : (exteriorLogDeriv ℓ (k_R E : ℂ)).im = penetrability ℓ (k_R E) :=
      exteriorLogDeriv_ofReal_im ℓ hkR_pos
    set w : ℂ := F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ)
    have hw_im : w.im = (F_bdy E).im + penetrability ℓ (k_R E) := by
      dsimp only [w]; rw [Complex.add_im, hLim]
    have hw_im_pos : 0 < w.im := by rw [hw_im]; linarith
    have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw_im_pos; exact lt_irrefl _ hw_im_pos
    have hnsq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hw_ge : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg w.re]
    have hHim : (H_bdy E).im = w.im / ‖w‖ ^ 2 := by
      dsimp only [H_bdy]; change (-w⁻¹).im = _
      rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]; ring
    have ha_nn : 0 ≤ a_ℓ E := by
      dsimp only [a_ℓ]; exact div_nonneg (by positivity) hnsq_pos.le
    have ha_le1 : a_ℓ E ≤ 1 := by
      dsimp only [a_ℓ]; rw [div_le_one hnsq_pos]
      have h4 : 4 * (F_bdy E).im * penetrability ℓ (k_R E) ≤ w.im ^ 2 := by
        rw [hw_im]; nlinarith [sq_nonneg ((F_bdy E).im - penetrability ℓ (k_R E))]
      exact h4.trans hw_ge
    have ha_le_pres : a_ℓ E ≤ p_res E := by
      dsimp only [a_ℓ, p_res]; rw [hHim, hw_im]
      rw [show 4 * penetrability ℓ (k_R E) * (((F_bdy E).im + penetrability ℓ (k_R E)) / ‖w‖ ^ 2) =
        (4 * (F_bdy E).im * penetrability ℓ (k_R E) + 4 * (penetrability ℓ (k_R E)) ^ 2) / ‖w‖ ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (penetrability ℓ (k_R E))]) hnsq_pos.le
    have hpres_le4 : p_res E ≤ 4 := by
      dsimp only [p_res]; rw [hHim]
      rw [show 4 * penetrability ℓ (k_R E) * (w.im / ‖w‖ ^ 2) =
        (4 * penetrability ℓ (k_R E) * w.im) / ‖w‖ ^ 2 by ring, div_le_iff₀ hnsq_pos]
      have hle : penetrability ℓ (k_R E) ≤ w.im := by rw [hw_im]; linarith
      nlinarith [hw_ge, hP_pos]
    have hpres_div : p_res E / penetrability ℓ (k_R E) = 4 * (H_bdy E).im := by
      dsimp only [p_res]; field_simp [hP_pos.ne']
    have ha_div : a_ℓ E / penetrability ℓ (k_R E) ≤ 4 * (H_bdy E).im := by
      rw [← hpres_div]; exact div_le_div_of_nonneg_right ha_le_pres hP_pos.le
    have hnonlin : (1 - Real.sqrt (1 - a_ℓ E)) / (2 * penetrability ℓ (k_R E)) ≤ (H_bdy E).im := by
      set x := penetrability ℓ (k_R E) * (H_bdy E).im
      have hx_eq : x = penetrability ℓ (k_R E) * w.im / ‖w‖ ^ 2 := by dsimp only [x]; rw [hHim]; ring
      have h12x : 1 - 2 * x ≤ Real.sqrt (1 - a_ℓ E) := by
        by_cases hhalf : 1 - 2 * x ≤ 0
        · exact hhalf.trans (Real.sqrt_nonneg _)
        · push Not at hhalf
          rw [← Real.sqrt_sq hhalf.le]
          refine Real.sqrt_le_sqrt ?_
          have hsub : a_ℓ E ≤ 4 * x * (1 - x) := by
            dsimp only [a_ℓ]; rw [hx_eq]
            have hdiff : 4 * (penetrability ℓ (k_R E) * w.im / ‖w‖ ^ 2) *
                (1 - penetrability ℓ (k_R E) * w.im / ‖w‖ ^ 2) -
                4 * (F_bdy E).im * penetrability ℓ (k_R E) / ‖w‖ ^ 2 =
                4 * (penetrability ℓ (k_R E)) ^ 2 * (‖w‖ ^ 2 - w.im ^ 2) / ‖w‖ ^ 4 := by
              rw [hw_im]; field_simp [hnsq_pos.ne']; ring
            linarith [show 0 ≤ 4 * (penetrability ℓ (k_R E)) ^ 2 * (‖w‖ ^ 2 - w.im ^ 2) / ‖w‖ ^ 4 by
              exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hw_ge)) (by positivity)]
          nlinarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * penetrability ℓ (k_R E))]
      dsimp only [x] at h12x; linarith
    exact ⟨ha_nn, ha_le1, ha_le_pres, hpres_le4, hnonlin, hpres_div, ha_div⟩
  have hpoisson : ∀ E₀ γ : ℝ, 0 < γ →
      let E : ℂ := (E₀ : ℂ) + (γ : ℂ) * Complex.I
      let k_E : ℂ := (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * E) ^ ((1 : ℂ) / 2)
      IntegrableOn (fun t => poissonKernel E₀ γ t *
        ((1 - Real.sqrt (1 - a_ℓ t)) / (2 * penetrability ℓ (k_R t)))) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        ((1 - Real.sqrt (1 - a_ℓ t)) / (2 * penetrability ℓ (k_R t)))) ≤
          (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im⁻¹ ∧
      IntegrableOn (fun t => poissonKernel E₀ γ t *
        (p_res t / penetrability ℓ (k_R t))) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        (p_res t / penetrability ℓ (k_R t))) ≤
          4 / (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im ∧
      IntegrableOn (fun t => poissonKernel E₀ γ t *
        (a_ℓ t / penetrability ℓ (k_R t))) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        (a_ℓ t / penetrability ℓ (k_R t))) ≤
          4 / (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im := by
    intro E₀ γ hγ E k_E
    have hP_cont_K : Continuous (fun t : ℝ => poissonKernel E₀ γ t) := by
      unfold poissonKernel
      refine continuous_const.div ?_ (fun t => by positivity)
      exact ((continuous_id.sub continuous_const).pow 2).add continuous_const
    have hP_nn : ∀ t : ℝ, 0 ≤ poissonKernel E₀ γ t := fun t => by unfold poissonKernel; positivity
    have hE_im : 0 < E.im := by simp [E, Complex.add_im, Complex.mul_im]; exact hγ
    have hH_le_L : (H_fn E).im ≤ (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im⁻¹ :=
      (hH_im_bounds E hE_im).2.2
    have hHbdy_int_E := hHbdy_int E₀ γ hγ
    have hHbdy_le_E := (hHbdy_le E₀ γ hγ).trans hH_le_L
    have hP_meas : AEStronglyMeasurable (fun t => penetrability ℓ (k_R t))
        (volume.restrict (Ioi (0 : ℝ))) := hP_cont.aestronglyMeasurable measurableSet_Ioi
    have hnl_aesm : AEStronglyMeasurable (fun t => poissonKernel E₀ γ t *
        ((1 - Real.sqrt (1 - a_ℓ t)) / (2 * penetrability ℓ (k_R t))))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have heq : (fun t => poissonKernel E₀ γ t * ((1 - Real.sqrt (1 - a_ℓ t)) / (2 * penetrability ℓ (k_R t)))) =
          fun t => poissonKernel E₀ γ t * ((1 - Real.sqrt (1 - a_ℓ t)) * (2 * penetrability ℓ (k_R t))⁻¹) := by
        ext t; rw [div_eq_mul_inv]
      rw [heq]
      refine hP_cont_K.aestronglyMeasurable.mul ?_
      refine (aestronglyMeasurable_const.sub ?_).mul (aestronglyMeasurable_const.mul hP_meas).aemeasurable.inv.aestronglyMeasurable
      exact Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub ha_meas)
    have hnl_int : IntegrableOn (fun t => poissonKernel E₀ γ t *
        ((1 - Real.sqrt (1 - a_ℓ t)) / (2 * penetrability ℓ (k_R t)))) (Ioi 0) volume := by
      refine hHbdy_int_E.mono' hnl_aesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hunit_ae] with t ht hu
      have hkR_pos : 0 < k_R t := by dsimp only [k_R]; have : 0 < t := ht; positivity
      have hP_pos : 0 < penetrability ℓ (k_R t) := ((nicholson_penetrability_bounds ℓ).1 _ hkR_pos).2.2.1
      have h1a : 1 - a_ℓ t ≤ 1 := by linarith [hu.1]
      have hsq_le1 : Real.sqrt (1 - a_ℓ t) ≤ 1 :=
        (Real.sqrt_le_sqrt h1a).trans (by rw [Real.sqrt_one])
      have hnum_nn : 0 ≤ 1 - Real.sqrt (1 - a_ℓ t) := sub_nonneg.mpr hsq_le1
      have hnn : 0 ≤ poissonKernel E₀ γ t * ((1 - Real.sqrt (1 - a_ℓ t)) / (2 * penetrability ℓ (k_R t))) :=
        mul_nonneg (hP_nn t) (div_nonneg hnum_nn (by positivity))
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left hu.2.2.2.2.1 (hP_nn t)
    have hnl_le : (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t *
        ((1 - Real.sqrt (1 - a_ℓ t)) / (2 * penetrability ℓ (k_R t)))) ≤
          (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im⁻¹ := by
      refine (integral_mono_ae hnl_int hHbdy_int_E ?_).trans hHbdy_le_E
      filter_upwards [hunit_ae] with t hu
      exact mul_le_mul_of_nonneg_left hu.2.2.2.2.1 (hP_nn t)
    have h4int : IntegrableOn (fun t => (4 : ℝ) * (poissonKernel E₀ γ t * (H_bdy t).im)) (Ioi 0) volume :=
      hHbdy_int_E.const_mul 4
    have hpres_eq_ae : (fun t => poissonKernel E₀ γ t * (p_res t / penetrability ℓ (k_R t))) =ᵐ[volume.restrict (Ioi 0)]
        (fun t => (4 : ℝ) * (poissonKernel E₀ γ t * (H_bdy t).im)) := by
      filter_upwards [hunit_ae] with t hu
      rw [hu.2.2.2.2.2.1]; ring
    have hpres_int : IntegrableOn (fun t => poissonKernel E₀ γ t * (p_res t / penetrability ℓ (k_R t))) (Ioi 0) volume :=
      h4int.congr hpres_eq_ae.symm
    have hpres_le : (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t * (p_res t / penetrability ℓ (k_R t))) ≤
        4 / (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im := by
      rw [integral_congr_ae hpres_eq_ae, integral_const_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hHbdy_le_E (by norm_num)
    have ha_aesm : AEStronglyMeasurable (fun t => poissonKernel E₀ γ t * (a_ℓ t / penetrability ℓ (k_R t)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have heq : (fun t => poissonKernel E₀ γ t * (a_ℓ t / penetrability ℓ (k_R t))) =
          fun t => poissonKernel E₀ γ t * (a_ℓ t * (penetrability ℓ (k_R t))⁻¹) := by
        ext t; rw [div_eq_mul_inv]
      rw [heq]
      exact hP_cont_K.aestronglyMeasurable.mul (ha_meas.mul hP_meas.aemeasurable.inv.aestronglyMeasurable)
    have ha_int : IntegrableOn (fun t => poissonKernel E₀ γ t * (a_ℓ t / penetrability ℓ (k_R t))) (Ioi 0) volume := by
      refine h4int.mono' ha_aesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hunit_ae] with t ht hu
      have hkR_pos : 0 < k_R t := by dsimp only [k_R]; have : 0 < t := ht; positivity
      have hP_pos : 0 < penetrability ℓ (k_R t) := ((nicholson_penetrability_bounds ℓ).1 _ hkR_pos).2.2.1
      have hnn : 0 ≤ poissonKernel E₀ γ t * (a_ℓ t / penetrability ℓ (k_R t)) :=
        mul_nonneg (hP_nn t) (div_nonneg hu.1 hP_pos.le)
      rw [Real.norm_of_nonneg hnn]
      calc poissonKernel E₀ γ t * (a_ℓ t / penetrability ℓ (k_R t))
          ≤ poissonKernel E₀ γ t * (4 * (H_bdy t).im) := mul_le_mul_of_nonneg_left hu.2.2.2.2.2.2 (hP_nn t)
        _ = 4 * (poissonKernel E₀ γ t * (H_bdy t).im) := by ring
    have ha_le : (∫ t in Ioi (0 : ℝ), poissonKernel E₀ γ t * (a_ℓ t / penetrability ℓ (k_R t))) ≤
        4 / (exteriorLogDeriv ℓ (k_E * (R : ℂ))).im := by
      refine (integral_mono_ae ha_int hpres_int ?_).trans hpres_le
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hunit_ae] with t ht hu
      have hkR_pos : 0 < k_R t := by dsimp only [k_R]; have : 0 < t := ht; positivity
      have hP_pos : 0 < penetrability ℓ (k_R t) := ((nicholson_penetrability_bounds ℓ).1 _ hkR_pos).2.2.1
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu.2.2.1 hP_pos.le) (hP_nn t)
    exact ⟨hnl_int, hnl_le, hpres_int, hpres_le, ha_int, ha_le⟩
  have htherm_int : ∀ kBT : ℝ, 0 < kBT →
      IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * a_ℓ E) (Ioi 0) volume ∧
      IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p_res E) (Ioi 0) volume := by
    intro kBT hkBT
    have hβ : 0 < kBT⁻¹ := inv_pos.mpr hkBT
    have htw_int : IntegrableOn (fun E => thermalWeight (kBT⁻¹) E) (Ioi 0) volume := by
      unfold thermalWeight
      exact (integrableOn_exp_mul_Ioi (by linarith : -(kBT⁻¹) < 0) 0).const_mul (kBT⁻¹)
    have htw_cont : Continuous (fun E => thermalWeight (kBT⁻¹) E) := by
      unfold thermalWeight; fun_prop
    have htw_nn : ∀ E, 0 ≤ thermalWeight (kBT⁻¹) E := fun E => by unfold thermalWeight; positivity
    refine ⟨(htw_int.const_mul 1).mono' (htw_cont.aestronglyMeasurable.mul ha_meas) ?_,
            (htw_int.const_mul 4).mono' (htw_cont.aestronglyMeasurable.mul hpres_meas) ?_⟩
    · filter_upwards [hunit_ae] with E hu
      rw [Real.norm_of_nonneg (mul_nonneg (htw_nn E) hu.1), one_mul]
      exact mul_le_of_le_one_right (htw_nn E) hu.2.1
    · filter_upwards [hunit_ae] with E hu
      have hp_nn : 0 ≤ p_res E := hu.1.trans hu.2.2.1
      rw [Real.norm_of_nonneg (mul_nonneg (htw_nn E) hp_nn)]
      calc thermalWeight (kBT⁻¹) E * p_res E ≤ thermalWeight (kBT⁻¹) E * 4 :=
            mul_le_mul_of_nonneg_left hu.2.2.2.1 (htw_nn E)
        _ = 4 * thermalWeight (kBT⁻¹) E := mul_comm _ _
  refine ⟨?_, ha_meas, hpres_meas, hpoisson, htherm_int⟩
  filter_upwards [hunit_ae] with E hu
  exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1⟩

/-! ### 3. Zero-Own-Step Sharp `T → 0⁺` Ceiling Eq. (2.13) for ANY Passive Holomorphic DtN Map `F` -/

/-- **Theorem 2.2(4) Eq. (2.13) directly from ANY passive holomorphic DtN map `F` (ZERO `B12`/`B13` assumed!):**
For every `g ≥ 0`, `ℏ, R, μ > 0`, `1 ≤ ℓ`, and `ε > 0`, there exists `kBT₀ > 0` such that for
every `0 < kBT < kBT₀` and EVERY passive holomorphic partial-wave DtN function `F : ℂ → ℂ` on `ℂ₊`
with `a.e.` radial boundary limits `F_bdy : ℝ → ℂ` on `(0, ∞)`, both the exact physical absorption
`a_ℓ(E) = 4 Im(F_bdy E) P_ℓ(kR) / ‖F_bdy E + L_ℓ(kR)‖²` (`0 ≤ a_ℓ ≤ 1` a.e.) and the resonant
total-rate weight `p_res(E) = 4 P_ℓ(kR) Im(-(F_bdy E + L_ℓ(kR))⁻¹)` (`0 ≤ p_res ≤ 4` a.e.) are
automatically thermally integrable and obey the exact sharp `T → 0⁺` ceiling Eq. (2.13). -/
theorem passiveDtN_highL_sharp_T0_ceiling
    (g ℏ R μ : ℝ) (ℓ : ℕ)
    (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hR : 0 < R) (hμ : 0 < μ) (hℓ : 1 ≤ ℓ) :
    ∀ ε > 0, ∃ kBT₀ > 0, ∀ kBT : ℝ, 0 < kBT → kBT < kBT₀ →
      ∀ (F : ℂ → ℂ) (F_bdy : ℝ → ℂ),
        DifferentiableOn ℂ F {z : ℂ | 0 < z.im} →
        (∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) →
        (∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
          Tendsto (fun η : ℝ => F ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (F_bdy E))) →
        let k_R : ℝ → ℝ := fun E => Real.sqrt (2 * μ * E) / ℏ * R
        let a_ℓ : ℝ → ℝ := fun E =>
          4 * (F_bdy E).im * penetrability ℓ (k_R E) /
            ‖F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ)‖ ^ 2
        let p_res : ℝ → ℝ := fun E =>
          4 * penetrability ℓ (k_R E) * (-(F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ))⁻¹).im
        (∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
          0 ≤ a_ℓ E ∧ a_ℓ E ≤ 1 ∧ a_ℓ E ≤ p_res E ∧ p_res E ≤ 4) ∧
        IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * a_ℓ E) (Ioi 0) volume ∧
        IntegrableOn (fun E => thermalWeight (kBT⁻¹) E * p_res E) (Ioi 0) volume ∧
        g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
          (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a_ℓ E) ≤
        (finiteRangeHighLConst g ℓ + ε) * (ℏ * R / μ) * (kThermal ℏ μ kBT * R) ^ (2 * ℓ - 2) ∧
        g * (2 * (ℓ : ℝ) + 1) * K0Unit ℏ μ kBT *
          (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * p_res E) ≤
        (finiteRangeHighLConst g ℓ + ε) * (ℏ * R / μ) * (kThermal ℏ μ kBT * R) ^ (2 * ℓ - 2) := by
  intro ε hε
  obtain ⟨kBT₀, hkBT₀_pos, hceil⟩ :=
    finiteRange_highL_sharp_T0_ceiling g ℏ R μ ℓ hg hℏ hR hμ hℓ ε hε
  refine ⟨kBT₀, hkBT₀_pos, fun kBT hkBT hkBT_lt F F_bdy hF_holo hF_pos hF_bdy => ?_⟩
  intro k_R a_ℓ p_res
  have ⟨hunit, ha_meas, hpres_meas, hpoiss, htherm⟩ :=
    passiveDtN_causal_poisson_and_unitarity ℏ R μ ℓ hℏ hR hμ F F_bdy hF_holo hF_pos hF_bdy
  have ⟨ha_tint, hpres_tint⟩ := htherm kBT hkBT
  have hkT_pos : 0 < kThermal ℏ μ kBT := by unfold kThermal; positivity
  set γ : ℝ := (kThermal ℏ μ kBT * R)⁻¹ * kBT
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have ⟨_, _, hp_pint, hp_ple, ha_pint, ha_ple⟩ := hpoiss 0 γ hγ_pos
  have hk_match : (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) * (1 + Complex.I) := by
    set w : ℂ := ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
    have hz_im : 0 < w.im := by
      have hwim : w.im = (2 * μ / ℏ ^ 2) * γ := by
        dsimp only [w]
        simp only [Complex.ofReal_zero, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.I_re, Complex.I_im, mul_one, mul_zero]
      rw [hwim]; positivity
    have harg_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_im; exact lt_irrefl _ hz_im
    set lhs : ℂ := w ^ ((1 : ℂ) / 2)
    set rhs : ℂ := ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) * (1 + Complex.I)
    have hlhs_sq : lhs ^ 2 = w := by
      dsimp only [lhs]; rw [Complex.cpow_def_of_ne_zero harg_ne, ← Complex.exp_natCast_mul]
      have h1 : ((2 : ℕ) : ℂ) * (Complex.log w * ((1 : ℂ) / 2)) = Complex.log w := by push_cast; ring
      rw [h1, Complex.exp_log harg_ne]
    have hrhs_sq : rhs ^ 2 = w := by
      dsimp only [rhs, w]
      have h1I : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
      have hsq : ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) ^ 2 = ((μ * γ / ℏ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by positivity)]
      calc (((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) * (1 + Complex.I)) ^ 2
          = ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) ^ 2 * (1 + Complex.I) ^ 2 := by ring
        _ = ((μ * γ / ℏ ^ 2 : ℝ) : ℂ) * (2 * Complex.I) := by rw [hsq, h1I]
        _ = ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) := by push_cast; ring
    have hprod0 : (lhs - rhs) * (lhs + rhs) = 0 := by
      have : (lhs - rhs) * (lhs + rhs) = lhs ^ 2 - rhs ^ 2 := by ring
      rw [this, hlhs_sq, hrhs_sq, sub_self]
    have hlhs_re : 0 < lhs.re := by
      have harg_pos : 0 < w.arg := by
        have hnn := Complex.arg_nonneg_iff.mpr hz_im.le
        exact lt_of_le_of_ne hnn (Ne.symm fun h0 => by have := Complex.arg_eq_zero_iff.mp h0; linarith)
      have harg_lt : w.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) (fun hpi => by
        have := Complex.arg_eq_pi_iff.mp hpi; linarith)
      have hcpow : lhs = ((Real.exp (Real.log ‖w‖ / 2) : ℝ) : ℂ) *
          (((Real.cos (w.arg / 2) : ℝ) : ℂ) + Complex.I * ((Real.sin (w.arg / 2) : ℝ) : ℂ)) := by
        dsimp only [lhs]; rw [Complex.cpow_def_of_ne_zero harg_ne]
        have hlog : Complex.log w * ((1 : ℂ) / 2) =
            ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im] <;> ring
        rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      have hre_eq : lhs.re = Real.exp (Real.log ‖w‖ / 2) * Real.cos (w.arg / 2) := by
        rw [hcpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hre_eq]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have hrhs_re : 0 < rhs.re := by
      have heq : rhs.re = Real.sqrt (μ * γ) / ℏ := by
        dsimp only [rhs]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.add_re, Complex.one_re, Complex.I_re, add_zero, mul_one]
      rw [heq]; positivity
    have hsum_ne : lhs + rhs ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [Complex.add_re, Complex.zero_re] at this; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hsum_ne)
  rw [hk_match] at ha_ple hp_ple
  refine ⟨hunit, ha_tint, hpres_tint, ?_, ?_⟩
  · let p_clean : ℝ → ℝ := fun E => max 0 (min 4 (a_ℓ E))
    have hpeq : p_clean =ᵐ[volume.restrict (Ioi (0 : ℝ))] a_ℓ := by
      filter_upwards [hunit] with E hu
      dsimp only [p_clean]
      rw [min_eq_right (hu.2.1.trans (by norm_num)), max_eq_right hu.1]
    have hpc_eq_tint : (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * p_clean E) =
        ∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a_ℓ E :=
      integral_congr_ae (by filter_upwards [hpeq] with E hE; rw [hE])
    have hpc_eq_pint : (∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (p_clean E / penetrability ℓ (k_R E))) =
        ∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (a_ℓ E / penetrability ℓ (k_R E)) :=
      integral_congr_ae (by filter_upwards [hpeq] with E hE; rw [hE])
    rw [← hpc_eq_tint]
    refine hceil kBT hkBT hkBT_lt p_clean (ha_meas.congr hpeq.symm)
      (fun E _ => le_max_left 0 _)
      (fun E _ => max_le (by norm_num) (min_le_left 4 _))
      (ha_pint.congr (by filter_upwards [hpeq] with E hE; rw [hE]))
      (ha_tint.congr (by filter_upwards [hpeq] with E hE; rw [hE]))
      (by rw [hpc_eq_pint]; exact ha_ple)
  · let p_clean : ℝ → ℝ := fun E => max 0 (min 4 (p_res E))
    have hpeq : p_clean =ᵐ[volume.restrict (Ioi (0 : ℝ))] p_res := by
      filter_upwards [hunit] with E hu
      dsimp only [p_clean]
      rw [min_eq_right hu.2.2.2, max_eq_right (hu.1.trans hu.2.2.1)]
    have hpc_eq_tint : (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * p_clean E) =
        ∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * p_res E :=
      integral_congr_ae (by filter_upwards [hpeq] with E hE; rw [hE])
    have hpc_eq_pint : (∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (p_clean E / penetrability ℓ (k_R E))) =
        ∫ E in Ioi (0 : ℝ), poissonKernel 0 γ E * (p_res E / penetrability ℓ (k_R E)) :=
      integral_congr_ae (by filter_upwards [hpeq] with E hE; rw [hE])
    rw [← hpc_eq_tint]
    refine hceil kBT hkBT hkBT_lt p_clean (hpres_meas.congr hpeq.symm)
      (fun E _ => le_max_left 0 _)
      (fun E _ => max_le (by norm_num) (min_le_left 4 _))
      (hp_pint.congr (by filter_upwards [hpeq] with E hE; rw [hE]))
      (hpres_tint.congr (by filter_upwards [hpeq] with E hE; rw [hE]))
      (by rw [hpc_eq_pint]; exact hp_ple)

/-! ### 4. Zero-Own-Step `I_ℓ(β)` Factorial Decay & All-`ℓ` Low-`k_th R` Ceiling for Passive DtN Maps -/

/-- Helper matching `((2μ/ℏ²) * (0 + i γ))^(1/2) = (√(μ γ) / ℏ) * (1 + i)` for `μ, ℏ, γ > 0`. -/
private lemma sqrt_imag_energy_eq (μ ℏ γ : ℝ) (hμ : 0 < μ) (hℏ : 0 < ℏ) (hγ : 0 < γ) :
    (((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) * (1 + Complex.I) := by
  set w : ℂ := ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
  have hz_im : 0 < w.im := by
    have hwim : w.im = (2 * μ / ℏ ^ 2) * γ := by
      dsimp only [w]
      simp only [Complex.ofReal_zero, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.I_re, Complex.I_im, mul_one, mul_zero]
    rw [hwim]; positivity
  have harg_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_im; exact lt_irrefl _ hz_im
  set lhs : ℂ := w ^ ((1 : ℂ) / 2)
  set rhs : ℂ := ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) * (1 + Complex.I)
  have hlhs_sq : lhs ^ 2 = w := by
    dsimp only [lhs]; rw [Complex.cpow_def_of_ne_zero harg_ne, ← Complex.exp_natCast_mul]
    have h1 : ((2 : ℕ) : ℂ) * (Complex.log w * ((1 : ℂ) / 2)) = Complex.log w := by push_cast; ring
    rw [h1, Complex.exp_log harg_ne]
  have hrhs_sq : rhs ^ 2 = w := by
    dsimp only [rhs, w]
    have h1I : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
    have hsq : ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) ^ 2 = ((μ * γ / ℏ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by positivity)]
    calc (((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) * (1 + Complex.I)) ^ 2
        = ((Real.sqrt (μ * γ) / ℏ : ℝ) : ℂ) ^ 2 * (1 + Complex.I) ^ 2 := by ring
      _ = ((μ * γ / ℏ ^ 2 : ℝ) : ℂ) * (2 * Complex.I) := by rw [hsq, h1I]
      _ = ((2 * μ / ℏ ^ 2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) := by push_cast; ring
  have hprod0 : (lhs - rhs) * (lhs + rhs) = 0 := by
    have : (lhs - rhs) * (lhs + rhs) = lhs ^ 2 - rhs ^ 2 := by ring
    rw [this, hlhs_sq, hrhs_sq, sub_self]
  have hlhs_re : 0 < lhs.re := by
    have harg_pos : 0 < w.arg := by
      have hnn := Complex.arg_nonneg_iff.mpr hz_im.le
      exact lt_of_le_of_ne hnn (Ne.symm fun h0 => by have := Complex.arg_eq_zero_iff.mp h0; linarith)
    have harg_lt : w.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) (fun hpi => by
      have := Complex.arg_eq_pi_iff.mp hpi; linarith)
    have hcpow : lhs = ((Real.exp (Real.log ‖w‖ / 2) : ℝ) : ℂ) *
        (((Real.cos (w.arg / 2) : ℝ) : ℂ) + Complex.I * ((Real.sin (w.arg / 2) : ℝ) : ℂ)) := by
      dsimp only [lhs]; rw [Complex.cpow_def_of_ne_zero harg_ne]
      have hlog : Complex.log w * ((1 : ℂ) / 2) =
          ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im] <;> ring
      rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have hre_eq : lhs.re = Real.exp (Real.log ‖w‖ / 2) * Real.cos (w.arg / 2) := by
      rw [hcpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre_eq]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hrhs_re : 0 < rhs.re := by
    have heq : rhs.re = Real.sqrt (μ * γ) / ℏ := by
      dsimp only [rhs]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.one_re, Complex.I_re, add_zero, mul_one]
    rw [heq]; positivity
  have hsum_ne : lhs + rhs ≠ 0 := fun h => by
    have := congrArg Complex.re h; rw [Complex.add_re, Complex.zero_re] at this; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hsum_ne)

/-- **Actual `I_ℓ(β)` factorial decay directly from ANY passive holomorphic DtN map `F`
(ZERO assumed Eq. (2.8) Poisson bound, ZERO assumed `0 ≤ a ≤ 1`, ZERO assumed integrability!):** -/
theorem passiveDtN_actual_I_ell_factorial_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (R μ ℏ kBT : ℝ) (ℓ : ℕ), 0 < R → 0 < μ → 0 < ℏ → 0 < kBT →
        kThermal ℏ μ kBT * R ≤ 1 / 4 → 1 ≤ ℓ →
        ∀ (F : ℂ → ℂ) (F_bdy : ℝ → ℂ),
          DifferentiableOn ℂ F {z : ℂ | 0 < z.im} →
          (∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) →
          (∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
            Tendsto (fun η : ℝ => F ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (F_bdy E))) →
          let k_R : ℝ → ℝ := fun E => Real.sqrt (2 * μ * E) / ℏ * R
          let a_ℓ : ℝ → ℝ := fun E =>
            4 * (F_bdy E).im * penetrability ℓ (k_R E) /
              ‖F_bdy E + exteriorLogDeriv ℓ (k_R E : ℂ)‖ ^ 2
          (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a_ℓ E) ≤
            C₂ * (ℓ : ℝ) ^ ((7 : ℝ) / 2) * (kThermal ℏ μ kBT * R) ^ (2 * ℓ - 1) *
              (Real.exp 1 / (4 * (ℓ : ℝ))) ^ ℓ := by
  obtain ⟨C₂, hC₂_pos, hbd⟩ := finiteRange_actual_I_ell_factorial_bound
  refine ⟨C₂, hC₂_pos, fun R μ ℏ kBT ℓ hR hμ hℏ hkBT hx hℓ F F_bdy hF_holo hF_pos hF_bdy => ?_⟩
  intro k_R a_ℓ
  have ⟨hunit, ha_meas, _, hpoiss, _⟩ :=
    passiveDtN_causal_poisson_and_unitarity ℏ R μ ℓ hℏ hR hμ F F_bdy hF_holo hF_pos hF_bdy
  have ⟨hnl_int, hnl_le, _, _, _, _⟩ := hpoiss 0 kBT hkBT
  rw [sqrt_imag_energy_eq μ ℏ kBT hμ hℏ hkBT] at hnl_le
  let a_clean : ℝ → ℝ := fun E => max 0 (min 1 (a_ℓ E))
  have haeq : a_clean =ᵐ[volume.restrict (Ioi (0 : ℝ))] a_ℓ := by
    filter_upwards [hunit] with E hu
    dsimp only [a_clean]; rw [min_eq_right hu.2.1, max_eq_right hu.1]
  have heq_t : (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a_clean E) =
      ∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a_ℓ E :=
    integral_congr_ae (by filter_upwards [haeq] with E hE; rw [hE])
  have heq_p : (∫ E in Ioi (0 : ℝ), poissonKernel 0 kBT E *
      ((1 - Real.sqrt (1 - a_clean E)) / (2 * penetrability ℓ (k_R E)))) =
      ∫ E in Ioi (0 : ℝ), poissonKernel 0 kBT E *
        ((1 - Real.sqrt (1 - a_ℓ E)) / (2 * penetrability ℓ (k_R E))) :=
    integral_congr_ae (by filter_upwards [haeq] with E hE; rw [hE])
  rw [← heq_t]
  exact hbd R μ ℏ kBT ℓ hR hμ hℏ hkBT hx hℓ a_clean (ha_meas.congr haeq.symm)
    (fun E _ => ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩)
    (hnl_int.congr (by filter_upwards [haeq] with E hE; rw [hE]))
    (by rw [heq_p]; exact hnl_le)

/-- **All-`ℓ` low-`k_th R` ceiling directly from ANY family of passive holomorphic DtN maps `F_ℓ`
(ZERO assumed Eq. (2.8) Poisson bound, ZERO assumed `0 ≤ a_ℓ ≤ 1`, ZERO assumed integrability!):** -/
theorem passiveDtN_low_kthR_all_l_ceiling :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (R μ ℏ kBT : ℝ), 0 < R → 0 < μ → 0 < ℏ → 0 < kBT →
        kThermal ℏ μ kBT * R ≤ 1 / 4 →
        ∀ (F : ℕ → ℂ → ℂ) (F_bdy : ℕ → ℝ → ℂ),
          (∀ ℓ, DifferentiableOn ℂ (F ℓ) {z : ℂ | 0 < z.im}) →
          (∀ ℓ z, 0 < z.im → 0 ≤ (F ℓ z).im) →
          (∀ ℓ, ∀ᵐ (E : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
            Tendsto (fun η : ℝ => F ℓ ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (F_bdy ℓ E))) →
          let k_R : ℝ → ℝ := fun E => Real.sqrt (2 * μ * E) / ℏ * R
          let a : ℕ → ℝ → ℝ := fun ℓ E =>
            4 * (F_bdy ℓ E).im * penetrability ℓ (k_R E) /
              ‖F_bdy ℓ E + exteriorLogDeriv ℓ (k_R E : ℂ)‖ ^ 2
          Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a ℓ E)) ∧
          (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a ℓ E)) ≤
            1 + M * (kThermal ℏ μ kBT * R) := by
  obtain ⟨M, hM_nn, hceil⟩ := finiteRange_low_kthR_all_l_ceiling
  refine ⟨M, hM_nn, fun R μ ℏ kBT hR hμ hℏ hkBT hx F F_bdy hF_holo hF_pos hF_bdy => ?_⟩
  intro k_R a
  let a_clean : ℕ → ℝ → ℝ := fun ℓ E => max 0 (min 1 (a ℓ E))
  have hper : ∀ ℓ : ℕ,
      a_clean ℓ =ᵐ[volume.restrict (Ioi (0 : ℝ))] a ℓ ∧
      AEStronglyMeasurable (a_clean ℓ) (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ E > 0, 0 ≤ a_clean ℓ E ∧ a_clean ℓ E ≤ 1) ∧
      IntegrableOn (fun E => poissonKernel 0 kBT E *
        ((1 - Real.sqrt (1 - a_clean ℓ E)) / (2 * penetrability ℓ (k_R E)))) (Ioi 0) volume ∧
      (∫ E in Ioi (0 : ℝ), poissonKernel 0 kBT E *
        ((1 - Real.sqrt (1 - a_clean ℓ E)) / (2 * penetrability ℓ (k_R E)))) ≤
          (exteriorLogDeriv ℓ ((((Real.sqrt (μ * kBT) / ℏ : ℝ) : ℂ) * (1 + Complex.I)) * (R : ℂ))).im⁻¹ := by
    intro ℓ
    have ⟨hunit, ha_meas, _, hpoiss, _⟩ :=
      passiveDtN_causal_poisson_and_unitarity ℏ R μ ℓ hℏ hR hμ (F ℓ) (F_bdy ℓ) (hF_holo ℓ) (hF_pos ℓ) (hF_bdy ℓ)
    have ⟨hnl_int, hnl_le, _, _, _, _⟩ := hpoiss 0 kBT hkBT
    rw [sqrt_imag_energy_eq μ ℏ kBT hμ hℏ hkBT] at hnl_le
    have haeq : a_clean ℓ =ᵐ[volume.restrict (Ioi (0 : ℝ))] a ℓ := by
      filter_upwards [hunit] with E hu
      dsimp only [a_clean]; rw [min_eq_right hu.2.1, max_eq_right hu.1]
    have heq_p : (∫ E in Ioi (0 : ℝ), poissonKernel 0 kBT E *
        ((1 - Real.sqrt (1 - a_clean ℓ E)) / (2 * penetrability ℓ (k_R E)))) =
        ∫ E in Ioi (0 : ℝ), poissonKernel 0 kBT E *
          ((1 - Real.sqrt (1 - a ℓ E)) / (2 * penetrability ℓ (k_R E))) :=
      integral_congr_ae (by filter_upwards [haeq] with E hE; rw [hE])
    exact ⟨haeq, ha_meas.congr haeq.symm,
      fun E _ => ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩,
      hnl_int.congr (by filter_upwards [haeq] with E hE; rw [hE]),
      by rw [heq_p]; exact hnl_le⟩
  have hres := hceil R μ ℏ kBT hR hμ hℏ hkBT hx a_clean
    (fun ℓ => (hper ℓ).2.1)
    (fun ℓ E hE => (hper ℓ).2.2.1 E hE)
    (fun ℓ _ => (hper ℓ).2.2.2.1)
    (fun ℓ _ => (hper ℓ).2.2.2.2)
  have hterm_eq : ∀ ℓ : ℕ,
      (2 * (ℓ : ℝ) + 1) * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a_clean ℓ E) =
      (2 * (ℓ : ℝ) + 1) * (∫ E in Ioi (0 : ℝ), thermalWeight (kBT⁻¹) E * a ℓ E) := fun ℓ => by
    congr 1; exact integral_congr_ae (by filter_upwards [(hper ℓ).1] with E hE; rw [hE])
  simpa only [hterm_eq] using hres

end QuantumScattering

end

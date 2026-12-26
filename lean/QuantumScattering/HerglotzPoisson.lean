-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted from WaveAmp/Core/HerglotzPoisson.lean (Apache-2.0, Dave Goel) with
-- positive-real-axis localization for upper-half-plane Herglotz functions.
module

public import QuantumScattering.Defs
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

/-!
# Herglotz–Nevanlinna and Half-Plane Poisson Representation

Proves the half-plane Herglotz–Poisson integral representation for holomorphic functions of
nonnegative real part on `ℂ₊ = {Re s > 0}` whose linear growth slope vanishes (`Re Y(η)/η → 0`),
together with boundary density identification when `Y` extends continuously to `overline(ℂ₊)`,
and the elementary finite-band box bound with constant `π`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace QuantumScattering

/-! ### Auxiliary lemmas -/

private theorem hz_den_lower {η ξ c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) :
    2 * η ^ 2 ≤ (1 + η ^ 2 + ξ ^ 2) * ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) := by
  have key : 2 * ((1 + η ^ 2 + ξ ^ 2) * ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d))
      - 4 * η ^ 2 = ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) ^ 2
        + ((1 - (η ^ 2 + ξ ^ 2)) * d - 2 * ξ * c) ^ 2 := by
    linear_combination (-((1 - (η ^ 2 + ξ ^ 2)) ^ 2 + (2 * ξ) ^ 2)) * h
  have h1 := sq_nonneg ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d)
  have h2 := sq_nonneg ((1 - (η ^ 2 + ξ ^ 2)) * d - 2 * ξ * c)
  linarith

private theorem hz_den_pos {η ξ c d : ℝ} (hη : 0 < η) (h : c ^ 2 + d ^ 2 = 1) :
    0 < (η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d := by
  have h1 := hz_den_lower (η := η) (ξ := ξ) h
  have h2 : 0 < 2 * η ^ 2 := by positivity
  have h3 : 0 < 1 + η ^ 2 + ξ ^ 2 := by positivity
  exact pos_of_mul_pos_right (lt_of_lt_of_le h2 h1) h3.le

private theorem hz_ker_le {η ξ c d : ℝ} (hη : 0 < η) (h : c ^ 2 + d ^ 2 = 1) :
    2 * η / ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) ≤ (1 + η ^ 2 + ξ ^ 2) / η := by
  rw [div_le_div_iff₀ (hz_den_pos hη h) hη]
  have h1 := hz_den_lower (η := η) (ξ := ξ) h
  linarith [h1, sq η]

private theorem hz_ker_half {η ξ c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) (hc : c ≠ 1) :
    2 * η / ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) =
      (1 + (-d / (1 - c)) ^ 2) * (η / (η ^ 2 + (ξ - -d / (1 - c)) ^ 2)) := by
  have he : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  obtain ⟨w, hw⟩ : ∃ w, w = -d / (1 - c) := ⟨_, rfl⟩
  rw [← hw]
  have hd : w * (1 - c) = -d := by rw [hw, div_mul_cancel₀ _ he]
  have h2 : (1 + w ^ 2) * (1 - c) = 2 := by
    apply mul_right_cancel₀ he
    linear_combination (w * (1 - c) - d) * hd + h
  have hD : (η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d
      = (1 - c) * (η ^ 2 + (ξ - w) ^ 2) := by
    linear_combination (2 * ξ) * hd - h2
  rw [hD, ← h2, mul_div_assoc', mul_right_comm, mul_comm (1 - c),
    mul_div_mul_right _ _ he]

private theorem hz_num {η ξ c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) :
    (c * (η + 1) + d * ξ - (η - 1)) ^ 2 + (d * (η + 1) - c * ξ + ξ) ^ 2 =
      2 * ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) := by
  linear_combination ((η + 1) ^ 2 + ξ ^ 2) * h

private theorem hz_quot {η ξ D : ℝ} (hη : 0 < η) (hD : 0 < D) :
    (1 - ((η - 1) ^ 2 + (-ξ) ^ 2) / ((η + 1) ^ 2 + (-ξ) ^ 2)) /
      (2 * D / ((η + 1) ^ 2 + (-ξ) ^ 2)) = 2 * η / D := by
  have hB : 0 < (η + 1) ^ 2 + (-ξ) ^ 2 := by positivity
  rw [one_sub_div hB.ne', div_div_div_cancel_right₀ hB.ne',
    div_eq_div_iff (by positivity) hD.ne']
  ring

private theorem hz_ker_bound {t ξ ω : ℝ} (ht : 0 < t) :
    t / (t ^ 2 + (ξ - ω) ^ 2) ≤ (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) * (1 + ω ^ 2)⁻¹ := by
  have h1 : 0 < t ^ 2 + (ξ - ω) ^ 2 := by positivity
  have h2 : 0 < 1 + ω ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ h1 h2]
  have h3 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
  have h4 : (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) * (t ^ 2 + (ξ - ω) ^ 2) - t * (1 + ω ^ 2)
      = t * (2 * ξ - ω) ^ 2 + 2 * t ^ 3 + t⁻¹ * ((1 + 2 * ξ ^ 2) * (ξ - ω) ^ 2) := by
    linear_combination (t * (1 + 2 * ξ ^ 2)) * h3
  have h5 : 0 ≤ t * (2 * ξ - ω) ^ 2 + 2 * t ^ 3 + t⁻¹ * ((1 + 2 * ξ ^ 2) * (ξ - ω) ^ 2) := by
    positivity
  linarith

private theorem hz_ker_bound2 {t ξ ω p C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 ≤ p)
    (hC : p * (1 + 2 * ξ ^ 2) ≤ C) :
    p * (t / (t ^ 2 + (ξ - ω) ^ 2)) ≤
      (C * (t / (t ^ 2 + (ξ - ω) ^ 2)) + 2 * p) * (1 + ω ^ 2)⁻¹ := by
  have h1 : 0 < t ^ 2 + (ξ - ω) ^ 2 := by positivity
  have h2 : 0 < 1 + ω ^ 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = t / (t ^ 2 + (ξ - ω) ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hK1 : K * (t ^ 2 + (ξ - ω) ^ 2) = t := by rw [hK, div_mul_cancel₀ _ h1.ne']
  rw [← hK, ← div_eq_mul_inv, le_div_iff₀ h2]
  have h3 : K * (ξ - ω) ^ 2 ≤ 1 := by
    have : 0 ≤ K * t ^ 2 := by positivity
    linarith [hK1, mul_add K (t ^ 2) ((ξ - ω) ^ 2)]
  have h4 : p * (K * (ξ - ω) ^ 2) ≤ p * 1 := mul_le_mul_of_nonneg_left h3 hp
  have h5 : p * (1 + 2 * ξ ^ 2) * K ≤ C * K := mul_le_mul_of_nonneg_right hC hK0
  have h6 : 0 ≤ p * K * (2 * ξ - ω) ^ 2 := by positivity
  linarith [show p * K * (1 + ω ^ 2) = p * (1 + 2 * ξ ^ 2) * K + 2 * (p * (K * (ξ - ω) ^ 2))
    - p * K * (2 * ξ - ω) ^ 2 by ring]

private theorem hz_scale {t ω u : ℝ} (ht : 0 < t) :
    t / (t ^ 2 + (ω + t * u - ω) ^ 2) = t⁻¹ * (1 + u ^ 2)⁻¹ := by
  have h2 : 0 < 1 + u ^ 2 := by positivity
  rw [show t ^ 2 + (ω + t * u - ω) ^ 2 = t * (t * (1 + u ^ 2)) by ring,
    ← div_div, div_self ht.ne', one_div, mul_inv]

private theorem hz_box {a b x : ℝ} (h : a < b) (h1 : a ≤ x) (h2 : x ≤ b) :
    1 / (b - a) ≤ ((b - a) / 2) / (((b - a) / 2) ^ 2 + ((a + b) / 2 - x) ^ 2) := by
  have h3 : 0 < b - a := sub_pos.2 h
  rw [div_le_div_iff₀ h3 (by positivity)]
  linarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    show (b - a) / 2 * (b - a) - 1 * (((b - a) / 2) ^ 2 + ((a + b) / 2 - x) ^ 2)
      = (x - a) * (b - x) by ring]

private theorem hz_box2 {W x : ℝ} (h : 0 < W) (h1 : 0 ≤ x) (h2 : x ≤ W) :
    1 / W ≤ 2 * (W / (W ^ 2 + x ^ 2)) := by
  rw [mul_div_assoc', div_le_div_iff₀ h (by positivity)]
  linarith [mul_nonneg (sub_nonneg.2 h2) (add_nonneg h.le h1),
    show 2 * W * W - 1 * (W ^ 2 + x ^ 2) = (W - x) * (W + x) by ring]

/-! Complex side: Cayley map and Poisson kernel. -/

private lemma hz_norm_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

private lemma hz_add_one (η ξ : ℝ) :
    (η : ℂ) - Complex.I * (ξ : ℂ) + 1 = ⟨η + 1, -ξ⟩ := by
  apply Complex.ext <;> simp

private lemma hz_sub_one (η ξ : ℝ) :
    (η : ℂ) - Complex.I * (ξ : ℂ) - 1 = ⟨η - 1, -ξ⟩ := by
  apply Complex.ext <;> simp

private lemma hz_add_one_ne {η : ℝ} (ξ : ℝ) (hη : 0 < η) :
    (η : ℂ) - Complex.I * (ξ : ℂ) + 1 ≠ 0 := by
  rw [hz_add_one]
  intro h
  have h1 : η + 1 = 0 := congrArg Complex.re h
  linarith

private lemma hz_circle (θ : ℝ) : circleMap 0 1 θ = ⟨Real.cos θ, Real.sin θ⟩ := by
  apply Complex.ext <;>
    simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma hz_poissonKernel {η : ℝ} (ξ : ℝ) (hη : 0 < η) (θ : ℝ) :
    _root_.poissonKernel 0 (((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1))
      (circleMap 0 1 θ) =
    2 * η / ((η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ) + 2 * ξ * Real.sin θ) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have hne := hz_add_one_ne ξ hη
  have hzw : circleMap 0 1 θ -
      ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1) =
      (circleMap 0 1 θ * ((η : ℂ) - Complex.I * (ξ : ℂ) + 1)
        - ((η : ℂ) - Complex.I * (ξ : ℂ) - 1)) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1) := by
    have hu := div_mul_cancel₀ ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) hne
    rw [eq_div_iff hne]
    linear_combination (-1 : ℂ) * hu
  have hmul : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) * ⟨η + 1, -ξ⟩ - ⟨η - 1, -ξ⟩ =
      ⟨Real.cos θ * (η + 1) + Real.sin θ * ξ - (η - 1),
        Real.sin θ * (η + 1) - Real.cos θ * ξ + ξ⟩ := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re]; ring
    · simp only [Complex.sub_im, Complex.mul_im]; ring
  rw [_root_.poissonKernel_def]
  simp only [sub_zero]
  rw [hzw, norm_div, norm_div, div_pow, div_pow, hz_add_one, hz_sub_one, hz_circle, hmul]
  simp only [hz_norm_mk]
  rw [hz_num hcs, hcs]
  exact hz_quot hη (hz_den_pos hη hcs)

private lemma hz_cayley_mem {η : ℝ} (ξ : ℝ) (hη : 0 < η) :
    ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1)
      ∈ Metric.ball (0 : ℂ) 1 := by
  have hne := hz_add_one_ne ξ hη
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [hz_add_one, hz_sub_one, hz_norm_mk, hz_norm_mk]
  nlinarith

private lemma hz_one_sub_ne {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  intro h
  have h1 : w = 1 := (sub_eq_zero.1 h).symm
  rw [mem_ball_zero_iff, h1, norm_one] at hw
  exact lt_irrefl _ hw

private lemma hz_cayley_inv {η : ℝ} (ξ : ℝ) (hη : 0 < η) :
    (1 + ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1)) /
      (1 - ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1)) =
      (η : ℂ) - Complex.I * (ξ : ℂ) := by
  have hne := hz_add_one_ne ξ hη
  have h1 := hz_one_sub_ne (hz_cayley_mem ξ hη)
  have hu := div_mul_cancel₀ ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) hne
  rw [div_eq_iff h1]
  linear_combination hu

private lemma hz_cayley_re {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 + w) / (1 - w)).re := by
  have hne := hz_one_sub_ne hw
  have h0 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 hne
  have h1 : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]
    have h2 := mem_ball_zero_iff.1 hw
    nlinarith [norm_nonneg w]
  have h3 : ((1 + w) / (1 - w)).re = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [h3]
  exact div_pos (by linarith) h0

/-! Herglotz representation on the disk, with an angle measure on the real line. -/

private lemma hz_mem_ball {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_right h0 hz) h1

private lemma hz_norm_circle (θ : ℝ) : ‖circleMap 0 1 θ‖ ≤ 1 := by
  rw [norm_circleMap_zero, abs_one]

private lemma hz_disk_formula {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    {k : ℝ → ℝ} (hk : ∀ θ, _root_.poissonKernel 0 w (circleMap 0 1 θ) = k θ) :
    ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((2 * Real.pi)⁻¹ * (g ((r : ℂ) * circleMap 0 1 θ)).re) * k θ = (g ((r : ℂ) * w)).re := by
  have hf : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => (g ((r : ℂ) * z)).re)
      (Metric.closedBall (0 : ℂ) 1) := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have a1 : AnalyticAt ℂ g ((r : ℂ) * x) :=
      hg.analyticAt (Metric.isOpen_ball.mem_nhds (hz_mem_ball h0 h1 hx1))
    have a2 : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) x := analyticAt_const.mul analyticAt_id
    have a3 : AnalyticAt ℂ (fun z : ℂ => g ((r : ℂ) * z)) x :=
      AnalyticAt.comp (g := g) (f := fun z : ℂ => (r : ℂ) * z) (x := x) a1 a2
    exact a3.harmonicAt_re
  have key := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hf hw
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    smul_eq_mul, ← integral_const_mul] at key
  refine Eq.trans ?_ key
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  show ((2 * Real.pi)⁻¹ * (g ((r : ℂ) * circleMap 0 1 θ)).re) * k θ =
    (2 * Real.pi)⁻¹ * (_root_.poissonKernel 0 w (circleMap 0 1 θ) *
      (g ((r : ℂ) * circleMap 0 1 θ)).re)
  rw [hk θ]
  ring

private lemma hz_disk_measure {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (g w).re) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ (k : ℝ → ℝ) (C : ℝ), Continuous k → (∀ θ, ‖k θ‖ ≤ C) →
        (∀ θ, _root_.poissonKernel 0 w (circleMap 0 1 θ) = k θ) → (g w).re = ∫ θ, k θ ∂ρ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hr0 : ∀ n, 0 ≤ r n := fun n => by
    rw [hr]
    show 0 ≤ (n : ℝ) / ((n : ℝ) + 1)
    positivity
  have hr1 : ∀ n, r n < 1 := fun n => by
    rw [hr]
    show (n : ℝ) / ((n : ℝ) + 1) < 1
    rw [div_lt_one (by positivity)]
    linarith
  have hrT : Tendsto r atTop (𝓝 1) := by
    rw [hr]; exact tendsto_natCast_div_add_atTop (1 : ℝ)
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ → ℝ, ∀ n θ,
      d n θ = (2 * Real.pi)⁻¹ * (g ((r n : ℂ) * circleMap 0 1 θ)).re := ⟨_, fun _ _ => rfl⟩
  have hdc : ∀ n, Continuous (d n) := fun n => by
    have e : d n = fun θ => (2 * Real.pi)⁻¹ * (g ((r n : ℂ) * circleMap 0 1 θ)).re :=
      funext (hd n)
    rw [e]
    have c1 : Continuous fun θ : ℝ => (r n : ℂ) * circleMap 0 1 θ :=
      continuous_const.mul (continuous_circleMap 0 1)
    exact continuous_const.mul (Complex.continuous_re.comp
      (hg.continuousOn.comp_continuous c1
        fun θ => hz_mem_ball (hr0 n) (hr1 n) (hz_norm_circle θ)))
  have hd0 : ∀ n θ, 0 ≤ d n θ := fun n θ => by
    rw [hd]
    exact mul_nonneg (inv_nonneg.2 Real.two_pi_pos.le)
      (hpos _ (hz_mem_ball (hr0 n) (hr1 n) (hz_norm_circle θ)))
  have hform : ∀ n, ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ k : ℝ → ℝ,
      (∀ θ, _root_.poissonKernel 0 w (circleMap 0 1 θ) = k θ) →
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), d n θ * k θ = (g ((r n : ℂ) * w)).re := by
    intro n w hw k hk
    rw [← hz_disk_formula hg (hr0 n) (hr1 n) hw hk]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show d n θ * k θ = _
    rw [hd]
  have hdi : ∀ n, Integrable (d n) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := fun n =>
    ((hdc n).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hmass : ∀ n, ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal (d n θ))) univ = ENNReal.ofReal (g 0).re := by
    intro n
    have h1 := hform n 0 (Metric.mem_ball_self one_pos) (fun _ => 1) (fun θ => by
      rw [_root_.poissonKernel_def]
      simp)
    simp only [mul_one, mul_zero] at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hdi n) (ae_of_all _ (hd0 n)), h1]
  have hfin : ∀ n, IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal (d n θ))) := fun n =>
    ⟨by rw [hmass n]; exact ENNReal.ofReal_lt_top⟩
  let P : ℕ → FiniteMeasure ℝ := fun n =>
    ⟨(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal (d n θ)), hfin n⟩
  have hP : ∀ n, P n ∈ {μ : FiniteMeasure ℝ | μ.mass ≤ Real.toNNReal (g 0).re ∧
      μ (Icc (0 : ℝ) (2 * Real.pi))ᶜ = 0} := by
    intro n
    show (P n).mass ≤ Real.toNNReal (g 0).re ∧ (P n) (Icc (0 : ℝ) (2 * Real.pi))ᶜ = 0
    refine ⟨?_, ?_⟩
    · apply ENNReal.coe_le_coe.1
      rw [FiniteMeasure.ennreal_mass]
      exact (hmass n).le
    · rw [FiniteMeasure.null_iff_toMeasure_null]
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [Measure.restrict_apply measurableSet_Icc.compl]
      have he : (Icc (0 : ℝ) (2 * Real.pi))ᶜ ∩ Ioc (0 : ℝ) (2 * Real.pi) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨h1, h2⟩
        exact h1 ⟨h2.1.le, h2.2⟩
      rw [he, measure_empty]
  have hcomp := isCompact_setOfPred_finiteMeasure_le_of_isCompact (Real.toNNReal (g 0).re)
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi)))
  have hPT : Tendsto P (hyperfilter ℕ : Filter ℕ) (𝓟 {μ : FiniteMeasure ℝ |
      μ.mass ≤ Real.toNNReal (g 0).re ∧ μ (Icc (0 : ℝ) (2 * Real.pi))ᶜ = 0}) :=
    tendsto_principal.2 (Eventually.of_forall hP)
  obtain ⟨ρ, -, hρ⟩ := hcomp.ultrafilter_le_nhds ((hyperfilter ℕ).map P) hPT
  have hT : Tendsto P (hyperfilter ℕ : Filter ℕ) (𝓝 ρ) := hρ
  refine ⟨(ρ : Measure ℝ), inferInstance, ?_⟩
  intro w hw k C hkc hkC hk
  have h1 : Tendsto (fun n => ∫ θ, k θ ∂((P n : FiniteMeasure ℝ) : Measure ℝ))
      (hyperfilter ℕ : Filter ℕ) (𝓝 (∫ θ, k θ ∂(ρ : Measure ℝ))) :=
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hT)
      (BoundedContinuousFunction.ofNormedAddCommGroup k hkc C hkC)
  have h2 : ∀ n, ∫ θ, k θ ∂((P n : FiniteMeasure ℝ) : Measure ℝ) = (g ((r n : ℂ) * w)).re := by
    intro n
    show ∫ θ, k θ ∂((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal (d n θ))) = _
    have hdm : Measurable fun θ : ℝ => ENNReal.ofReal (d n θ) :=
      ENNReal.measurable_ofReal.comp (hdc n).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hdm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← hform n w hw k hk]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show (ENNReal.ofReal (d n θ)).toReal • k θ = d n θ * k θ
    rw [ENNReal.toReal_ofReal (hd0 n θ), smul_eq_mul]
  have h3 : Tendsto (fun n => (r n : ℂ) * w) atTop (𝓝 w) := by
    have h4 : Tendsto (fun n => (r n : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp hrT
    have h5 := h4.mul_const w
    rwa [Complex.ofReal_one, one_mul] at h5
  have h6 : ContinuousAt g w :=
    hg.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hw)
  have h7 : Tendsto (fun n => (g ((r n : ℂ) * w)).re) atTop (𝓝 (g w).re) :=
    (Complex.continuous_re.tendsto _).comp (h6.tendsto.comp h3)
  have h8 : Tendsto (fun n => (g ((r n : ℂ) * w)).re) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (g w).re) := h7.mono_left Nat.hyperfilter_le_atTop
  simp only [h2] at h1
  exact tendsto_nhds_unique h8 h1

private lemma hz_angle_rep {Y : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ Y {s : ℂ | 0 < s.re})
    (hpos : ∀ s : ℂ, 0 < s.re → 0 ≤ (Y s).re) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ∀ η ξ : ℝ, 0 < η →
      (Y ((η : ℂ) - Complex.I * (ξ : ℂ))).re =
        ∫ θ, 2 * η / ((η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
          + 2 * ξ * Real.sin θ) ∂ρ := by
  have hg : DifferentiableOn ℂ (fun w : ℂ => Y ((1 + w) / (1 - w))) (Metric.ball (0 : ℂ) 1) := by
    have n1 : DifferentiableOn ℂ (fun w : ℂ => 1 + w) (Metric.ball (0 : ℂ) 1) := by fun_prop
    have n2 : DifferentiableOn ℂ (fun w : ℂ => 1 - w) (Metric.ball (0 : ℂ) 1) := by fun_prop
    have h1 : DifferentiableOn ℂ (fun w : ℂ => (1 + w) / (1 - w)) (Metric.ball (0 : ℂ) 1) :=
      n1.div n2 fun w hw => hz_one_sub_ne hw
    exact hholo.comp h1 fun w hw => hz_cayley_re hw
  obtain ⟨ρ, hρ, hrep⟩ := hz_disk_measure hg fun w hw => hpos _ (hz_cayley_re hw)
  refine ⟨ρ, hρ, fun η ξ hη => ?_⟩
  have hD : ∀ θ : ℝ, 0 < (η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
      + 2 * ξ * Real.sin θ := fun θ => hz_den_pos hη (Real.cos_sq_add_sin_sq θ)
  have h := hrep _ (hz_cayley_mem ξ hη)
    (fun θ => 2 * η / ((η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
      + 2 * ξ * Real.sin θ)) ((1 + η ^ 2 + ξ ^ 2) / η)
    (Continuous.div continuous_const
      (((continuous_const.mul (continuous_const.sub Real.continuous_cos)).add
        (continuous_const.add Real.continuous_cos)).add
        (continuous_const.mul Real.continuous_sin)) fun θ => (hD θ).ne')
    (fun θ => by
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (hD θ).le)]
      exact hz_ker_le hη (Real.cos_sq_add_sin_sq θ))
    (fun θ => hz_poissonKernel ξ hη θ)
  exact (congrArg (fun z : ℂ => (Y z).re) (hz_cayley_inv ξ hη)).symm.trans h

/-- Vanishing slope at infinity excludes an atom at `θ ∈ 2πℤ`. -/
private lemma hz_no_atom {Y : ℂ → ℂ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hrep : ∀ η ξ : ℝ, 0 < η → (Y ((η : ℂ) - Complex.I * (ξ : ℂ))).re =
        ∫ θ, 2 * η / ((η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
          + 2 * ξ * Real.sin θ) ∂ρ)
    (hslope : Tendsto (fun η : ℝ => (Y (η : ℂ)).re / η) atTop (𝓝 0)) :
    ∀ᵐ θ ∂ρ, Real.cos θ ≠ 1 := by
  have hA : MeasurableSet {θ : ℝ | Real.cos θ = 1} :=
    (isClosed_eq Real.continuous_cos continuous_const).measurableSet
  have hc1 : ∀ θ : ℝ, 0 ≤ 1 - Real.cos θ := fun θ => sub_nonneg.2 (Real.cos_le_one θ)
  have hc2 : ∀ θ : ℝ, 0 ≤ 1 + Real.cos θ := fun θ => by linarith [Real.neg_one_le_cos θ]
  have hden : ∀ η : ℝ, 1 ≤ η → ∀ θ : ℝ,
      2 ≤ η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ) := fun η hη θ => by
    have h1 : 1 ≤ η ^ 2 := one_le_pow₀ hη
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (hc1 θ)]
  have h1 : Tendsto (fun η : ℝ => ∫ θ, 2 / (η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ)) ∂ρ)
      atTop (𝓝 (∫ θ, ({θ : ℝ | Real.cos θ = 1}.indicator (fun _ => (1 : ℝ))) θ ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun η => ?_
      have hm : Measurable fun θ : ℝ =>
          2 / (η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ)) :=
        measurable_const.div ((measurable_const.mul
          (measurable_const.sub Real.measurable_cos)).add
          (measurable_const.add Real.measurable_cos))
      exact hm.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη
      refine ae_of_all _ fun θ => ?_
      have h2 := hden η hη θ
      rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (by linarith)),
        div_le_one (by linarith)]
      exact h2
    · refine ae_of_all _ fun θ => ?_
      by_cases hθ : Real.cos θ = 1
      · rw [Set.indicator_of_mem (show θ ∈ {θ : ℝ | Real.cos θ = 1} from hθ)]
        refine tendsto_const_nhds.congr fun η => ?_
        rw [hθ]; norm_num
      · rw [Set.indicator_of_notMem (show θ ∉ {θ : ℝ | Real.cos θ = 1} from hθ)]
        have h3 : 0 < 1 - Real.cos θ :=
          lt_of_le_of_ne (hc1 θ) fun h => hθ (by linarith)
        refine Tendsto.div_atTop tendsto_const_nhds ?_
        exact tendsto_atTop_add_const_right _ _
          ((tendsto_pow_atTop two_ne_zero).atTop_mul_const h3)
  have h2 : Tendsto (fun η : ℝ => ∫ θ, 2 / (η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ)) ∂ρ)
      atTop (𝓝 0) := by
    refine hslope.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    have h := hrep η 0 hη
    have e : (η : ℂ) - Complex.I * ((0 : ℝ) : ℂ) = (η : ℂ) := by simp
    rw [e] at h
    rw [h, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show 2 * η / ((η ^ 2 + (0 : ℝ) ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
      + 2 * 0 * Real.sin θ) / η = 2 / (η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ))
    rw [show (η ^ 2 + (0 : ℝ) ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
      + 2 * 0 * Real.sin θ = η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ) by ring,
      div_right_comm, mul_div_cancel_right₀ _ hη.ne']
  have h3 := tendsto_nhds_unique h1 h2
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def,
    ENNReal.toReal_eq_zero_iff] at h3
  have h4 : ρ {θ : ℝ | Real.cos θ = 1} = 0 := h3.resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  simpa only [ne_eq, not_not] using h4
/-! Real-variable side: identification of the boundary measure. -/

private lemma hz_locFin {μ : Measure ℝ}
    (h : Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ⟨{a : ℝ | (2 + x ^ 2)⁻¹ < (1 + a ^ 2)⁻¹}, ?_,
    h.measure_gt_lt_top (by positivity)⟩⟩
  have hc : Continuous fun a : ℝ => (1 + a ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun a => by positivity
  refine (isOpen_lt continuous_const hc).mem_nhds ?_
  show (2 + x ^ 2)⁻¹ < (1 + x ^ 2)⁻¹
  exact inv_strictAnti₀ (by positivity) (by linarith)

private lemma hz_subst (ψ : ℝ → ℝ) (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) =
      ∫ u : ℝ, ψ (ω + t * u) * (1 + u ^ 2)⁻¹ := by
  have h1 : ∫ u : ℝ, ψ (ω + t * u) * (t / (t ^ 2 + (ω + t * u - ω) ^ 2)) =
      |t⁻¹| • ∫ y : ℝ, ψ (ω + y) * (t / (t ^ 2 + (ω + y - ω) ^ 2)) :=
    Measure.integral_comp_mul_left
      (fun y : ℝ => ψ (ω + y) * (t / (t ^ 2 + (ω + y - ω) ^ 2))) t
  have h2 : ∫ y : ℝ, ψ (ω + y) * (t / (t ^ 2 + (ω + y - ω) ^ 2)) =
      ∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) :=
    integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun ξ : ℝ => ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ω
  have h3 : ∫ u : ℝ, ψ (ω + t * u) * (t / (t ^ 2 + (ω + t * u - ω) ^ 2)) =
      t⁻¹ * ∫ u : ℝ, ψ (ω + t * u) * (1 + u ^ 2)⁻¹ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show ψ (ω + t * u) * (t / (t ^ 2 + (ω + t * u - ω) ^ 2)) =
      t⁻¹ * (ψ (ω + t * u) * (1 + u ^ 2)⁻¹)
    rw [hz_scale ht]; ring
  rw [h3, abs_of_pos (inv_pos.2 ht), smul_eq_mul, h2] at h1
  exact (mul_left_cancel₀ (inv_ne_zero ht.ne') h1).symm

private lemma hz_lorentz (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : ℝ, t / (t ^ 2 + (ξ - ω) ^ 2) = Real.pi ∧
      Integrable (fun ξ : ℝ => t / (t ^ 2 + (ξ - ω) ^ 2)) := by
  have h := hz_subst (fun _ => 1) ω ht
  simp only [one_mul] at h
  rw [integral_univ_inv_one_add_sq] at h
  refine ⟨h, ?_⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact Real.pi_ne_zero h.symm

private lemma hz_tendsto_conv {ψ : ℝ → ℝ} (hψ : Continuous ψ) {B : ℝ}
    (hB : ∀ x, ‖ψ x‖ ≤ B) (ω : ℝ) :
    Tendsto (fun t : ℝ => ∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi * ψ ω)) := by
  have hinv : Continuous fun u : ℝ => (1 + u ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun u => by positivity
  have h1 : Tendsto (fun t : ℝ => ∫ u : ℝ, ψ (ω + t * u) * (1 + u ^ 2)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : ℝ, ψ ω * (1 + u ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => B * (1 + u ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul B) ?_
    · refine Eventually.of_forall fun t => ?_
      have hc : Continuous fun u : ℝ => ψ (ω + t * u) := hψ.comp (by fun_prop)
      exact (hc.mul hinv).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun u => ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + u ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
    · refine ae_of_all _ fun u => ?_
      have h2 : Continuous fun t : ℝ => ψ (ω + t * u) := hψ.comp (by fun_prop)
      have h3 : Tendsto (fun t : ℝ => ψ (ω + t * u)) (𝓝 0) (𝓝 (ψ ω)) :=
        h2.tendsto' 0 _ (by simp)
      exact (h3.mono_left nhdsWithin_le_nhds).mul_const _
  rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm (ψ ω)] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hz_subst ψ ω (Set.mem_Ioi.1 ht)).symm

private lemma hz_conv_bound {ψ : ℝ → ℝ} (hi : Integrable ψ) {C : ℝ}
    (hC : ∀ ξ : ℝ, ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) ≤ C) (ω : ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))‖ ≤
      (C * Real.pi + 2 * ∫ ξ : ℝ, ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := hz_lorentz ω ht
  have h3 : ∫ ξ : ℝ, ‖ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))‖ ≤
      ∫ ξ : ℝ, (C * (t / (t ^ 2 + (ξ - ω) ^ 2)) + 2 * ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ξ => norm_nonneg _)
      (((h2.const_mul C).add (hi.norm.const_mul 2)).mul_const _) (ae_of_all _ fun ξ => ?_)
    show ‖ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))‖ ≤
      (C * (t / (t ^ 2 + (ξ - ω) ^ 2)) + 2 * ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t / (t ^ 2 + (ξ - ω) ^ 2))]
    exact hz_ker_bound2 ht ht1 (norm_nonneg _) (hC ξ)
  have h4 : ∫ ξ : ℝ, (C * (t / (t ^ 2 + (ξ - ω) ^ 2)) + 2 * ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹ =
      (C * Real.pi + 2 * ∫ ξ : ℝ, ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹ := by
    rw [integral_mul_const, integral_add (h2.const_mul C) (hi.norm.const_mul 2),
      integral_const_mul, integral_const_mul, h1]
  exact (norm_integral_le_integral_norm _).trans (h3.trans h4.le)

private lemma hz_prod_integrable {μ : Measure ℝ} [SFinite μ]
    (h : Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ => ψ p.1 * (t / (t ^ 2 + (p.1 - p.2) ^ 2)))
      ((volume : Measure ℝ).prod μ) := by
  have hc : Continuous fun ξ : ℝ => ‖ψ ξ‖ * (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) :=
    hψ.norm.mul (by fun_prop)
  have hsc : HasCompactSupport fun ξ : ℝ => ‖ψ ξ‖ * (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) :=
    HasCompactSupport.mul_right (f := fun ξ : ℝ => ‖ψ ξ‖)
      (f' := fun ξ : ℝ => t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) hs.norm
  have hb : Integrable (fun ξ : ℝ => ‖ψ ξ‖ * (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t)) volume :=
    hc.integrable_of_hasCompactSupport hsc
  refine (hb.mul_prod h).mono' ?_ (ae_of_all _ fun p => ?_)
  · have hk : Continuous fun p : ℝ × ℝ => t / (t ^ 2 + (p.1 - p.2) ^ 2) :=
      continuous_const.div (by fun_prop) fun p => by positivity
    exact ((hψ.comp continuous_fst).mul hk).aestronglyMeasurable
  · show ‖ψ p.1 * (t / (t ^ 2 + (p.1 - p.2) ^ 2))‖ ≤
      ‖ψ p.1‖ * (t⁻¹ * (1 + 2 * p.1 ^ 2) + 2 * t) * (1 + p.2 ^ 2)⁻¹
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t / (t ^ 2 + (p.1 - p.2) ^ 2)),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz_ker_bound ht) (norm_nonneg _)

private lemma hz_ext_cont {Y : ℂ → ℂ} (hcont : ContinuousOn Y {s : ℂ | 0 ≤ s.re}) :
    Continuous fun p : ℝ × ℝ => (Y (((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ))).re := by
  have h1 : Continuous fun p : ℝ × ℝ => ((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_fst.max continuous_const)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  refine Complex.continuous_re.comp (hcont.comp_continuous h1 fun p => ?_)
  show 0 ≤ (((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ)).re
  have h2 : (((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ)).re = max p.1 0 := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  rw [h2]
  exact le_max_right _ _

private lemma hz_ext_zero {Y : ℂ → ℂ} (ξ : ℝ) :
    (Y (((max (0 : ℝ) 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re =
      (Y (-Complex.I * (ξ : ℂ))).re := by
  rw [max_self, Complex.ofReal_zero, zero_sub, neg_mul]


/-- General Herglotz–Poisson measure representation on the open right half-plane `ℂ₊` when the
linear slope at infinity vanishes (`Re Y(η) / η → 0`). -/
theorem herglotz_halfPlane_measure {Y : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ Y {s : ℂ | 0 < s.re})
    (hpos : ∀ s : ℂ, 0 < s.re → 0 ≤ (Y s).re)
    (hslope : Tendsto (fun η : ℝ => (Y (η : ℂ)).re / η) atTop (𝓝 0)) :
    ∃ μ : Measure ℝ,
      Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ ∧
      ∀ (η ξ : ℝ), 0 < η →
        (Y ((η : ℂ) - Complex.I * (ξ : ℂ))).re =
          (1 / Real.pi) * ∫ ω : ℝ, (η / (η ^ 2 + (ξ - ω) ^ 2)) ∂μ := by
  obtain ⟨ρ, hρ, hrep⟩ := hz_angle_rep hholo hpos
  have hna := hz_no_atom hrep hslope
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, ∀ θ, W θ = -Real.sin θ / (1 - Real.cos θ) :=
    ⟨_, fun _ => rfl⟩
  have hWm : Measurable W := by
    have e : W = fun θ => -Real.sin θ / (1 - Real.cos θ) := funext hW
    rw [e]
    exact Real.measurable_sin.neg.div (measurable_const.sub Real.measurable_cos)
  have hq : ∀ x : ℝ, 0 ≤ 1 + x ^ 2 := fun x => by positivity
  have hqm : Measurable fun x : ℝ => 1 + x ^ 2 := by fun_prop
  have hdm : Measurable fun x : ℝ => ENNReal.ofReal (1 + x ^ 2) :=
    ENNReal.measurable_ofReal.comp hqm
  have : IsFiniteMeasure (Measure.map W ρ) := Measure.isFiniteMeasure_map ρ W
  refine ⟨ENNReal.ofReal Real.pi •
    (Measure.map W ρ).withDensity (fun x : ℝ => ENNReal.ofReal (1 + x ^ 2)), ?_, ?_⟩
  · refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_withDensity_iff_integrable_smul' hdm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integrable_const (1 : ℝ)).congr (ae_of_all _ fun x => ?_)
    show (1 : ℝ) = (ENNReal.ofReal (1 + x ^ 2)).toReal • (1 + x ^ 2)⁻¹
    rw [ENNReal.toReal_ofReal (hq x), smul_eq_mul, mul_inv_cancel₀ (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)]
  · intro η ξ hη
    have hkn : Measurable fun x : ℝ => η ^ 2 + (ξ - x) ^ 2 := by fun_prop
    have hkm : Measurable fun x : ℝ =>
        (ENNReal.ofReal (1 + x ^ 2)).toReal • (η / (η ^ 2 + (ξ - x) ^ 2)) :=
      hdm.ennreal_toReal.smul (measurable_const.div hkn)
    rw [integral_smul_measure, ENNReal.toReal_ofReal Real.pi_nonneg,
      integral_withDensity_eq_integral_toReal_smul hdm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_map hWm.aemeasurable hkm.aestronglyMeasurable, smul_eq_mul, ← mul_assoc,
      one_div_mul_cancel Real.pi_ne_zero, one_mul, hrep η ξ hη]
    refine integral_congr_ae ?_
    filter_upwards [hna] with θ hθ
    rw [ENNReal.toReal_ofReal (hq _), smul_eq_mul, hW θ]
    exact hz_ker_half (Real.cos_sq_add_sin_sq θ) hθ


/-! ### Positive-real-axis boundary identification and upper-half-plane Herglotz–Poisson inequality -/

private lemma hz_identify_pos {Y : ℂ → ℂ}
    (hcont : ContinuousOn Y {s : ℂ | 0 ≤ s.re ∧ s.im < 0})
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hint : Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ)
    (hrep : ∀ η ξ : ℝ, 0 < η → (Y ((η : ℂ) - Complex.I * (ξ : ℂ))).re =
      (1 / Real.pi) * ∫ ω : ℝ, (η / (η ^ 2 + (ξ - ω) ^ 2)) ∂μ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    ∫ ω, ψ ω ∂μ = ∫ ξ : ℝ, ψ ξ * (Y (-Complex.I * (ξ : ℂ))).re := by
  have h0 : Continuous fun p : ℝ × ℝ =>
      ψ p.2 * (Y (((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ))).re := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : 0 < p.2
    · have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
      have hmap : Continuous fun q : ℝ × ℝ => ((max q.1 0 : ℝ) : ℂ) - Complex.I * (q.2 : ℂ) :=
        (Complex.continuous_ofReal.comp (continuous_fst.max continuous_const)).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
      have hYcont : ContinuousOn (fun q : ℝ × ℝ =>
          (Y (((max q.1 0 : ℝ) : ℂ) - Complex.I * (q.2 : ℂ))).re) {q : ℝ × ℝ | 0 < q.2} := by
        refine Complex.continuous_re.comp_continuousOn (hcont.comp hmap.continuousOn fun q hq => ?_)
        refine ⟨?_, ?_⟩
        · simp [Complex.sub_re, Complex.mul_re]
        · simp [Complex.sub_im, Complex.mul_im]; exact hq
      exact ((hψ.comp continuous_snd).continuousAt).mul (hYcont.continuousAt (hopen.mem_nhds hp))
    · have hnot : p.2 ∉ tsupport ψ := fun hm => hp (hsupp hm)
      have hopen : IsOpen {q : ℝ × ℝ | q.2 ∈ (tsupport ψ)ᶜ} :=
        (isClosed_tsupport ψ).isOpen_compl.preimage continuous_snd
      have hzero : (fun q : ℝ × ℝ =>
          ψ q.2 * (Y (((max q.1 0 : ℝ) : ℂ) - Complex.I * (q.2 : ℂ))).re) =ᶠ[𝓝 p] 0 := by
        filter_upwards [hopen.mem_nhds hnot] with q hq
        simp [image_eq_zero_of_notMem_tsupport hq]
      exact continuousAt_const.congr hzero.symm
  have hL : Continuous fun t : ℝ =>
      ∫ ξ : ℝ, ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re := by
    have h1 : Continuous (Function.uncurry fun (t ξ : ℝ) =>
        ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re) := h0
    have h2 := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure ℝ)) h1 (hs : IsCompact (tsupport ψ))
    have h3 : (fun t : ℝ =>
        ∫ ξ : ℝ, ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re) =
        fun t : ℝ => ∫ ξ in tsupport ψ,
          ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re := by
      funext t
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport hξ, zero_mul]
    rw [h3]
    exact h2
  have hL0 : Tendsto (fun t : ℝ =>
      ∫ ξ : ℝ, ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ξ : ℝ, ψ ξ * (Y (-Complex.I * (ξ : ℂ))).re)) := by
    have h1 := (hL.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [hz_ext_zero] at h1
    exact h1
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hψ
  have hc2 : Continuous fun ξ : ℝ => ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) := hψ.norm.mul (by fun_prop)
  have hs2 : HasCompactSupport fun ξ : ℝ => ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) :=
    HasCompactSupport.mul_right (f := fun ξ : ℝ => ‖ψ ξ‖)
      (f' := fun ξ : ℝ => 1 + 2 * ξ ^ 2) hs.norm
  obtain ⟨C, hC⟩ := hs2.exists_bound_of_continuous hc2
  have hC' : ∀ ξ : ℝ, ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) ≤ C := fun ξ =>
    (Real.le_norm_self _).trans (hC ξ)
  have hi : Integrable ψ volume := hψ.integrable_of_hasCompactSupport hs
  have hR : Tendsto (fun t : ℝ =>
      ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ω, Real.pi * ψ ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω : ℝ => (C * Real.pi + 2 * ∫ ξ : ℝ, ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹) ?_ ?_
      (hint.const_mul _) (ae_of_all _ fun ω => hz_tendsto_conv hψ hB ω)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hz_prod_integrable hint hψ hs (Set.mem_Ioi.1 ht)).integral_prod_right.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact ae_of_all _ fun ω => hz_conv_bound hi hC' ω ht.1 ht.2
  have hR' := hR.const_mul (1 / Real.pi)
  have heq : (fun t : ℝ =>
      (1 / Real.pi) * ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ => ∫ ξ : ℝ, ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.1 ht
    have hsw : ∫ ξ : ℝ, (∫ ω, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) ∂μ) =
        ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ :=
      integral_integral_swap (f := fun ξ ω : ℝ => ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)))
        (hz_prod_integrable hint hψ hs ht0)
    rw [← hsw, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    show (1 / Real.pi) * (∫ ω, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) ∂μ) =
      ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re
    rw [max_eq_left ht0.le, hrep t ξ ht0, integral_const_mul]
    ring
  have h := tendsto_nhds_unique (hR'.congr' heq) hL0
  rw [integral_const_mul, ← mul_assoc, one_div_mul_cancel Real.pi_ne_zero, one_mul] at h
  exact h

private def posTrap (n : ℕ) (ω : ℝ) : ℝ :=
  max 0 (min 1 (min (2 * ((n : ℝ) + 1) * ω - 1) (((n : ℝ) + 2) - ω)))

private lemma posTrap_continuous (n : ℕ) : Continuous (posTrap n) := by
  unfold posTrap; fun_prop

private lemma posTrap_nonneg (n : ℕ) (ω : ℝ) : 0 ≤ posTrap n ω :=
  le_max_left _ _

private lemma posTrap_le_one (n : ℕ) (ω : ℝ) : posTrap n ω ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma posTrap_tsupport_subset (n : ℕ) :
    tsupport (posTrap n) ⊆ Icc (1 / (2 * ((n : ℝ) + 1))) ((n : ℝ) + 2) := by
  refine closure_minimal (fun ω hω => ?_) isClosed_Icc
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have hzero : posTrap n ω = 0 := by
    unfold posTrap
    rcases hnot with hlt | hgt
    · have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have h1 : 2 * ((n : ℝ) + 1) * ω - 1 ≤ 0 := by
        have := (lt_div_iff₀' hpos).mp hlt
        linarith
      exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans h1))
    · have h1 : ((n : ℝ) + 2) - ω ≤ 0 := by linarith
      exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans h1))
  exact hω hzero

private lemma posTrap_hasCompactSupport (n : ℕ) : HasCompactSupport (posTrap n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (posTrap_tsupport_subset n)

private lemma posTrap_tsupport_pos (n : ℕ) : tsupport (posTrap n) ⊆ Ioi (0 : ℝ) := by
  intro ω hω
  have hmem := posTrap_tsupport_subset n hω
  exact lt_of_lt_of_le (by positivity) hmem.1

private lemma posTrap_mono {m n : ℕ} (hmn : m ≤ n) {ω : ℝ} (hω : 0 < ω) :
    posTrap m ω ≤ posTrap n ω := by
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  unfold posTrap
  gcongr

private lemma posTrap_eventually_one {ω : ℝ} (hω : 0 < ω) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → posTrap n ω = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / ω) ω)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 / ω < (n : ℝ) + 1 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1)))
  have hn2 : ω < (n : ℝ) + 1 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1)))
  have h1 : 1 ≤ 2 * ((n : ℝ) + 1) * ω - 1 := by
    have hmul : 1 < ((n : ℝ) + 1) * ω := by
      have := (div_lt_iff₀ hω).mp hn1
      linarith
    linarith
  have h2 : 1 ≤ ((n : ℝ) + 2) - ω := by linarith
  unfold posTrap
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

/-- **Upper-half-plane Herglotz–Poisson inequality on `(0, ∞)` (proved from Mathlib alone):**
For any function `h : ℂ → ℂ` that is holomorphic on `{z | 0 < z.im}`, continuous up to the
positive real axis `{z | 0 < z.re ∧ 0 ≤ z.im}` (allowing arbitrary poles or cuts on `(-∞, 0]`),
Herglotz (`0 ≤ (h z).im` on `{0 < z.im}`), and satisfies vanishing linear growth
`(h (i γ)).im / γ → 0` as `γ → +∞`:
1. `0 ≤ (h (E : ℂ)).im` for all `E > 0`;
2. `E ↦ poissonKernel E₀ γ E * (h (E : ℂ)).im` is Lebesgue integrable on `(0, ∞)` for all
   `E₀ ∈ ℝ` and `γ > 0`;
3. `∫ E in Ioi 0, poissonKernel E₀ γ E * (h (E : ℂ)).im ≤ (h (E₀ + γ i)).im` for all
   `E₀ ∈ ℝ` and `γ > 0`. -/
theorem herglotz_upperHalfPlane_posAxis_poisson_le {h : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hcont : ContinuousOn h {z : ℂ | 0 < z.re ∧ 0 ≤ z.im})
    (hpos : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im)
    (hslope : Tendsto (fun γ : ℝ => (h ((γ : ℂ) * Complex.I)).im / γ) atTop (𝓝 0)) :
    (∀ E : ℝ, 0 < E → 0 ≤ (h (E : ℂ)).im) ∧
    (∀ E₀ γ : ℝ, 0 < γ →
      IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * (h (E : ℂ)).im) (Ioi (0 : ℝ)) volume) ∧
    (∀ E₀ γ : ℝ, 0 < γ →
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (h (E : ℂ)).im) ≤
        (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im) := by
  let Y : ℂ → ℂ := fun s => -Complex.I * h (Complex.I * s)
  have hY_re : ∀ s : ℂ, (Y s).re = (h (Complex.I * s)).im := fun s => by
    simp [Y, Complex.mul_re]
  have hY_holo : DifferentiableOn ℂ Y {s : ℂ | 0 < s.re} := by
    have hmul : DifferentiableOn ℂ (fun s : ℂ => Complex.I * s) {s : ℂ | 0 < s.re} := by fun_prop
    have hcomp : DifferentiableOn ℂ (fun s : ℂ => h (Complex.I * s)) {s : ℂ | 0 < s.re} :=
      hholo.comp hmul fun s hs => by simpa [Complex.mul_im] using hs
    exact (differentiableOn_const (-Complex.I)).mul hcomp
  have hY_cont : ContinuousOn Y {s : ℂ | 0 ≤ s.re ∧ s.im < 0} := by
    have hmul : ContinuousOn (fun s : ℂ => Complex.I * s) {s : ℂ | 0 ≤ s.re ∧ s.im < 0} := by
      fun_prop
    have hcomp : ContinuousOn (fun s : ℂ => h (Complex.I * s)) {s : ℂ | 0 ≤ s.re ∧ s.im < 0} :=
      hcont.comp hmul fun s hs => by
        refine ⟨?_, ?_⟩
        · simpa [Complex.mul_re] using hs.2
        · simpa [Complex.mul_im] using hs.1
    exact continuousOn_const.mul hcomp
  have hY_pos : ∀ s : ℂ, 0 < s.re → 0 ≤ (Y s).re := fun s hs => by
    rw [hY_re]; exact hpos _ (by simpa [Complex.mul_im] using hs)
  have hY_slope : Tendsto (fun η : ℝ => (Y (η : ℂ)).re / η) atTop (𝓝 0) := by
    refine hslope.congr fun η => ?_
    rw [hY_re, mul_comm Complex.I (η : ℂ)]
  have hY_bdry : ∀ E : ℝ, (Y (-Complex.I * (E : ℂ))).re = (h (E : ℂ)).im := fun E => by
    rw [hY_re, show Complex.I * (-Complex.I * (E : ℂ)) = (E : ℂ) by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
  have hY_pt : ∀ E₀ γ : ℝ, (Y ((γ : ℂ) - Complex.I * (E₀ : ℂ))).re =
      (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im := fun E₀ γ => by
    rw [hY_re]
    congr 2
    ring_nf
    rw [Complex.I_sq]
    ring
  have hbdry_nonneg : ∀ E : ℝ, 0 < E → 0 ≤ (h (E : ℂ)).im := by
    intro E hE
    have hpath : ContinuousOn (fun t : ℝ => (h ((E : ℂ) + (t : ℂ) * Complex.I)).im)
        (Ici (0 : ℝ)) := by
      have hm : ContinuousOn (fun t : ℝ => (E : ℂ) + (t : ℂ) * Complex.I) (Ici (0 : ℝ)) := by
        fun_prop
      exact Complex.continuous_im.comp_continuousOn (hcont.comp hm fun t ht => by
        refine ⟨?_, ?_⟩
        · simpa [Complex.add_re, Complex.mul_re] using hE
        · simpa [Complex.add_im, Complex.mul_im] using ht)
    have htend : Tendsto (fun t : ℝ => (h ((E : ℂ) + (t : ℂ) * Complex.I)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (h (E : ℂ)).im) := by
      have h0 := (hpath.continuousWithinAt Set.self_mem_Ici).tendsto.mono_left
        (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
      simpa using h0
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hpos _ (by simpa [Complex.add_im, Complex.mul_im] using Set.mem_Ioi.mp ht)
  obtain ⟨μ, hint, hrep⟩ := herglotz_halfPlane_measure hY_holo hY_pos hY_slope
  have : IsLocallyFiniteMeasure μ := hz_locFin hint
  have hcore : ∀ E₀ γ : ℝ, 0 < γ →
      IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * (h (E : ℂ)).im) (Ioi (0 : ℝ)) volume ∧
      (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * (h (E : ℂ)).im) ≤
        (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im := by
    intro E₀ γ hγ
    set K : ℝ → ℝ := fun E => γ / (γ ^ 2 + (E₀ - E) ^ 2)
    have hK_cont : Continuous K :=
      continuous_const.div (by fun_prop) fun E => by positivity
    have hK_nonneg : ∀ E : ℝ, 0 ≤ K E := fun E => by
      dsimp only [K]; positivity
    have hK_int_μ : Integrable K μ := by
      refine (hint.const_mul (γ⁻¹ * (1 + 2 * E₀ ^ 2) + 2 * γ)).mono' hK_cont.aestronglyMeasurable
        (ae_of_all _ fun E => ?_)
      rw [Real.norm_of_nonneg (hK_nonneg E)]
      exact hz_ker_bound hγ
    have hK_eq_pk : ∀ E : ℝ, poissonKernel E₀ γ E = (1 / Real.pi) * K E := fun E => by
      dsimp only [poissonKernel, K]
      rw [show (E - E₀) ^ 2 + γ ^ 2 = γ ^ 2 + (E₀ - E) ^ 2 by ring]
      ring
    have hμ_int_eq : (1 / Real.pi) * ∫ E, K E ∂μ = (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im := by
      rw [← hrep γ E₀ hγ, hY_pt E₀ γ]
    have hμ_nonneg : 0 ≤ ∫ E, K E ∂μ :=
      integral_nonneg fun E => hK_nonneg E
    -- For each n, `posTrap n * K` is continuous, compactly supported in `(0, ∞)`
    have hstep : ∀ n : ℕ,
        ∫⁻ E in Ioi (0 : ℝ), ENNReal.ofReal (posTrap n E * K E * (h (E : ℂ)).im) ≤
          ENNReal.ofReal (∫ E, K E ∂μ) := by
      intro n
      set ψ : ℝ → ℝ := fun E => posTrap n E * K E
      have hψ_cont : Continuous ψ := (posTrap_continuous n).mul hK_cont
      have hψ_supp : tsupport ψ ⊆ Ioi (0 : ℝ) :=
        (tsupport_mul_subset_left (f := posTrap n) (g := K)).trans (posTrap_tsupport_pos n)
      have hψ_cs : HasCompactSupport ψ := (posTrap_hasCompactSupport n).mul_right
      have hid := hz_identify_pos hY_cont hint hrep hψ_cont hψ_cs hψ_supp
      simp_rw [hY_bdry] at hid
      have hψ_le_μ : ∫ E, ψ E ∂μ ≤ ∫ E, K E ∂μ := by
        have hψ_int_μ : Integrable ψ μ :=
          hK_int_μ.mono' hψ_cont.aestronglyMeasurable (ae_of_all _ fun E => by
            rw [Real.norm_of_nonneg (mul_nonneg (posTrap_nonneg n E) (hK_nonneg E))]
            exact mul_le_of_le_one_left (hK_nonneg E) (posTrap_le_one n E))
        exact integral_mono hψ_int_μ hK_int_μ fun E =>
          mul_le_of_le_one_left (hK_nonneg E) (posTrap_le_one n E)
      have hprod_cont : Continuous fun E : ℝ => ψ E * (h (E : ℂ)).im := by
        rw [continuous_iff_continuousAt]
        intro E
        by_cases hE : 0 < E
        · have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
          have hhc : ContinuousOn (fun x : ℝ => (h (x : ℂ)).im) (Ioi (0 : ℝ)) :=
            Complex.continuous_im.comp_continuousOn
              (hcont.comp Complex.continuous_ofReal.continuousOn fun x hx =>
                ⟨by simpa using hx, by simp⟩)
          exact hψ_cont.continuousAt.mul (hhc.continuousAt (hopen.mem_nhds hE))
        · have hnot : E ∉ tsupport ψ := fun hm => hE (hψ_supp hm)
          have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
          have hzero : (fun x : ℝ => ψ x * (h (x : ℂ)).im) =ᶠ[𝓝 E] 0 := by
            filter_upwards [hopen.mem_nhds hnot] with x hx
            simp [image_eq_zero_of_notMem_tsupport hx]
          exact continuousAt_const.congr hzero.symm
      have hprod_cs : HasCompactSupport fun E : ℝ => ψ E * (h (E : ℂ)).im :=
        hψ_cs.mul_right
      have hprod_int : Integrable (fun E : ℝ => ψ E * (h (E : ℂ)).im) volume :=
        hprod_cont.integrable_of_hasCompactSupport hprod_cs
      have hprod_nonneg : ∀ E : ℝ, 0 ≤ ψ E * (h (E : ℂ)).im := fun E => by
        by_cases hE : 0 < E
        · exact mul_nonneg (mul_nonneg (posTrap_nonneg n E) (hK_nonneg E)) (hbdry_nonneg E hE)
        · have hnot : E ∉ tsupport ψ := fun hm => hE (hψ_supp hm)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      have hset_eq : ∫ E in Ioi (0 : ℝ), ψ E * (h (E : ℂ)).im = ∫ E, ψ E * (h (E : ℂ)).im := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun E hE => ?_
        have hnot : E ∉ tsupport ψ := fun hm => hE (hψ_supp hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      rw [← ofReal_integral_eq_lintegral_ofReal hprod_int.integrableOn
        (ae_of_all _ fun E => hprod_nonneg E), hset_eq, ← hid]
      exact ENNReal.ofReal_le_ofReal hψ_le_μ
    -- Monotone convergence via `lintegral_iSup` on `Ioi 0`
    have hcont_pos : ContinuousOn (fun E : ℝ => K E * (h (E : ℂ)).im) (Ioi (0 : ℝ)) := by
      have hhc : ContinuousOn (fun x : ℝ => (h (x : ℂ)).im) (Ioi (0 : ℝ)) :=
        Complex.continuous_im.comp_continuousOn
          (hcont.comp Complex.continuous_ofReal.continuousOn fun x hx =>
            ⟨by simpa using hx, by simp⟩)
      exact hK_cont.continuousOn.mul hhc
    have haesm_pos : AEStronglyMeasurable (fun E : ℝ => K E * (h (E : ℂ)).im)
        (volume.restrict (Ioi (0 : ℝ))) :=
      hcont_pos.aestronglyMeasurable measurableSet_Ioi
    have hmeas_n : ∀ n : ℕ,
        AEMeasurable (fun E : ℝ => ENNReal.ofReal (posTrap n E * K E * (h (E : ℂ)).im))
          (volume.restrict (Ioi (0 : ℝ))) := fun n =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((posTrap_continuous n).aestronglyMeasurable.mul haesm_pos).aemeasurable.congr
          (ae_of_all _ fun E => by show posTrap n E * (K E * (h (E : ℂ)).im) = _; ring))
    have hmono_n : ∀ᵐ E ∂(volume.restrict (Ioi (0 : ℝ))),
        Monotone (fun n : ℕ => ENNReal.ofReal (posTrap n E * K E * (h (E : ℂ)).im)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE m n hmn => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 ≤ K E * (h (E : ℂ)).im := mul_nonneg (hK_nonneg E) (hbdry_nonneg E hE)
      have h2 := mul_le_mul_of_nonneg_right (posTrap_mono hmn hE) h1
      linarith
    have hsup_eq : ∀ᵐ E ∂(volume.restrict (Ioi (0 : ℝ))),
        (⨆ n : ℕ, ENNReal.ofReal (posTrap n E * K E * (h (E : ℂ)).im)) =
          ENNReal.ofReal (K E * (h (E : ℂ)).im) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE => ?_
      refine le_antisymm ?_ ?_
      · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ K E * (h (E : ℂ)).im := mul_nonneg (hK_nonneg E) (hbdry_nonneg E hE)
        have h2 := mul_le_mul_of_nonneg_right (posTrap_le_one n E) h1
        linarith
      · obtain ⟨N, hN⟩ := posTrap_eventually_one hE
        refine le_iSup_of_le N ?_
        rw [hN N le_rfl, one_mul]
    have hlint_le : ∫⁻ E in Ioi (0 : ℝ), ENNReal.ofReal (K E * (h (E : ℂ)).im) ≤
        ENNReal.ofReal (∫ E, K E ∂μ) := by
      rw [← lintegral_congr_ae hsup_eq, lintegral_iSup' hmeas_n hmono_n]
      exact iSup_le hstep
    have hKh_int : IntegrableOn (fun E : ℝ => K E * (h (E : ℂ)).im) (Ioi (0 : ℝ)) volume := by
      refine ⟨haesm_pos, ?_⟩
      have heq : ∫⁻ E in Ioi (0 : ℝ), ‖K E * (h (E : ℂ)).im‖ₑ =
          ∫⁻ E in Ioi (0 : ℝ), ENNReal.ofReal (K E * (h (E : ℂ)).im) := by
        refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE => ?_)
        exact Real.eNorm_eq_ofReal (mul_nonneg (hK_nonneg E) (hbdry_nonneg E hE))
      rw [HasFiniteIntegral, heq]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    have hKh_le : ∫ E in Ioi (0 : ℝ), K E * (h (E : ℂ)).im ≤ ∫ E, K E ∂μ := by
      have hof : ENNReal.ofReal (∫ E in Ioi (0 : ℝ), K E * (h (E : ℂ)).im) ≤
          ENNReal.ofReal (∫ E, K E ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hKh_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE =>
            mul_nonneg (hK_nonneg E) (hbdry_nonneg E hE))]
        exact hlint_le
      exact (ENNReal.ofReal_le_ofReal_iff hμ_nonneg).mp hof
    refine ⟨?_, ?_⟩
    · have hfun : (fun E : ℝ => poissonKernel E₀ γ E * (h (E : ℂ)).im) =
          fun E : ℝ => (1 / Real.pi) * (K E * (h (E : ℂ)).im) := by
        funext E; rw [hK_eq_pk, mul_assoc]
      rw [hfun]
      exact hKh_int.const_mul (1 / Real.pi)
    · have hfun : (fun E : ℝ => poissonKernel E₀ γ E * (h (E : ℂ)).im) =
          fun E : ℝ => (1 / Real.pi) * (K E * (h (E : ℂ)).im) := by
        funext E; rw [hK_eq_pk, mul_assoc]
      rw [hfun, integral_const_mul, ← hμ_int_eq]
      exact mul_le_mul_of_nonneg_left hKh_le (by positivity)
  exact ⟨hbdry_nonneg, fun E₀ γ hγ => (hcore E₀ γ hγ).1, fun E₀ γ hγ => (hcore E₀ γ hγ).2⟩

/-- **Purely absolutely continuous Herglotz measure on `(0, ∞)` without assuming continuity up to `(0, ∞)`**
(Theorem 2.1(3) Step 8 and Theorem 3.1(1),(3) Step 2):
If `h : ℂ → ℂ` is holomorphic on `{z | 0 < z.im}`, Herglotz (`0 ≤ (h z).im`), has zero linear
growth `(h (i γ)).im / γ → 0` as `γ → ∞`, and is locally uniformly bounded above on `(0, ∞)`
(`∀ a b, 0 < a → a ≤ b → ∃ M ≥ 0, ∀ E ∈ [a, b], ∀ γ ∈ (0, 1], (h (E + i γ)).im ≤ M`), then:
1. There exists a nonnegative Borel measure `μ` on `ℝ` representing `Im h(E₀ + i γ)` with
   **zero linear term `a_lin = 0`** (`(h (E₀ + i γ)).im = (1/π) ∫ γ / ((E₀ - ω)² + γ²) dμ(ω)`);
2. On `(0, ∞)`, `μ` is **purely absolutely continuous** with respect to Lebesgue measure
   (`μ.restrict (Ioi 0) ≪ volume.restrict (Ioi 0)`, zero singular part on `(0, ∞)`);
3. Its nonnegative measurable boundary density `f(E) := ((μ.restrict (Ioi 0)).rnDeriv (volume.restrict (Ioi 0)) E).toReal`
   satisfies `∫ E in Ioi 0, poissonKernel E₀ γ E * f E ≤ (h (E₀ + i γ)).im` for all `E₀ ∈ ℝ`, `γ > 0`
   (by dropping the nonnegative bound-state measure `μ((-∞, 0])`). -/
theorem herglotz_upperHalfPlane_posAxis_ac {h : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hpos : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im)
    (hslope : Tendsto (fun γ : ℝ => (h ((γ : ℂ) * Complex.I)).im / γ) atTop (𝓝 0))
    (hloc_bdd : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ E ∈ Icc a b, ∀ γ ∈ Ioc (0 : ℝ) 1,
        (h ((E : ℂ) + (γ : ℂ) * Complex.I)).im ≤ M) :
    ∃ (μ : Measure ℝ),
      Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ ∧
      (∀ E₀ γ : ℝ, 0 < γ →
        (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im =
          (1 / Real.pi) * ∫ ω : ℝ, (γ / (γ ^ 2 + (E₀ - ω) ^ 2)) ∂μ) ∧
      (μ.restrict (Ioi (0 : ℝ)) ≪ volume.restrict (Ioi (0 : ℝ))) ∧
      (∃ f : ℝ → ℝ, (∀ E, 0 ≤ f E) ∧
        μ.restrict (Ioi (0 : ℝ)) =
          (volume.restrict (Ioi (0 : ℝ))).withDensity (fun E => ENNReal.ofReal (f E)) ∧
        ∀ E₀ γ : ℝ, 0 < γ →
          IntegrableOn (fun E : ℝ => poissonKernel E₀ γ E * f E) (Ioi (0 : ℝ)) volume ∧
          (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * f E) =
            (1 / Real.pi) * ∫ ω in Ioi (0 : ℝ), (γ / (γ ^ 2 + (E₀ - ω) ^ 2)) ∂μ ∧
          (∫ E in Ioi (0 : ℝ), poissonKernel E₀ γ E * f E) ≤
            (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im) := by
  let Y : ℂ → ℂ := fun s => -Complex.I * h (Complex.I * s)
  have hY_re : ∀ s : ℂ, (Y s).re = (h (Complex.I * s)).im := fun s => by
    simp [Y, Complex.mul_re]
  have hY_holo : DifferentiableOn ℂ Y {s : ℂ | 0 < s.re} := by
    have hmul : DifferentiableOn ℂ (fun s : ℂ => Complex.I * s) {s : ℂ | 0 < s.re} := by fun_prop
    have hcomp : DifferentiableOn ℂ (fun s : ℂ => h (Complex.I * s)) {s : ℂ | 0 < s.re} :=
      hholo.comp hmul fun s hs => by simpa [Complex.mul_im] using hs
    exact (differentiableOn_const (-Complex.I)).mul hcomp
  have hY_pos : ∀ s : ℂ, 0 < s.re → 0 ≤ (Y s).re := fun s hs => by
    rw [hY_re]; exact hpos _ (by simpa [Complex.mul_im] using hs)
  have hY_slope : Tendsto (fun η : ℝ => (Y (η : ℂ)).re / η) atTop (𝓝 0) := by
    refine hslope.congr fun η => ?_
    rw [hY_re, mul_comm Complex.I (η : ℂ)]
  have hY_pt : ∀ E₀ γ : ℝ, (Y ((γ : ℂ) - Complex.I * (E₀ : ℂ))).re =
      (h ((E₀ : ℂ) + (γ : ℂ) * Complex.I)).im := fun E₀ γ => by
    rw [hY_re]; congr 2; ring_nf; rw [Complex.I_sq]; ring
  obtain ⟨μ, hint, hrep⟩ := herglotz_halfPlane_measure hY_holo hY_pos hY_slope
  haveI : IsLocallyFiniteMeasure μ := hz_locFin hint
  haveI : SigmaFinite μ := inferInstance
  -- Step 1: On any compact [a, b] ⊂ (0, ∞), ∫ ψ dμ ≤ M * ∫ ψ dE for all continuous ψ ≥ 0 with tsupport ψ ⊆ [a, b]
  have h_test_le : ∀ {a b M : ℝ} (_ha : 0 < a) (_hab : a ≤ b) (hM0 : 0 ≤ M)
      (_hM : ∀ E ∈ Icc a b, ∀ γ ∈ Ioc (0 : ℝ) 1, (h ((E : ℂ) + (γ : ℂ) * Complex.I)).im ≤ M)
      {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hsupp : tsupport ψ ⊆ Icc a b),
      ∫ ω, ψ ω ∂μ ≤ M * ∫ ξ : ℝ, ψ ξ := by
    intro a b M _ha _hab hM0 hM ψ hψ hψ0 hsupp
    have hs : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hsupp
    obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hψ
    have hc2 : Continuous fun ξ : ℝ => ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) := hψ.norm.mul (by fun_prop)
    have hs2 : HasCompactSupport fun ξ : ℝ => ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) :=
      HasCompactSupport.mul_right (f := fun ξ : ℝ => ‖ψ ξ‖)
        (f' := fun ξ : ℝ => 1 + 2 * ξ ^ 2) hs.norm
    obtain ⟨C, hC⟩ := hs2.exists_bound_of_continuous hc2
    have hC' : ∀ ξ : ℝ, ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) ≤ C := fun ξ =>
      (Real.le_norm_self _).trans (hC ξ)
    have hi : Integrable ψ volume := hψ.integrable_of_hasCompactSupport hs
    have hR : Tendsto (fun t : ℝ =>
        ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ ω, Real.pi * ψ ω ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω : ℝ => (C * Real.pi + 2 * ∫ ξ : ℝ, ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹) ?_ ?_
        (hint.const_mul _) (ae_of_all _ fun ω => hz_tendsto_conv hψ hB ω)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hz_prod_integrable hint hψ hs (Set.mem_Ioi.1 ht)).integral_prod_right.aestronglyMeasurable
      · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        exact ae_of_all _ fun ω => hz_conv_bound hi hC' ω ht.1 ht.2
    have hR' : Tendsto (fun t : ℝ =>
        (1 / Real.pi) * ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ ω, ψ ω ∂μ)) := by
      have h1 := hR.const_mul (1 / Real.pi)
      rwa [integral_const_mul, ← mul_assoc, one_div_mul_cancel Real.pi_ne_zero, one_mul] at h1
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (1 / Real.pi) * ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ ≤ M * ∫ ξ : ℝ, ψ ξ := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have hsw : ∫ ξ : ℝ, (∫ ω, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) ∂μ) =
          ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ :=
        integral_integral_swap (f := fun ξ ω : ℝ => ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)))
          (hz_prod_integrable hint hψ hs ht.1)
      have hint_left : Integrable (fun ξ : ℝ =>
          (1 / Real.pi) * ∫ ω, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) ∂μ) volume :=
        ((hz_prod_integrable hint hψ hs ht.1).integral_prod_left).const_mul (1 / Real.pi)
      rw [← hsw, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono hint_left (hi.const_mul M) fun ξ => ?_
      have heq_ξ : (1 / Real.pi) * ∫ ω, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) ∂μ =
          ψ ξ * (h ((ξ : ℂ) + (t : ℂ) * Complex.I)).im := by
        rw [integral_const_mul, ← hY_pt ξ t, hrep t ξ ht.1]; ring
      rw [heq_ξ]
      by_cases hξ : ξ ∈ Icc a b
      · rw [mul_comm M (ψ ξ)]
        exact mul_le_mul_of_nonneg_left (hM ξ hξ t ht) (hψ0 ξ)
      · have hnot : ξ ∉ tsupport ψ := fun hm => hξ (hsupp hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, mul_zero]
    exact le_of_tendsto hR' hle_ev
  -- Step 2: For any open W ⊆ Ioo a b, μ W ≤ ENNReal.ofReal M * volume W via inner regularity + Urysohn!
  have h_open_le : ∀ {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM0 : 0 ≤ M)
      (hM : ∀ E ∈ Icc a b, ∀ γ ∈ Ioc (0 : ℝ) 1, (h ((E : ℂ) + (γ : ℂ) * Complex.I)).im ≤ M)
      {W : Set ℝ} (hW : IsOpen W) (hWsub : W ⊆ Ioo a b),
      μ W ≤ ENNReal.ofReal M * volume W := by
    intro a b M ha hab hM0 hM W hW hWsub
    rw [hW.measure_eq_iSup_isCompact μ]
    refine iSup₂_le fun K hKW => iSup_le fun hK => ?_
    by_cases hKne : K.Nonempty
    · obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_cthickening_subset_open hW hKW
      let ψ : ℝ → ℝ := fun x => max 0 (1 - (2 / r) * Metric.infDist x K)
      have hψ_cont : Continuous ψ := by
        unfold ψ
        exact continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K)))
      have hψ0 : ∀ x, 0 ≤ ψ x := fun x => le_max_left _ _
      have hψ1 : ∀ x, ψ x ≤ 1 := fun x => max_le zero_le_one (by
        have h1 : 0 ≤ (2 / r) * Metric.infDist x K := mul_nonneg (by positivity) Metric.infDist_nonneg
        linarith)
      have hψ_on_K : ∀ x ∈ K, ψ x = 1 := fun x hx => by
        simp [ψ, Metric.infDist_zero_of_mem hx]
      have hψ_supp : tsupport ψ ⊆ Metric.cthickening (r / 2) K := by
        refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
        have hle_dist : Metric.infDist x K ≤ r / 2 := by
          by_contra hgt
          push_neg at hgt
          have hle0 : 1 - (2 / r) * Metric.infDist x K ≤ 0 := by
            have : 1 < (2 / r) * Metric.infDist x K := by
              have := mul_lt_mul_of_pos_left hgt (show (0 : ℝ) < 2 / r by positivity)
              rwa [show (2 / r) * (r / 2) = 1 by field_simp [hr_pos.ne']] at this
            linarith
          exact hx (max_eq_left hle0)
        rw [Metric.mem_cthickening_iff, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hKne)]
        exact ENNReal.ofReal_le_ofReal hle_dist
      have hcth_sub : Metric.cthickening (r / 2) K ⊆ W :=
        (Metric.cthickening_mono (by linarith : r / 2 ≤ r) K).trans hr_sub
      have hsupp_Icc : tsupport ψ ⊆ Icc a b :=
        hψ_supp.trans (hcth_sub.trans (hWsub.trans Ioo_subset_Icc_self))
      have htest := h_test_le ha hab hM0 hM hψ_cont hψ0 hsupp_Icc
      have hψ_cs : HasCompactSupport ψ :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hsupp_Icc
      have hψ_int_μ : Integrable ψ μ := hψ_cont.integrable_of_hasCompactSupport hψ_cs
      have hψ_int_vol : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_cs
      have hK_le : μ K ≤ ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ := by
        calc μ K = ∫⁻ x, K.indicator 1 x ∂μ := (lintegral_indicator_one hK.measurableSet).symm
          _ ≤ ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ := lintegral_mono fun x => by
              by_cases hx : x ∈ K
              · simp [hx, hψ_on_K x hx]
              · simp [hx]
      have hvol_le : ∫⁻ x, ENNReal.ofReal (ψ x) ≤ volume W := by
        calc ∫⁻ x, ENNReal.ofReal (ψ x)
            ≤ ∫⁻ x, W.indicator 1 x := lintegral_mono fun x => by
              by_cases hx : x ∈ W
              · simp only [Set.indicator_of_mem hx, Pi.one_apply]
                exact ENNReal.ofReal_le_one.mpr (hψ1 x)
              · have hnot : x ∉ tsupport ψ := fun hm => hx (hcth_sub (hψ_supp hm))
                simp [hx, image_eq_zero_of_notMem_tsupport hnot]
          _ = volume W := lintegral_indicator_one hW.measurableSet
      rw [← ofReal_integral_eq_lintegral_ofReal hψ_int_μ (ae_of_all _ hψ0)] at hK_le
      rw [← ofReal_integral_eq_lintegral_ofReal hψ_int_vol (ae_of_all _ hψ0)] at hvol_le
      calc μ K ≤ ENNReal.ofReal (∫ x, ψ x ∂μ) := hK_le
        _ ≤ ENNReal.ofReal (M * ∫ x, ψ x) := ENNReal.ofReal_le_ofReal htest
        _ = ENNReal.ofReal M * ENNReal.ofReal (∫ x, ψ x) := ENNReal.ofReal_mul hM0
        _ ≤ ENNReal.ofReal M * volume W := by gcongr
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, measure_empty]
      exact bot_le
  -- Step 3: Deduce μ.restrict (Ioi 0) ≪ volume.restrict (Ioi 0) by covering Ioi 0 with Ioo (1/(n+2)) (n+2)
  have hac_Ioo : ∀ a b : ℝ, 0 < a → a ≤ b → μ.restrict (Ioo a b) ≪ volume.restrict (Ioo a b) := by
    intro a b ha hab
    obtain ⟨M, hM0, hM⟩ := hloc_bdd a b ha hab
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 => ?_
    rw [Measure.restrict_apply' measurableSet_Ioo] at hs0 ⊢
    -- For every ε > 0, pick open U ⊇ s ∩ Ioo a b with volume U < ε, then W = U ∩ Ioo a b
    by_contra hne0
    have hpos_μ : 0 < μ (s ∩ Ioo a b) := pos_iff_ne_zero.mpr hne0
    have hle_all : ∀ ε : ENNReal, 0 < ε → μ (s ∩ Ioo a b) ≤ ENNReal.ofReal M * ε := by
      intro ε hε
      obtain ⟨U, hU_sub, hU_open, hU_lt⟩ := (s ∩ Ioo a b).exists_isOpen_lt_add (by rw [hs0]; exact ENNReal.zero_ne_top) hε.ne'
      rw [hs0, zero_add] at hU_lt
      have hW_open : IsOpen (U ∩ Ioo a b) := hU_open.inter isOpen_Ioo
      have hW_sub : s ∩ Ioo a b ⊆ U ∩ Ioo a b := Set.subset_inter hU_sub Set.inter_subset_right
      calc μ (s ∩ Ioo a b) ≤ μ (U ∩ Ioo a b) := measure_mono hW_sub
        _ ≤ ENNReal.ofReal M * volume (U ∩ Ioo a b) := h_open_le ha hab hM0 hM hW_open Set.inter_subset_right
        _ ≤ ENNReal.ofReal M * volume U := by gcongr; exact Set.inter_subset_left
        _ ≤ ENNReal.ofReal M * ε := by gcongr
    by_cases hM_zero : M = 0
    · have h0 := hle_all 1 one_pos
      rw [hM_zero, ENNReal.ofReal_zero, zero_mul] at h0
      exact hne0 (le_antisymm h0 bot_le)
    · have hM_pos : 0 < ENNReal.ofReal M := ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hM0 (Ne.symm hM_zero))
      have hM_top : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
      have h_le0 : μ (s ∩ Ioo a b) ≤ 0 := by
        refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
        rw [zero_add]
        have hε : 0 < (δ : ENNReal) / ENNReal.ofReal M :=
          ENNReal.div_pos (ENNReal.coe_pos.mpr hδ).ne' hM_top
        have h1 := hle_all ((δ : ENNReal) / ENNReal.ofReal M) hε
        rwa [ENNReal.mul_div_cancel hM_pos.ne' hM_top] at h1
      exact hne0 (le_antisymm h_le0 bot_le)
  have hac : μ.restrict (Ioi (0 : ℝ)) ≪ volume.restrict (Ioi (0 : ℝ)) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    have hcov : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / x) x)
        refine ⟨n, ?_, ?_⟩
        · have h1 : 1 / x < (n : ℝ) + 2 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
          exact (div_lt_iff₀ (by positivity)).mpr (by
            have := (div_lt_iff₀ hx).mp h1; linarith)
        · exact lt_of_le_of_lt (le_max_right _ _) (by linarith)
      · rintro ⟨n, h1, _⟩
        exact lt_trans (by positivity) h1
    rw [Measure.restrict_apply hs, hcov, Set.inter_iUnion]
    refine measure_iUnion_null fun n => ?_
    have hsub : Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ⊆ Ioi (0 : ℝ) :=
      fun x hx => lt_trans (by positivity) hx.1
    have hvol0 : volume.restrict (Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)) s = 0 := by
      rw [Measure.restrict_apply hs]
      rw [Measure.restrict_apply hs] at hs0
      exact measure_mono_null (Set.inter_subset_inter_right s hsub) hs0
    have hμ0 := hac_Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) (by positivity) (by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith) hvol0
    rwa [Measure.restrict_apply hs] at hμ0
  -- Step 4: Extract Radon--Nikodym density f = (d(μ|_{Ioi 0})/d(vol|_{Ioi 0})).toReal and prove Poisson bound!
  let μpos := μ.restrict (Ioi (0 : ℝ))
  let νpos := volume.restrict (Ioi (0 : ℝ))
  let g := μpos.rnDeriv νpos
  let f : ℝ → ℝ := fun E => (g E).toReal
  have hwd : νpos.withDensity g = μpos := Measure.withDensity_rnDeriv_eq μpos νpos hac
  have hg_lt_top : ∀ᵐ E ∂νpos, g E < ⊤ := Measure.rnDeriv_lt_top μpos νpos
  have hwd_f : μpos = νpos.withDensity (fun E => ENNReal.ofReal (f E)) := by
    rw [← hwd]
    exact withDensity_congr_ae (hg_lt_top.mono fun E hE => (ENNReal.ofReal_toReal hE.ne).symm)
  refine ⟨μ, hint, fun E₀ γ hγ => by rw [← hY_pt E₀ γ, hrep γ E₀ hγ], hac, f,
    fun _ => ENNReal.toReal_nonneg, hwd_f, fun E₀ γ hγ => ?_⟩
  set K : ℝ → ℝ := fun E => γ / (γ ^ 2 + (E₀ - E) ^ 2)
  have hK_cont : Continuous K := continuous_const.div (by fun_prop) fun E => by positivity
  have hK_nonneg : ∀ E : ℝ, 0 ≤ K E := fun E => by dsimp only [K]; positivity
  have hK_int_μ : Integrable K μ :=
    (hint.const_mul (γ⁻¹ * (1 + 2 * E₀ ^ 2) + 2 * γ)).mono' hK_cont.aestronglyMeasurable
      (ae_of_all _ fun E => by rw [Real.norm_of_nonneg (hK_nonneg E)]; exact hz_ker_bound hγ)
  have hK_int_μpos : Integrable K μpos := hK_int_μ.restrict
  have hKf_int : Integrable (fun E => K E * f E) νpos := by
    have h1 : Integrable (fun E => (g E).toReal * K E) νpos := by
      have hmeas : AEStronglyMeasurable (fun E => (g E).toReal * K E) νpos :=
        (Measure.measurable_rnDeriv μpos νpos).ennreal_toReal.aestronglyMeasurable.mul
          hK_cont.aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      have heq : ∫⁻ E, ‖(g E).toReal * K E‖ₑ ∂νpos = ∫⁻ E, g E * ENNReal.ofReal (K E) ∂νpos := by
        refine lintegral_congr_ae ?_
        filter_upwards [hg_lt_top] with E hE
        rw [Real.eNorm_eq_ofReal (mul_nonneg ENNReal.toReal_nonneg (hK_nonneg E)),
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hE.ne]
      have hwd_int : ∫⁻ E, g E * ENNReal.ofReal (K E) ∂νpos = ∫⁻ E, ENNReal.ofReal (K E) ∂μpos := by
        have h1 := lintegral_withDensity_eq_lintegral_mul νpos (Measure.measurable_rnDeriv μpos νpos)
          (ENNReal.measurable_ofReal.comp hK_cont.measurable)
        rw [hwd] at h1
        exact h1.symm
      rw [HasFiniteIntegral, heq, hwd_int]
      have hfin : ∫⁻ E, ‖K E‖ₑ ∂μpos < ⊤ := hK_int_μpos.2
      refine lt_of_eq_of_lt ?_ hfin
      refine lintegral_congr fun E => (Real.eNorm_eq_ofReal (hK_nonneg E)).symm
    exact h1.congr (ae_of_all _ fun E => by simp only [f, mul_comm])
  have hKf_eq_pos : ∫ E in Ioi (0 : ℝ), K E * f E = ∫ E in Ioi (0 : ℝ), K E ∂μ := by
    have hwd_int : ∫⁻ E, g E * ENNReal.ofReal (K E) ∂νpos = ∫⁻ E, ENNReal.ofReal (K E) ∂μpos := by
      have h1 := lintegral_withDensity_eq_lintegral_mul νpos (Measure.measurable_rnDeriv μpos νpos)
        (ENNReal.measurable_ofReal.comp hK_cont.measurable)
      rw [hwd] at h1
      exact h1.symm
    have heq_lint : ∫⁻ E, ENNReal.ofReal (K E * f E) ∂νpos = ∫⁻ E, ENNReal.ofReal (K E) ∂μpos := by
      calc ∫⁻ E, ENNReal.ofReal (K E * f E) ∂νpos
          = ∫⁻ E, g E * ENNReal.ofReal (K E) ∂νpos := by
            refine lintegral_congr_ae ?_
            filter_upwards [hg_lt_top] with E hE
            rw [ENNReal.ofReal_mul (hK_nonneg E), ENNReal.ofReal_toReal hE.ne, mul_comm]
        _ = ∫⁻ E, ENNReal.ofReal (K E) ∂μpos := hwd_int
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun E _ => mul_nonneg (hK_nonneg E) ENNReal.toReal_nonneg)
      (setIntegral_nonneg measurableSet_Ioi fun E _ => hK_nonneg E)).mp
      (by rwa [ofReal_integral_eq_lintegral_ofReal hKf_int (ae_of_all _ fun E => mul_nonneg (hK_nonneg E) ENNReal.toReal_nonneg),
               ofReal_integral_eq_lintegral_ofReal hK_int_μpos (ae_of_all _ hK_nonneg)])
  have hKf_le : ∫ E in Ioi (0 : ℝ), K E * f E ≤ ∫ E, K E ∂μ := by
    rw [hKf_eq_pos]
    exact setIntegral_le_integral hK_int_μ (ae_of_all _ hK_nonneg)
  have hK_eq_pk : ∀ E : ℝ, poissonKernel E₀ γ E = (1 / Real.pi) * K E := fun E => by
    dsimp only [poissonKernel, K]
    rw [show (E - E₀) ^ 2 + γ ^ 2 = γ ^ 2 + (E₀ - E) ^ 2 by ring]; ring
  have hfun : (fun E : ℝ => poissonKernel E₀ γ E * f E) = fun E => (1 / Real.pi) * (K E * f E) := by
    funext E; rw [hK_eq_pk, mul_assoc]
  rw [hfun]
  refine ⟨hKf_int.const_mul (1 / Real.pi), ?_, ?_⟩
  · rw [integral_const_mul, hKf_eq_pos]
  · rw [integral_const_mul, ← hY_pt E₀ γ, hrep γ E₀ hγ]
    exact mul_le_mul_of_nonneg_left hKf_le (by positivity)

end QuantumScattering


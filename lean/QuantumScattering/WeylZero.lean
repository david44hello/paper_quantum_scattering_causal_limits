-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.WeylLimitCircle

/-!
# Theorem 3.1(4) when the Weyl limit vanishes

When ρ tends to zero, the baseline rate `O(r^(s/2-1))` makes the Riccati terms
containing ρ of order `O(r^(s-3))`. The derivative of `Q * Em` cancels the free
forcing up to the same order. Bounding `ρ - Q * Em` then gives the accelerated
rate directly for the modulus.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Asymptotics Filter Set

namespace QuantumScattering

/-- Compare with a power on `[ε,r]`, then let ε decrease to zero. This works even
when the derivative bound is singular at zero. -/
private lemma isBigO_rpow_of_deriv_nhdsGT_zero {f f' : ℝ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[>] 0, HasDerivAt f (f' t) t)
    (hb : f' =O[𝓝[>] 0] fun t => t ^ (p - 1)) :
    f =O[𝓝[>] 0] fun t => t ^ p := by
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp hb
  obtain ⟨b, hb₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hd.and hbound)
  refine IsBigO.of_bound (C / p) ?_
  filter_upwards [Ioc_mem_nhdsGT hb₀] with r hr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
  have ht : Tendsto (fun ε => ‖f ε‖ + C / p * r ^ p) (𝓝[>] 0) (𝓝 (C / p * r ^ p)) := by
    simpa using hf.norm.add_const (C / p * r ^ p)
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioc_mem_nhdsGT hr.1] with ε hε
  have hI : Icc ε r ⊆ Ioc 0 b := fun t ht => ⟨hε.1.trans_le ht.1, ht.2.trans hr.2⟩
  let B : ℝ → ℝ := fun t => ‖f ε‖ + C / p * t ^ p
  have hB : ∀ t ∈ Icc ε r, HasDerivAt B (C * t ^ (p - 1)) t := by
    intro t ht
    have hpow := Real.hasDerivAt_rpow_const (p := p) (Or.inl (hI ht).1.ne')
    refine ((hpow.const_mul (C / p)).const_add ‖f ε‖).congr_deriv ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f' := f') (B := B)
    (B' := fun t => C * t ^ (p - 1))
    (fun t ht => (hsub (hI ht)).1.continuousAt.continuousWithinAt)
    (fun t ht => (hsub (hI (Ico_subset_Icc_self ht))).1.hasDerivWithinAt)
    (le_add_of_nonneg_right (mul_nonneg (div_pos hC hp).le (Real.rpow_nonneg hε.1.le _)))
    (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hε.2)
  intro t ht
  have ht₀ := hI (Ico_subset_Icc_self ht)
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg ht₀.1.le _)] using (hsub ht₀).2

/-- The two powers in the oscillatory correction and its derivative. -/
private lemma weyl_sub_powers_bound {p q : ℝ} (hpq : p ≤ q) (a b : ℂ) :
    (fun r : ℝ => a * (↑(r ^ p) : ℂ) - b * (↑(r ^ q) : ℂ)) =O[𝓝[>] 0] fun r => r ^ p := by
  have h : ∀ x : ℝ, p ≤ x →
      (fun r : ℝ => (↑(r ^ x) : ℂ)) =O[𝓝[>] 0] fun r => r ^ p := by
    intro x hx
    refine IsBigO.of_bound' ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hx
  exact ((h p le_rfl).const_mul_left a).sub ((h q hpq).const_mul_left b)

/-- The oscillating term `Q * Em` cancels the Riccati forcing at ρ = 0.
Only the derivative of Q remains in the error. -/
private lemma weyl_zero_correction {s α : ℝ} (hs : 2 < s) (hα : 0 < α) (ℓ : ℕ) (E : ℂ) :
    ∃ B R : ℝ → ℂ, (B =O[𝓝[>] 0] fun r => r ^ (s - 2)) ∧
      (R =O[𝓝[>] 0] fun r => r ^ (s - 2 - 1)) ∧
      ∀ r : ℝ, 0 < r → HasDerivAt B (riccatiRHS s α ℓ E (fun _ => 0) r + R r) r := by
  let A : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1) - s * (s - 4) / 16
  let a : ℂ := A / (4 * (α : ℂ))
  let b : ℂ := E / (4 * (α : ℂ))
  let Q : ℝ → ℂ := fun r => a * ↑(r ^ (s - 2)) - b * ↑(r ^ s)
  let Q' : ℝ → ℂ := fun r =>
    a * ↑(s - 2) * ↑(r ^ (s - 2 - 1)) - b * ↑s * ↑(r ^ (s - 1))
  let Em : ℝ → ℂ := fun r => Complex.exp (-(2 * Complex.I * (wkbPhase s α r : ℂ)))
  have hEm : ∀ F : ℝ → ℂ, (fun r => F r * Em r) =O[𝓝[>] 0] F := by
    intro F
    exact IsBigO.of_bound' <| Eventually.of_forall fun r => by
      simp [Em, Complex.norm_exp]
  refine ⟨fun r => Q r * Em r, fun r => Q' r * Em r,
    (hEm Q).trans (weyl_sub_powers_bound (p := s - 2) (q := s) (by linarith) a b),
    (hEm Q').trans (weyl_sub_powers_bound (p := s - 2 - 1) (q := s - 1)
      (by linarith) (a * ↑(s - 2)) (b * ↑s)), ?_⟩
  intro r hr
  have hQ : HasDerivAt Q (Q' r) r := by
    have h₁ := Real.hasDerivAt_rpow_const (p := s - 2) (Or.inl hr.ne')
    have h₂ := Real.hasDerivAt_rpow_const (p := s) (Or.inl hr.ne')
    refine ((h₁.ofReal_comp.const_mul a).sub (h₂.ofReal_comp.const_mul b)).congr_deriv ?_
    simp only [Q', Complex.ofReal_mul, mul_assoc]
  have hphase : HasDerivAt Em ((2 * Complex.I * (wkbLocalK s α r : ℂ)) * Em r) r := by
    have h := ((hasDerivAt_wkbPhase (α := α) hs hr).ofReal_comp.const_mul (2 * Complex.I)).neg
    simpa [Em, mul_comm] using h.cexp
  have hcoef : Q r * (2 * Complex.I * (wkbLocalK s α r : ℂ)) =
      (Complex.I / 2) * (((A / r ^ 2 : ℝ) : ℂ) - E) *
        (((Real.sqrt α)⁻¹ * r ^ (s / 2) : ℝ) : ℂ) := by
    have hpow : r ^ s = (r ^ (s / 2)) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr.le, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hsqrt : (α : ℂ) = (Real.sqrt α : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt hα.le).symm
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hk : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
    have hx : (↑(r ^ (s / 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
    dsimp only [Q, a, b, wkbLocalK]
    rw [Real.rpow_sub hr, Real.rpow_two, hpow]
    push_cast
    rw [hsqrt]
    field_simp
    ring
  refine (hQ.mul hphase).congr_deriv ?_
  rw [← mul_assoc (Q r), hcoef, add_comm]
  simp [riccatiRHS, A, Em]

/-- The remaining Riccati terms gain a factor of ρ compared to the free forcing. -/
private lemma weyl_zero_rhs_difference {s α r₁ : ℝ} (hα : 0 < α) (hr₁ : 0 < r₁)
    (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ) (hρ_le : ∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1)
    (hbase : ρ =O[𝓝[>] 0] fun r => r ^ (s / 2 - 1)) :
    (fun r => riccatiRHS s α ℓ E ρ r - riccatiRHS s α ℓ E (fun _ => 0) r)
      =O[𝓝[>] 0] fun r => r ^ (s - 2 - 1) := by
  have hfree : riccatiRHS s α ℓ E (fun _ => 0) =O[𝓝[>] 0] fun r => r ^ (s / 2 - 2) := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ r ∈ Ioc 0 r₁,
        ‖riccatiRHS s α ℓ E (fun _ => 0) r‖ ≤ C * r ^ (s / 2 - 2) :=
      ⟨_, (norm_riccatiRHS_le (s := s) hα hr₁ ℓ E (fun _ => 0) (by simp)).2⟩
    refine IsBigO.of_bound C ?_
    filter_upwards [Ioc_mem_nhdsGT hr₁] with r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    exact hC r hr
  refine IsBigO.trans (IsBigO.of_bound 3 ?_) ((hfree.mul hbase).congr' .rfl ?_)
  · filter_upwards [Ioc_mem_nhdsGT hr₁] with r hr
    have h : ∀ z u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
        ‖z * (u + 2 * ρ r + ρ r ^ 2 * v) - z * u‖ ≤ 3 * ‖z * u * ρ r‖ := by
      intro z u v hu hv
      rw [← mul_sub, add_assoc, add_sub_cancel_left, norm_mul, norm_mul, norm_mul,
        hu, mul_one, mul_left_comm (3 : ℝ)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, Complex.norm_ofNat, norm_mul, norm_pow, hv, mul_one]
      nlinarith [norm_nonneg (ρ r), hρ_le r hr]
    simp only [riccatiRHS, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
    exact h _ _ _ (by simp [Complex.norm_exp]) (by simp [Complex.norm_exp])
  · filter_upwards [Ioc_mem_nhdsGT hr₁] with r hr
    rw [← Real.rpow_add hr.1, show s / 2 - 2 + (s / 2 - 1) = s - 2 - 1 by ring]

/-- Theorem 3.1(4), zero Weyl limit. For every complex energy and every `s > 2`
the modulus itself has the accelerated rate `O(r^(s-2))`. -/
theorem weyl_limit_circle_modulus_rate_of_tendsto_zero
    {s α r₁ : ℝ} (hs : 2 < s) (hα : 0 < α) (hr₁ : 0 < r₁)
    (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ)
    (hρ_le : ∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1)
    (hρ_ode : ∀ r ∈ Ioc 0 r₁, HasDerivAt ρ (riccatiRHS s α ℓ E ρ r) r)
    (hρ_zero : Tendsto ρ (𝓝[>] 0) (𝓝 0)) :
    (fun r => ‖ρ r‖) =O[𝓝[>] 0] fun r => r ^ (s - 2) := by
  have hbase : ρ =O[𝓝[>] 0] fun r => r ^ (s / 2 - 1) := by
    obtain ⟨L, hL, _, _, C, _, hbound⟩ :=
      weyl_limit_circle_convergence hs hα hr₁ ℓ E ρ hρ_le hρ_ode
    have hL₀ : L = 0 := tendsto_nhds_unique hL hρ_zero
    refine IsBigO.of_bound C ?_
    filter_upwards [Ioc_mem_nhdsGT hr₁] with r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    simpa only [hL₀, sub_zero] using hbound r hr
  obtain ⟨B, R, hB, hR, hdB⟩ := weyl_zero_correction hs hα ℓ E
  have hdiff := weyl_zero_rhs_difference hα hr₁ ℓ E ρ hρ_le hbase
  apply IsBigO.norm_left
  refine hB.sub_iff_left.mp ?_
  refine isBigO_rpow_of_deriv_nhdsGT_zero (sub_pos.mpr hs) ?_ ?_ (hdiff.sub hR)
  · have hpow : Tendsto (fun r : ℝ => r ^ (s - 2)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (sub_pos.mpr hs)
    simpa only [sub_zero] using hρ_zero.sub (hB.trans_tendsto hpow)
  · filter_upwards [Ioc_mem_nhdsGT hr₁] with r hr
    exact ((hρ_ode r hr).sub (hdB r hr.1)).congr_deriv (by ring)

/-- For `s > 6` a zero Weyl limit also makes the modulus negligible on the
`r^(s/2+1)` scale of the imaginary-energy drift. -/
theorem weyl_limit_circle_modulus_div_rpow_of_tendsto_zero
    {s α r₁ : ℝ} (hs : 6 < s) (hα : 0 < α) (hr₁ : 0 < r₁)
    (ℓ : ℕ) (E : ℂ) (ρ : ℝ → ℂ)
    (hρ_le : ∀ r ∈ Ioc 0 r₁, ‖ρ r‖ ≤ 1)
    (hρ_ode : ∀ r ∈ Ioc 0 r₁, HasDerivAt ρ (riccatiRHS s α ℓ E ρ r) r)
    (hρ_zero : Tendsto ρ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => ‖ρ r‖ / r ^ (s / 2 + 1)) (𝓝[>] 0) (𝓝 0) := by
  have hrate := weyl_limit_circle_modulus_rate_of_tendsto_zero
    (by linarith : 2 < s) hα hr₁ ℓ E ρ hρ_le hρ_ode hρ_zero
  have hdiv := hrate.mul (isBigO_refl (fun r : ℝ => (r ^ (s / 2 + 1))⁻¹) _)
  simp only [← div_eq_mul_inv] at hdiv
  refine hdiv.trans_tendsto ?_
  have ht : Tendsto (fun r : ℝ => r ^ (s - 2 - (s / 2 + 1))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by linarith)
  refine ht.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hr₁] with r hr
  exact Real.rpow_sub hr.1 _ _

end QuantumScattering

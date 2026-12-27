-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.PowerLawCaratheodory

/-!
# Theorem 3.1(2) — Scalar radial matching at positive energy

The outgoing wave has boundary data `(u,v)` and the incoming wave has data
`(conj u, conj v)`. We add the outgoing wave with coefficient `S`, so the
Dirichlet coefficient is `SHA = -conj u / u`. The interior normal derivative
is the negative of the scaled exterior derivative.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace QuantumScattering

-- The two minus signs from the Dirichlet phase and conjugation of 2ic cancel.
private theorem powerMatching_phase_mul {u D e : ℂ} (hu : u ≠ 0) (he : 1 - conj e ≠ 0)
    {c : ℝ} (hdiff : (1 - e) * D = 2 * Complex.I * (c : ℂ)) :
    (-conj u / u) * ((1 - e) / (1 - conj e)) * (u * D) = conj (u * D) := by
  have hconj : (1 - conj e) * conj D = -(2 * Complex.I * (c : ℂ)) := by
    simpa [map_ofNat] using congrArg (starRingEnd ℂ) hdiff
  apply mul_right_cancel₀ he
  calc
    _ = -conj u * ((1 - e) * D) := by field_simp
    _ = conj (u * D) * (1 - conj e) := by
      rw [hdiff, map_mul, mul_assoc (conj u), mul_comm (conj D), hconj]
      ring

-- A linear equation in the outgoing amplitude. Its coefficient is nonzero
-- even for a Dirichlet interior or a vanishing exterior reflection.
private theorem powerMatching_solve {U phase e z X : ℂ} (hU : U ≠ 0)
    (hphase : phase * U = conj U) (hden : 1 - z * e ≠ 0) :
    z * (-(conj U + X * (e * U))) = -(conj (e * U) + X * U) ↔
      X = fabryPerotS phase z e := by
  have hdiff : z * (-(conj U + X * (e * U))) - (-(conj (e * U) + X * U)) =
      (X * (1 - z * e) - phase * (z - conj e)) * U := by
    rw [map_mul, ← hphase]
    ring
  rw [← sub_eq_zero, hdiff, mul_eq_zero_iff_right hU, sub_eq_zero,
    fabryPerotS, ← mul_div_assoc, eq_div_iff hden]

/-- Theorem 3.1(2) from the radial Cayley boundary equation. The proof uses
the positive imaginary part of the logarithmic derivative at the given radius.
It applies to every contractive interior reflection, including `η = 1`. -/
theorem powerLaw_matching (s : ℝ) {c R : ℝ} (hc : 0 < c) (_hR : 0 < R)
    (u v η : ℂ) (hu : u ≠ 0) (hL : 0 < ((R : ℂ) * v / u).im) (hη : ‖η‖ ≤ 1) :
    PowerMatching s c R u v η := by
  unfold PowerMatching
  intro L e SHA phase w ψ matchesAt S S_univ r T a G
  let D := L - (s / 4 : ℝ) + Complex.I * c
  let U := u * D
  obtain ⟨hD, he⟩ := powerLaw_exterior_strict_contraction L hL s hc
  have hU : U ≠ 0 := mul_ne_zero hu hD
  have h1e : 1 - e ≠ 0 := by
    simpa using (powerLaw_caratheodory_re_bound 1 e (le_of_eq norm_one) he).1
  have h1ce : 1 - conj e ≠ 0 := by
    simpa using (map_ne_zero (starRingEnd ℂ)).mpr h1e
  have hSHA : ‖SHA‖ = 1 := by
    rw [show SHA = -conj u / u from rfl, norm_div, norm_neg, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hu)]
  have hDir (X : ℂ) : w X = 0 ↔ X = SHA := by
    dsimp only [w, SHA]
    rw [eq_div_iff hu, add_eq_zero_iff_neg_eq, eq_comm]
  have hphase : ‖phase‖ = 1 := by
    dsimp only [phase]
    rw [norm_mul, hSHA, one_mul, norm_div, show 1 - conj e = conj (1 - e) by simp,
      Complex.norm_conj, div_self (norm_ne_zero_iff.mpr h1e)]
  have heD : e * D = L - (s / 4 : ℝ) - Complex.I * c := div_mul_cancel₀ _ hD
  have hphaseU : phase * U = conj U := by
    apply powerMatching_phase_mul hu h1ce (c := c)
    rw [sub_mul, one_mul, heD]
    dsimp only [D]
    ring
  -- U and e*U are the two shifted traces of the outgoing wave.
  have hLu : L * u = (R : ℂ) * v := div_mul_cancel₀ _ hu
  have hUeq : U = (R : ℂ) * v - (s / 4 : ℝ) * u + Complex.I * c * u := by
    rw [← hLu]
    dsimp only [U, D]
    ring
  have heUeq : e * U = (R : ℂ) * v - (s / 4 : ℝ) * u - Complex.I * c * u := by
    rw [← hLu, show U = u * D from rfl, mul_left_comm, heD]
    ring
  have hsolve (z : ℂ) (hz : ‖z‖ ≤ 1) (X : ℂ) :
      matchesAt z X ↔ X = fabryPerotS phase z e := by
    have hplus : ψ X + (s / 4 : ℝ) * w X + Complex.I * c * w X =
        -(conj U + X * (e * U)) := by
      rw [heUeq, hUeq]
      simp only [ψ, w, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hminus : ψ X + (s / 4 : ℝ) * w X - Complex.I * c * w X =
        -(conj (e * U) + X * U) := by
      rw [heUeq, hUeq]
      simp only [ψ, w, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    dsimp only [matchesAt]
    rw [hplus, hminus]
    exact powerMatching_solve hU hphaseU (powerLaw_caratheodory_re_bound z e hz he).1
  have hmatch : matchesAt η S := (hsolve η hη S).mpr rfl
  have hzero : S_univ = fabryPerotS phase 0 e := by simp [S_univ, univS, fabryPerotS]
  have hsolve0 (X : ℂ) : matchesAt 0 X ↔ X = S_univ := by
    rw [hzero]
    exact hsolve 0 (by simp) X
  have hmatch0 : matchesAt 0 S_univ := (hsolve0 _).mpr rfl
  have hcar := powerLaw_caratheodory_re_bound η e hη he
  refine ⟨he, h1e, h1ce, hcar.1, hSHA, hDir, hphase, hmatch,
    ⟨S, hmatch, fun X => (hsolve η hη X).mp⟩, hmatch0,
    ⟨S_univ, hmatch0, fun X => (hsolve0 X).mp⟩, hzero, ?_, ?_, ?_, ?_, ?_, ?_,
    hcar.2.2.1, hcar.2.2.2,
    powerLaw_fabry_perot_and_reverse_triangle phase η e hphase hη he⟩
  · intro h
    exact (hsolve0 S).mp (h ▸ hmatch)
  · intro h
    symm
    apply (hsolve η hη SHA).mp
    simp [matchesAt, h, (hDir SHA).mpr rfl]
  · intro h
    simp [S, S_univ, fabryPerotS, univS, phase, h]
  · simp [S, fabryPerotS, hphase]
  · simp [S_univ, univS, r, hphase]
  · dsimp only [T, r]
    nlinarith [norm_nonneg e]

end QuantumScattering

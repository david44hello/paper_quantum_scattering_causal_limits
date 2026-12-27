-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumScattering.Defs
public import QuantumScattering.PowerTheorem

/-!
# Mode symmetries of the weak interior in Theorem 3.1

A symmetry of the energy and mass operators acts on both entries of the weak
Dirichlet-to-Neumann graph when the trace intertwines the symmetry and its
adjoint. The shifted Cayley transform then commutes with the boundary action.
An orthogonal projection singles out a channel, and a unitary symmetry relates
the amplitudes of channels it exchanges.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace QuantumScattering
namespace PassiveForm

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
variable (P : PassiveForm V) (t : V →L[ℂ] Y)

/-- Transport a weak solution by `S`. Intertwining the adjoints ensures that
the boundary forcing transforms by the same `B` as the boundary value. -/
theorem reflect_commute_of_intertwining {S : V →L[ℂ] V} {B : Y →L[ℂ] Y}
    (ht : t.comp S = B.comp t) (ht' : t.comp S.adjoint = B.adjoint.comp t)
    {z : ℂ} (hK : Commute (P.K z) S) (hM : Commute P.M S)
    (s : ℝ) {c : ℝ} (hc : 0 < c) (hz : 0 < z.im) :
    Commute (P.reflect t s c z) B := by
  have hadj : S.comp t.adjoint = t.adjoint.comp B := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using
      congrArg (fun f : V →L[ℂ] Y => f.adjoint) ht'
  have hA : Commute (P.A z) S := hK.sub_left (hM.smul_left z)
  change P.reflect t s c z * B = B * P.reflect t s c z
  refine ContinuousLinearMap.ext fun y => ?_
  change P.reflect t s c z (B y) = B (P.reflect t s c z y)
  obtain ⟨φ, ψ, ⟨u, hu, hAu⟩, hi, ho⟩ := P.reflect_graph t s hc hz y
  have hg : P.Graph t z (B φ) (B ψ) := by
    refine ⟨S u, ?_, ?_⟩
    · exact (DFunLike.congr_fun ht u).trans (congrArg B hu)
    · have h : P.A z (S u) = S (P.A z u) := DFunLike.congr_fun hA.eq u
      rw [h, hAu, map_neg, ← map_add]
      exact congrArg Neg.neg (DFunLike.congr_fun hadj (φ + ψ))
  rw [ho, hi]
  simpa only [map_add, map_sub, map_smul] using P.reflect_of_graph t s hc hz hg

/-- The entire boundary reflection commutes with the angular projection. -/
theorem reflect_commute_of_reduces {e : Y} (hr : P.Reduces t e)
    (s : ℝ) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    Commute (P.reflect t s c z) (ℂ ∙ e).starProjection := by
  obtain ⟨S, hS, ht, hK, hM⟩ := hr
  refine P.reflect_commute_of_intertwining t ht ?_ (hK z hz) hM s hc hz
  rwa [hS.isSelfAdjoint.adjoint_eq, (isSelfAdjoint_starProjection _).adjoint_eq]

/-- The invariance hypothesis of `ChannelLaw` follows from form and trace symmetry. -/
theorem invariant_of_reduces {e : Y} (he : ‖e‖ = 1) (hr : P.Reduces t e)
    (s : ℝ) {c : ℝ} (hc : 0 < c) : P.Invariant t e s c := by
  intro z hz
  have hfix : (ℂ ∙ e).starProjection e = e :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self e)
  calc
    P.reflect t s c z e = P.reflect t s c z ((ℂ ∙ e).starProjection e) := by rw [hfix]
    _ = (ℂ ∙ e).starProjection (P.reflect t s c z e) :=
      DFunLike.congr_fun (P.reflect_commute_of_reduces t hr s hc hz).eq e
    _ = P.mode t e s c z • e := Submodule.starProjection_unit_singleton ℂ he _

/-- For unitary actions, trace intertwining also holds for the inverse actions. -/
theorem reflect_commute_of_unitary (S : V ≃ₗᵢ[ℂ] V) (B : Y ≃ₗᵢ[ℂ] Y)
    (ht : ∀ x, t (S x) = B (t x)) {z : ℂ}
    (hK : Commute (P.K z) (S : V →L[ℂ] V)) (hM : Commute P.M (S : V →L[ℂ] V))
    (s : ℝ) {c : ℝ} (hc : 0 < c) (hz : 0 < z.im) :
    Commute (P.reflect t s c z) (B : Y →L[ℂ] Y) := by
  refine P.reflect_commute_of_intertwining t (S := S) (B := B)
    (ContinuousLinearMap.ext ht) ?_ hK hM s hc hz
  rw [S.adjoint_eq_symm, B.adjoint_eq_symm]
  refine ContinuousLinearMap.ext fun x => ?_
  change t (S.symm x) = B.symm (t x)
  apply B.injective
  rw [← ht, S.apply_symm_apply, B.apply_symm_apply]

/-- The unitary symmetry can equivalently be checked on the sesquilinear
forms, without first computing the action of their representing operators. -/
theorem reflect_commute_of_unitary_forms (S : V ≃ₗᵢ[ℂ] V) (B : Y ≃ₗᵢ[ℂ] Y)
    (ht : ∀ x, t (S x) = B (t x)) {z : ℂ}
    (hK : ∀ x y, ⟪S x, P.K z (S y)⟫_ℂ = ⟪x, P.K z y⟫_ℂ)
    (hM : ∀ x y, ⟪S x, P.M (S y)⟫_ℂ = ⟪x, P.M y⟫_ℂ)
    (s : ℝ) {c : ℝ} (hc : 0 < c) (hz : 0 < z.im) :
    Commute (P.reflect t s c z) (B : Y →L[ℂ] Y) := by
  have comm (T : V →L[ℂ] V) (h : ∀ x y, ⟪S x, T (S y)⟫_ℂ = ⟪x, T y⟫_ℂ) :
      Commute T (S : V →L[ℂ] V) := by
    refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun v => ?_
    obtain ⟨x, rfl⟩ := S.surjective v
    exact (h x y).trans (S.inner_map_map x (T y)).symm
  exact P.reflect_commute_of_unitary t S B ht (comm _ hK) (comm _ hM) s hc hz

/-- A unitary symmetry taking one boundary vector to another preserves their
diagonal reflection amplitudes, even before restricting to invariant modes. -/
theorem mode_eq_of_unitary (S : V ≃ₗᵢ[ℂ] V) (B : Y ≃ₗᵢ[ℂ] Y)
    (ht : ∀ x, t (S x) = B (t x)) {z : ℂ}
    (hK : Commute (P.K z) (S : V →L[ℂ] V)) (hM : Commute P.M (S : V →L[ℂ] V))
    (e : Y) (s : ℝ) {c : ℝ} (hc : 0 < c) (hz : 0 < z.im) :
    P.mode t (B e) s c z = P.mode t e s c z := by
  have h : P.reflect t s c z (B e) = B (P.reflect t s c z e) :=
    DFunLike.congr_fun (P.reflect_commute_of_unitary t S B ht hK hM s hc hz).eq e
  rw [mode, mode, h, B.inner_map_map]

end PassiveForm
end QuantumScattering

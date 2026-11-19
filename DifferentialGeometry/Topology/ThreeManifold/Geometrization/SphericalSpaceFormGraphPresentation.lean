module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import DifferentialGeometry.Topology.ThreeManifold.LensSpace
public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceForm.CyclicRotationLens
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensLift
public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceFormOrientationClosure
public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceFormProjective
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscardedModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

universe u

namespace DifferentialGeometry.Geometry.SphericalCyclic

private theorem group_ext (G H : SphericalSpaceFormGroup) (h : G.group = H.group) : G = H := by
  cases G
  cases H
  cases h
  rfl

theorem exists_cyclic_lens_group_conjugacy (G : SphericalSpaceFormGroup)
    [cyclic : IsCyclic G.group] : ∃ p : ℕ, ∃ hp : NeZero p, ∃ q : ℤ,
    ∃ hpq : IsCoprime (p : ℤ) q,
    ∃ φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      conjSphericalSpaceFormGroup G φ = @lensSpaceFormGroup p hp q hpq := by
  obtain ⟨γ, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  have hgroup : G.group = Subgroup.zpowers γ.val := by
    apply le_antisymm
    · intro g hg
      have hh : (⟨g, hg⟩ : G.group) ∈ Subgroup.zpowers γ := by rw [hgen]; trivial
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hh
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩
    · exact Subgroup.zpowers_le.mpr γ.property
  have hp : NeZero (orderOf γ) := ⟨(orderOf_pos γ).ne'⟩
  have orderNonzero : NeZero (orderOf γ) := hp
  obtain ⟨u, v, φ, hc, hu, hv⟩ := exists_free_lens_rotation_all_orders G γ
  obtain ⟨q, hpq, hroots⟩ := lensPairRotation_zpowers_of_primitive_roots (orderOf γ) u v hu hv
  refine ⟨orderOf γ, hp, q, hpq, φ, ?_⟩
  apply group_ext
  change G.group.map (MulAut.conj φ) = (lensSpaceFormGroup (orderOf γ) q hpq).group
  have hc' : MulAut.conj φ γ.val = lensPairRotation u v := hc
  calc
    G.group.map (MulAut.conj φ) = (Subgroup.zpowers γ.val).map (MulAut.conj φ) :=
      congrArg (fun H => H.map (MulAut.conj φ).toMonoidHom) hgroup
    _ = Subgroup.zpowers (MulAut.conj φ γ.val) :=
      MonoidHom.map_zpowers (MulAut.conj φ).toMonoidHom γ.val
    _ = (lensSpaceFormGroup (orderOf γ) q hpq).group := by rw [hc', hroots]

end DifferentialGeometry.Geometry.SphericalCyclic

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] uliftChartedSpace isManifold_ulift

section Lens

variable (p : ℕ) [NeZero p] (q : ℤ) (hpq : IsCoprime (p : ℤ) q)
  (φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))

def conjugateLensLiftDiffeomorph :
    (lensSpaceLift.{u} p q hpq).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.ulift.{0, u}.Carrier :=
  ((uliftDiffeomorph.{0, u} (𝓡 3) (lensSpaceFormGroup p q hpq).manifold.Carrier).symm.trans
    (conjOrbitDiffeomorph (lensSpaceFormGroup p q hpq) φ)).trans
      (uliftDiffeomorph.{0, u} (𝓡 3)
        (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.Carrier)

theorem exists_rawGraphPresentation_conjSphericalSpaceForm_lensSpaceFormGroup :
    ∃ R : RawGraphPresentation
      (NoCuts.carrier
        (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.ulift.{0, u}),
      R.components.count = 2 ∧ R.pairing.count = 1 ∧ R.externalCount = 0 := by
  obtain ⟨R, he, hc, ht, hx⟩ := exists_rawGraphPresentation_of_carrierDiffeomorph
    (W' := NoCuts.carrier
      (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.ulift.{0, u})
    (lensSpaceLiftRawGraphPresentation.{u} p q hpq) (conjugateLensLiftDiffeomorph p q hpq φ)
  obtain ⟨hc₀, ht₀, he₀⟩ := lensSpaceLiftRawGraphPresentation_counts.{u} p q hpq
  exact ⟨R, hc.trans hc₀, ht.trans ht₀, he.trans he₀⟩

theorem rawGraphPresentation_of_sphericalSpaceForm_lensConjugate :
    Nonempty (RawGraphPresentation
      (NoCuts.carrier
        (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.ulift.{0, u})) := by
  obtain ⟨R, hR⟩ :=
    exists_rawGraphPresentation_conjSphericalSpaceForm_lensSpaceFormGroup.{u} p q hpq φ
  exact ⟨R⟩

end Lens

theorem exists_rawGraphPresentation_of_sphericalSpaceForm_cyclic (G : SphericalSpaceFormGroup)
    [cyclic : IsCyclic G.group] :
    ∃ R : RawGraphPresentation (NoCuts.carrier G.manifold.ulift.{0, u}),
      R.components.count = 2 ∧ R.pairing.count = 1 ∧ R.externalCount = 0 := by
  obtain ⟨p, hp, q, hpq, φ, hc⟩ :=
    DifferentialGeometry.Geometry.SphericalCyclic.exists_cyclic_lens_group_conjugacy G
  have lensOrderNonzero : NeZero p := hp
  let d : G.manifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (lensSpaceFormGroup p q hpq).manifold.Carrier := by
    rw [← hc]
    exact conjOrbitDiffeomorph G φ
  let e : G.manifold.ulift.{0, u}.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (lensSpaceLift.{u} p q hpq).Carrier :=
    ((uliftDiffeomorph.{0, u} (𝓡 3) G.manifold.Carrier).symm.trans d).trans
      (uliftDiffeomorph.{0, u} (𝓡 3) (lensSpaceFormGroup p q hpq).manifold.Carrier)
  exact exists_rawGraphPresentation_of_lensSpaceLift_diffeomorph p q hpq e

theorem rawGraphPresentation_of_sphericalSpaceForm_cyclic (G : SphericalSpaceFormGroup)
    [cyclic : IsCyclic G.group] :
    Nonempty (RawGraphPresentation (NoCuts.carrier G.manifold.ulift.{0, u})) := by
  obtain ⟨R, hR⟩ := exists_rawGraphPresentation_of_sphericalSpaceForm_cyclic.{u} G
  exact ⟨R⟩

private theorem rawRecognition_toCircle_two_one : (ZMod.toCircle (1 : ZMod 2) : ℂ) = -1 := by
  have h := ZMod.toCircle_natCast (N := 2) 1
  norm_num at h
  calc
    _ = Complex.exp (2 * Real.pi * Complex.I / 2) := h
    _ = Complex.exp (Real.pi * Complex.I) := by congr 1; ring
    _ = -1 := Complex.exp_pi_mul_I
private theorem rawRecognition_lensPairRotation_neg (u : Circle) (hu : (u : ℂ) = -1) :
    lensPairRotation u u = LinearIsometryEquiv.neg ℝ := by
  ext1 x
  apply lensCoordinates.injective
  rw [lensCoordinates_lensPairRotation]
  simp only [hu, neg_one_mul, LinearIsometryEquiv.coe_neg, map_neg]
  rw [WithLp.ext_iff]
  exact Prod.ext rfl rfl

private theorem rawRecognition_lensAction_two_one :
    lensSpaceFormAction 2 1 (Multiplicative.ofAdd (1 : ZMod 2)) =
      LinearIsometryEquiv.neg ℝ := by
  rw [lensSpaceFormAction_apply, Int.cast_one, one_mul, toAdd_ofAdd]
  exact rawRecognition_lensPairRotation_neg _ rawRecognition_toCircle_two_one

open DifferentialGeometry.Topology (antipodalIsometry)

theorem lensSpaceFormGroup_two_one_eq_antipodal (hpq : IsCoprime (2 : ℤ) 1) :
    lensSpaceFormGroup 2 1 hpq = SphericalSpaceFormGroup.antipodal := by
  have h : (lensSpaceFormGroup 2 1 hpq).group =
      SphericalSpaceFormGroup.antipodal.group := by
    ext g
    change (∃ k, lensSpaceFormAction 2 1 k = g) ↔ g = 1 ∨ g = antipodalIsometry
    constructor
    · rintro ⟨k, rfl⟩
      have hk : Multiplicative.toAdd k = 0 ∨ Multiplicative.toAdd k = 1 := by
        generalize Multiplicative.toAdd k = a
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hk with hk | hk
      · left
        have hzero : k = 1 := Multiplicative.toAdd.injective hk
        rw [hzero, map_one]
      · right
        have hone : k = Multiplicative.ofAdd (1 : ZMod 2) :=
          Multiplicative.toAdd.injective hk
        rw [hone, rawRecognition_lensAction_two_one]
        rfl
    · rintro (rfl | rfl)
      · exact ⟨1, map_one _⟩
      · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), rawRecognition_lensAction_two_one⟩
  generalize lensSpaceFormGroup 2 1 hpq = G at h
  generalize SphericalSpaceFormGroup.antipodal = H at h
  cases G
  cases H
  cases h
  rfl

theorem nonempty_rawGraphPresentation_antipodal :
    Nonempty (RawGraphPresentation
      (NoCuts.carrier SphericalSpaceFormGroup.antipodal.manifold)) := by
  have h := lensSpaceFormGroup_two_one_eq_antipodal isCoprime_one_right
  exact h ▸ (⟨lensSpaceRawGraphPresentation 2 1 isCoprime_one_right⟩ :
    Nonempty (RawGraphPresentation
      (NoCuts.carrier (lensSpaceFormGroup 2 1 isCoprime_one_right).manifold)))

theorem nonempty_rawGraphPresentation_projectiveThreeSpaceLift :
    Nonempty (RawGraphPresentation (NoCuts.carrier projectiveThreeSpaceLift.{u})) := by
  obtain ⟨R⟩ := nonempty_rawGraphPresentation_antipodal
  exact nonempty_rawGraphPresentation_transport_universe
    (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
      SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold)
    (ClosedOrientedManifold.uliftDiffeomorph_preservesOrientation.{0, u}
      SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold)
    ⟨R⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

module

public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormGroup
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardSphericalSpaceFormReduction
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section

open Manifold Metric Module
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology

universe u

abbrev ThreeManifold.SphericalSpaceFormOrientationClosure.E4 := EuclideanSpace ℝ (Fin 4)
abbrev ThreeManifold.SphericalSpaceFormOrientationClosure.S3 := Metric.sphere (0 : SphericalSpaceFormOrientationClosure.E4) 1

noncomputable def conjSphericalSpaceFormGroupSubgroup (G : SphericalSpaceFormGroup)
    (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) : Subgroup (ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) :=
  G.group.map (MulAut.conj φ)

theorem sphereDiffeo_conj_apply_iff (φ γ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) (x : ThreeManifold.SphericalSpaceFormOrientationClosure.S3) :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) (MulAut.conj φ γ) x = x ↔
      DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ.symm x) =
        DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ.symm x := by
  constructor
  · intro h
    have hE : ((MulAut.conj φ γ) (x : ThreeManifold.SphericalSpaceFormOrientationClosure.E4)) = (x : ThreeManifold.SphericalSpaceFormOrientationClosure.E4) := by
      simpa only [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe] using congrArg Subtype.val h
    rw [MulAut.conj_apply] at hE
    apply Subtype.ext
    have := congrArg (fun z => φ.symm z) hE
    simpa using this
  · intro h
    have hE : γ (φ.symm (x : ThreeManifold.SphericalSpaceFormOrientationClosure.E4)) = φ.symm (x : ThreeManifold.SphericalSpaceFormOrientationClosure.E4) := by
      simpa only [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe] using congrArg Subtype.val h
    apply Subtype.ext
    rw [MulAut.conj_apply]
    have := congrArg (fun z => φ z) hE
    simpa using this

theorem sphereDiffeo_conj_apply (φ γ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) (x : ThreeManifold.SphericalSpaceFormOrientationClosure.S3) :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) (MulAut.conj φ γ) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ x) =
      DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ x) := by
  apply Subtype.ext
  simp only [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe, MulAut.conj_apply]
  rw [show (φ * γ * φ⁻¹) (φ x) = φ (γ (φ⁻¹ (φ x))) by simp]
  simp

theorem sphereDiffeo_apply_symm (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) (x : ThreeManifold.SphericalSpaceFormOrientationClosure.S3) :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ.symm x) = x := by
  apply Subtype.ext
  simp only [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
  exact LinearIsometryEquiv.apply_symm_apply φ (x : ThreeManifold.SphericalSpaceFormOrientationClosure.E4)

theorem sphereDiffeo_symm_apply (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) (x : ThreeManifold.SphericalSpaceFormOrientationClosure.S3) :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ.symm (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ x) = x := by
  apply Subtype.ext
  simp only [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
  exact LinearIsometryEquiv.symm_apply_apply φ (x : ThreeManifold.SphericalSpaceFormOrientationClosure.E4)

theorem conjSphericalSpaceFormGroupSubgroup_positive (G : SphericalSpaceFormGroup)
    (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) (γ : ↥(conjSphericalSpaceFormGroupSubgroup G φ)) :
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val).preservesOrientation
      (sphereOrientation 3 (by decide)) (sphereOrientation 3 (by decide)) := by
  obtain ⟨γ₀, hγ₀G, hγ₀⟩ := Subgroup.mem_map.mp γ.2
  rw [show γ.val = (MulAut.conj φ) γ₀ from hγ₀.symm]
  by_cases h1 : (⟨γ₀, hγ₀G⟩ : G.group) = 1
  · have hγ₀1 : γ₀ = 1 := congrArg Subtype.val h1
    rw [hγ₀1, map_one]
    refine DifferentialGeometry.Topology.Manifold.sphereDiffeo_preservesOrientation_of_det_eq_one _ ?_
    change LinearMap.det (1 : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 →ₗ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) = 1
    exact LinearMap.det_id
  · refine Geometry.sphereDiffeo_preservesOrientation_of_fixed_point_free _ (fun x hx => h1 ?_)
    exact G.free ⟨γ₀, hγ₀G⟩ _ ((sphereDiffeo_conj_apply_iff φ γ₀ x).mp hx)

theorem conjSphericalSpaceFormGroupSubgroup_free (G : SphericalSpaceFormGroup)
    (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) (γ : ↥(conjSphericalSpaceFormGroupSubgroup G φ)) (x : ThreeManifold.SphericalSpaceFormOrientationClosure.S3)
    (hx : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val x = x) : γ = 1 := by
  obtain ⟨γ₀, hγ₀G, hγ₀⟩ := Subgroup.mem_map.mp γ.2
  have hsub : (MulAut.conj φ) γ₀ = γ.val := hγ₀
  have hx' : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) (MulAut.conj φ γ₀) x = x := by
    rw [hsub]; exact hx
  have h3 : (⟨γ₀, hγ₀G⟩ : G.group) = 1 :=
    G.free ⟨γ₀, hγ₀G⟩ _ ((sphereDiffeo_conj_apply_iff φ γ₀ x).mp hx')
  have hγ₀1 : γ₀ = 1 := by
    have := congrArg (fun y : ↥G.group => (y : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4)) h3
    simpa using this
  refine Subtype.ext ?_
  rw [← hsub, hγ₀1, map_one]
  rfl

noncomputable def conjSphericalSpaceFormGroup (G : SphericalSpaceFormGroup)
    (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) : SphericalSpaceFormGroup where
  group := conjSphericalSpaceFormGroupSubgroup G φ
  finite := Finite.of_surjective (fun γ : G.group =>
    (⟨(MulAut.conj φ) γ.val, ⟨γ.val, γ.2, rfl⟩⟩ :
      ↥(conjSphericalSpaceFormGroupSubgroup G φ)))
    (fun η => by
      obtain ⟨γ₀, hγ₀G, hγ₀⟩ := Subgroup.mem_map.mp η.2
      exact ⟨⟨γ₀, hγ₀G⟩, Subtype.ext hγ₀⟩)
  positive := conjSphericalSpaceFormGroupSubgroup_positive G φ
  free := conjSphericalSpaceFormGroupSubgroup_free G φ

theorem orbitSetoid_iff_projection_eq (G : SphericalSpaceFormGroup) (a b : ThreeManifold.SphericalSpaceFormOrientationClosure.S3) :
    G.orbitSetoid a b ↔ G.projection a = G.projection b := by
  change G.orbitSetoid a b ↔
    Quotient.mk G.orbitSetoid a = Quotient.mk G.orbitSetoid b
  exact Quotient.eq.symm

theorem conjOrbit_projection_eq_iff (G : SphericalSpaceFormGroup) (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4)
    (a b : ThreeManifold.SphericalSpaceFormOrientationClosure.S3) :
    G.projection a = G.projection b ↔
      (conjSphericalSpaceFormGroup G φ).projection (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ a) =
        (conjSphericalSpaceFormGroup G φ).projection (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ b) := by
  rw [SphericalSpaceFormGroup.projection_eq_iff, SphericalSpaceFormGroup.projection_eq_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨⟨(MulAut.conj φ) γ.val, ⟨γ.val, γ.2, rfl⟩⟩, ?_⟩
    change DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) (MulAut.conj φ γ.val)
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ a) = DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ b
    rw [sphereDiffeo_conj_apply, hγ]
  · rintro ⟨η, hη⟩
    obtain ⟨γ₀, hγ₀G, hγ₀⟩ := Subgroup.mem_map.mp η.2
    have hη' : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) (MulAut.conj φ γ₀)
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ a) = DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ b := by
      rw [show (MulAut.conj φ) γ₀ = η.val from hγ₀]
      exact hη
    rw [sphereDiffeo_conj_apply] at hη'
    exact ⟨⟨γ₀, hγ₀G⟩, (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ).injective hη'⟩

theorem conjOrbitSetoid_iff (G : SphericalSpaceFormGroup) (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) (a b : ThreeManifold.SphericalSpaceFormOrientationClosure.S3) :
    G.orbitSetoid a b ↔ (conjSphericalSpaceFormGroup G φ).orbitSetoid
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ a) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ b) :=
  (orbitSetoid_iff_projection_eq G a b).trans
    ((conjOrbit_projection_eq_iff G φ a b).trans
      (orbitSetoid_iff_projection_eq (conjSphericalSpaceFormGroup G φ) _ _).symm)

noncomputable def conjOrbitEquiv (G : SphericalSpaceFormGroup) (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) :
    G.Orbit ≃ (conjSphericalSpaceFormGroup G φ).Orbit :=
  Quotient.congr (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ).toEquiv (conjOrbitSetoid_iff G φ)

theorem conjOrbitEquiv_projection (G : SphericalSpaceFormGroup) (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4)
    (x : ThreeManifold.SphericalSpaceFormOrientationClosure.S3) :
    conjOrbitEquiv G φ (G.projection x) =
      (conjSphericalSpaceFormGroup G φ).projection (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ x) := by
  change Quotient.congr (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ).toEquiv (conjOrbitSetoid_iff G φ)
    (Quotient.mk G.orbitSetoid x) =
    Quotient.mk (conjSphericalSpaceFormGroup G φ).orbitSetoid
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ x)
  exact Quotient.congr_mk _ _ x

theorem conjOrbitEquiv_symm_projection (G : SphericalSpaceFormGroup) (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4)
    (y : ThreeManifold.SphericalSpaceFormOrientationClosure.S3) :
    (conjOrbitEquiv G φ).symm ((conjSphericalSpaceFormGroup G φ).projection y) =
      G.projection (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ.symm y) := by
  have h := conjOrbitEquiv_projection G φ (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ.symm y)
  rw [sphereDiffeo_apply_symm] at h
  rw [← h, Equiv.symm_apply_apply]

theorem conjOrbitEquiv_contMDiff (G : SphericalSpaceFormGroup) (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (conjOrbitEquiv G φ) := by
  refine IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
    G.projection_isLocalDiffeomorph G.projection_surjective ?_
  rw [show ⇑(conjOrbitEquiv G φ) ∘ G.projection =
      (conjSphericalSpaceFormGroup G φ).projection ∘
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ) from
    funext (fun x => conjOrbitEquiv_projection G φ x)]
  exact ((conjSphericalSpaceFormGroup G φ).projection_isLocalDiffeomorph.contMDiff).comp
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ).contMDiff

theorem conjOrbitEquiv_symm_contMDiff (G : SphericalSpaceFormGroup) (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (conjOrbitEquiv G φ).symm := by
  refine IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
    (conjSphericalSpaceFormGroup G φ).projection_isLocalDiffeomorph
    (conjSphericalSpaceFormGroup G φ).projection_surjective ?_
  rw [show ⇑(conjOrbitEquiv G φ).symm ∘ (conjSphericalSpaceFormGroup G φ).projection =
      G.projection ∘ (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ.symm) from
    funext (fun y => conjOrbitEquiv_symm_projection G φ y)]
  exact (G.projection_isLocalDiffeomorph.contMDiff).comp
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ.symm).contMDiff

noncomputable def conjOrbitDiffeomorph (G : SphericalSpaceFormGroup) (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) :
    Diffeomorph (𝓡 3) (𝓡 3) G.Orbit (conjSphericalSpaceFormGroup G φ).Orbit ∞ where
  toEquiv := conjOrbitEquiv G φ
  contMDiff_toFun := conjOrbitEquiv_contMDiff G φ
  contMDiff_invFun := conjOrbitEquiv_symm_contMDiff G φ

theorem sphereDiffeo_eq_sphereLinearIsometryDiffeomorph (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4) :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ = sphereLinearIsometryDiffeomorph φ := by
  apply Diffeomorph.ext
  intro x
  apply Subtype.ext
  rfl

theorem conjOrbitDiffeomorph_preservesOrientation_opposite
    (G : SphericalSpaceFormGroup) (φ : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 ≃ₗᵢ[ℝ] ThreeManifold.SphericalSpaceFormOrientationClosure.E4)
    (hφ : (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ).preservesOrientation
      (sphereOrientation 3 (by decide)) (sphereOrientation 3 (by decide)).opposite) :
    (conjOrbitDiffeomorph G φ).preservesOrientation
      G.manifold.orientation.opposite
      (conjSphericalSpaceFormGroup G φ).manifold.orientation := by
  let oM : ManifoldOrientation (𝓡 3) G.Orbit 3 := G.manifold.orientation
  let oN : ManifoldOrientation (𝓡 3) (conjSphericalSpaceFormGroup G φ).Orbit 3 :=
    (conjSphericalSpaceFormGroup G φ).manifold.orientation
  change (conjOrbitDiffeomorph G φ).preservesOrientation oM.opposite oN
  exact DifferentialGeometry.Geometry.quotientDiffeomorph_preservesOrientation_opposite
    (n := 3) G.projection_isLocalDiffeomorph
    (conjSphericalSpaceFormGroup G φ).projection_isLocalDiffeomorph
    G.projection_surjective φ (sphereOrientation 3 (by decide)) hφ
    G.manifold.orientation (conjSphericalSpaceFormGroup G φ).manifold.orientation
    G.projection_positive (conjSphericalSpaceFormGroup G φ).projection_positive
    (conjOrbitDiffeomorph G φ) (fun x => conjOrbitEquiv_projection G φ x)

theorem sphericalSpaceFormOrientationClosure_holds : sphericalSpaceFormOrientationClosure := by
  intro G
  let v : ThreeManifold.SphericalSpaceFormOrientationClosure.E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 0
  have hv : v ≠ 0 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ne_zero 0
  have hφ : (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) ((ℝ ∙ v)ᗮ.reflection)).preservesOrientation
      (sphereOrientation 3 (by decide)) (sphereOrientation 3 (by decide)).opposite := by
    rw [sphereDiffeo_eq_sphereLinearIsometryDiffeomorph]
    exact sphereReflectionDiffeomorph_preservesOrientation_opposite v hv
  exact ⟨conjSphericalSpaceFormGroup G ((ℝ ∙ v)ᗮ.reflection),
    ⟨conjOrbitDiffeomorph G ((ℝ ∙ v)ᗮ.reflection),
      conjOrbitDiffeomorph_preservesOrientation_opposite G ((ℝ ∙ v)ᗮ.reflection) hφ⟩⟩

theorem factorOrientationClosure_holds : factorOrientationClosure.{u} :=
  factorOrientationClosure_of_sphericalSpaceFormOrientationClosure
    sphericalSpaceFormOrientationClosure_holds

theorem poincareStandardOrientationRefinement_holds : poincareStandardOrientationRefinement.{u} :=
  poincareStandardOrientationRefinement_of_factorOrientationClosure factorOrientationClosure_holds

theorem poincareStandardSumClosed_holds : poincareStandardSumClosed.{u} :=
  poincareStandardSumClosed_of_factorOrientationClosure factorOrientationClosure_holds

end DifferentialGeometry.Topology

section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

theorem SphericalSpaceFormGroup.exists_orientedDiffeomorph_opposite
    (G : SphericalSpaceFormGroup) :
    ∃ G' : SphericalSpaceFormGroup,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        G.manifold.opposite.toClosedOrientedManifold G'.manifold.toClosedOrientedManifold) :=
  sphericalSpaceFormOrientationClosure_holds G

theorem isStandardFactor_opposite (X : ConnectedClosedOrientedManifold.{u} 3)
    (hX : isStandardFactor X) : isStandardFactor X.opposite :=
  factorOrientationClosure_holds X hX

end DifferentialGeometry.Topology

end

end

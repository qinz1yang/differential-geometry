module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open Metric
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.RoundSphereQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [NeZero n]

end DifferentialGeometry.Geometry.RoundSphereQuotient

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

private theorem sphereDiffeo_one_apply (q : Sphere 3) :
    sphereDiffeo (n := 3)
      (1 : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) q = q := by
  apply Subtype.ext
  rw [sphereDiffeo_coe]
  simp

noncomputable def trivialRoundSphereQuotientSphereThree :
    RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3 where
  Q := Sphere 3
  Γ := PUnit
  ρ := 1
  action_free := fun γ _ _ => Subsingleton.elim γ 1
  proj := id
  proj_smooth := contMDiff_id
  proj_smul := fun γ q => by
    have hγ : γ = 1 := Subsingleton.elim γ 1
    subst hγ
    simp only [map_one, id_eq]
    rw [sphereDiffeo_one_apply]
  proj_eq_imp := fun q₁ q₂ h => by
    subst h
    exact ⟨1, by simp only [map_one]; exact sphereDiffeo_one_apply q₁⟩
  sectionAt := fun x => LocalSmoothSection.ofLocal (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
    (Q := Sphere 3) (proj := id) Function.surjective_id
    (Diffeomorph.refl (𝓡 3) (Sphere 3) ∞).isLocalDiffeomorph x

noncomputable def sphericalSpaceFormQuotientModelSphereThree :
    SphericalSpaceFormQuotientModel Manifold.ThreeSpaceModel (Sphere 3) where
  quotient := trivialRoundSphereQuotientSphereThree
  equiv := Diffeomorph.refl (𝓡 3) (Sphere 3) ∞

instance instSubsingletonSphericalSpaceFormQuotientModelSphereThreeDeckGroup :
    Subsingleton sphericalSpaceFormQuotientModelSphereThree.quotient.Γ :=
  inferInstanceAs (Subsingleton PUnit)

theorem exists_subsingleton_deckGroup_sphericalSpaceFormQuotientModel_sphereThree :
    ∃ P : SphericalSpaceFormQuotientModel Manifold.ThreeSpaceModel (Sphere 3), Subsingleton P.quotient.Γ :=
  ⟨sphericalSpaceFormQuotientModelSphereThree,
    instSubsingletonSphericalSpaceFormQuotientModelSphereThreeDeckGroup⟩

theorem nonempty_diffeomorph_sphereThree_sphereThree :
    Nonempty (Diffeomorph (𝓡 3) Manifold.ThreeSpaceModel (Sphere 3) (Sphere 3) ∞) :=
  DifferentialGeometry.Geometry.exists_diffeomorph_sphereThree_of_sphericalSpaceFormQuotientModel
    sphericalSpaceFormQuotientModelSphereThree

end DifferentialGeometry.Geometry.Neck

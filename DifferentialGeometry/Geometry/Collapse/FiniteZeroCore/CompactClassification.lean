module

public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def IsCompactNonnegativeType (P : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  (∃ Γ : SphericalSpaceFormGroup, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      P.toClosedOrientedManifold Γ.manifold.toClosedOrientedManifold)) ∨
    Nonempty (P.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) ∨
    Nonempty (P.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier) ∨
    ((∃ G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier, G.model = .euclidean) ∧
      ∃ p : E3 → P.Carrier, IsCoveringMap p ∧ Function.Surjective p ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p)

theorem isCompactNonnegativeType_of_spherical (P : ConnectedClosedOrientedManifold.{u} 3)
    (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hG : G.model = .spherical) :
    IsCompactNonnegativeType P := by
  have hA : DifferentialGeometry.Geometry.HasThurstonAtlas G.metric .spherical := hG ▸ G.atlas
  exact Or.inl
    (exists_orientedDiffeomorph_sphericalSpaceForm_of_constantPositiveSectionalCurvature P G.metric
      (DifferentialGeometry.Geometry.constantPositiveSectionalCurvatureMetric_of_hasThurstonAtlas_spherical hA))

theorem isCompactNonnegativeType_of_sphericalProduct (P : ConnectedClosedOrientedManifold.{u} 3)
    (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hG : G.model = .sphericalProduct) :
    IsCompactNonnegativeType P := by
  obtain ⟨Γ, ⟨pr⟩, hcls⟩ :=
    DifferentialGeometry.Geometry.SphericalProduct.exists_classified_presentation_of_universalCover
      DifferentialGeometry.Geometry.SphericalProduct.sphericalProductUniversalCover P G hG
  rcases hcls with ⟨A, c, hA, hc, rfl⟩ | ⟨c₁, c₂, hne, rfl⟩
  · exact Or.inr (Or.inl
      (DifferentialGeometry.Geometry.SphericalProduct.cyclicCylinderQuotientIsSphereTwoTimesCircle P.Carrier A c hA
        hc pr))
  · exact Or.inr (Or.inr (Or.inl
      (DifferentialGeometry.Geometry.SphericalProduct.dihedralCylinderQuotientIsProjectiveSum P.Carrier c₁ c₂ hne
        pr)))

theorem isCompactNonnegativeType_of_euclidean (P : ConnectedClosedOrientedManifold.{u} 3)
    (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hG : G.model = .euclidean) :
    IsCompactNonnegativeType P :=
  Or.inr (Or.inr (Or.inr ⟨⟨G, hG⟩, DifferentialGeometry.Topology.ThreeManifold.exists_isCoveringMap_of_euclidean P G hG⟩))

end DifferentialGeometry.Geometry.Collapse

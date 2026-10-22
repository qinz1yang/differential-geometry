import DifferentialGeometry.Geometry.Thurston.NonnegativeClassificationUnconditional
import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
import DifferentialGeometry.Geometry.Thurston.SphericalProductCyclicQuotient
import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
import DifferentialGeometry.Geometry.Thurston.SphericalStructureStandard
import DifferentialGeometry.Geometry.Thurston.FlatPrime
import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectional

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

theorem isCompactNonnegativeType_of_sectional_nonneg (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) P.Carrier) (hsec : Riemannian.SectionalBoundedBelow g 0) :
    IsCompactNonnegativeType P := by
  exact (DifferentialGeometry.Geometry.exists_geometricStructure_of_boundaryless_unconditional g hsec).elim
    (fun G hG => hG.elim
      (isCompactNonnegativeType_of_spherical P G)
      (fun hG => hG.elim
        (isCompactNonnegativeType_of_sphericalProduct P G)
        (isCompactNonnegativeType_of_euclidean P G)))

private instance finrankThreeNeZero : NeZero (Module.finrank ℝ E3) := ⟨by simp⟩

theorem isCompactNonnegativeType_of_finite_metric (P : ConnectedClosedOrientedManifold.{u} 3)
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) n E3 (TangentSpace (𝓡 3) : P.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace (𝓡 3) x), 0 ≤ g.sectionalCurvature x v w) :
    IsCompactNonnegativeType P := by
  obtain ⟨h, hh⟩ :=
    MetricSmoothing.exists_smooth_sectional_nonneg_of_finite_metric (by simp) hn g hsec
  exact isCompactNonnegativeType_of_sectional_nonneg P h hh

end DifferentialGeometry.Geometry.Collapse

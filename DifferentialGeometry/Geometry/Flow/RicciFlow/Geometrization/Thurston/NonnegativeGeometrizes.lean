module

public import DifferentialGeometry.Geometry.Thurston.NonnegativeGeometrizes
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston.SphericalStructureStandard
import all DifferentialGeometry.Topology.ThreeManifold.StandardFactors

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston

universe u

theorem geometrizes_of_nonnegative_of_classification (hC : Thurston.ClosedNonnegativeClassification.{u})
    (hF : Thurston.FlatStructurePrime.{u}) (hS : Thurston.SphericalProductStandardConnectedSum.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3) (g : SmoothRiemannianMetric (𝓡 3) P.Carrier)
    (hsec : SectionalBoundedBelow g 0) : ThreeManifold.Geometrizes P := by
  obtain ⟨G, hG | hG | hG⟩ := Thurston.exists_geometricStructure_of_nonnegative hC P g hsec
  · exact geometrizes_of_sphericalStructure P G hG
  · exact geometrizes_of_sphericalProductStructure hS P G hG
  · exact Thurston.geometrizes_of_euclideanStructure hF P G hG

theorem geometrizes_of_nonnegative_of_trichotomy (hT : Thurston.ClosedNonnegativeTrichotomy.{u})
    (hF : Thurston.FlatStructurePrime.{u}) (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) P.Carrier) (hsec : SectionalBoundedBelow g 0) :
    ThreeManifold.Geometrizes P := by
  rcases hT P g hsec with hP | ⟨f, hf | hf⟩ | ⟨A, B, ⟨eA⟩, ⟨eB⟩, ⟨e⟩⟩ | ⟨G, hG⟩
  · exact geometrizes_of_isStandardFactor P (Or.inl hP)
  · exact geometrizes_of_isStandardFactor P (Or.inr ⟨f, hf⟩)
  · have h := Diffeomorph.preservesOrientation_opposite hf
    rw [ManifoldOrientation.opposite_opposite] at h
    exact geometrizes_of_isPoincareStandard P
      (isStandardConnectedSum_of_standard_factor P.opposite (Or.inr ⟨f, h⟩))
  · have hAB := isStandardConnectedSum_connectedSum_of_standardFactor A B
      (Or.inl ⟨_, ⟨eA⟩⟩) (Or.inl ⟨_, ⟨eB⟩⟩)
    exact geometrizes_of_isPoincareStandard P (isStandardConnectedSum_of_diffeomorph e.1 hAB)
  · exact Thurston.geometrizes_of_euclideanStructure hF P G hG

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston

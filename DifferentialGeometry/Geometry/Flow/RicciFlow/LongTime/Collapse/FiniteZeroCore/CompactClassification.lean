module

public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.NonnegativeSectional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.NonnegativeClassificationProof
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteZeroCore

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isCompactNonnegativeType_of_sectional_nonneg (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) P.Carrier) (hsec : Comparison.SectionalBoundedBelow g 0) :
    Collapse.IsCompactNonnegativeType P := by
  exact (DifferentialGeometry.Geometry.exists_geometricStructure_of_boundaryless g hsec).elim
    (fun G hG => hG.elim
      (Collapse.isCompactNonnegativeType_of_spherical P G)
      (fun hG => hG.elim
        (Collapse.isCompactNonnegativeType_of_sphericalProduct P G)
        (Collapse.isCompactNonnegativeType_of_euclidean P G)))

theorem isCompactNonnegativeType_of_finite_metric (P : ConnectedClosedOrientedManifold.{u} 3)
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) n E3 (TangentSpace (𝓡 3) : P.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace (𝓡 3) x), 0 ≤ g.sectionalCurvature x v w) :
    Collapse.IsCompactNonnegativeType P := by
  obtain ⟨h, hh⟩ :=
    DimensionThree.exists_smooth_sectional_nonneg_of_finite_metric (by simp) hn g hsec
  exact isCompactNonnegativeType_of_sectional_nonneg P h hh

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteZeroCore

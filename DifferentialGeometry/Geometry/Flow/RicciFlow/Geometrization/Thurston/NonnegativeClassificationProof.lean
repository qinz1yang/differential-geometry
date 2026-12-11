module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.NonnegativeClassificationProof
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston.NonnegativeGeometrizes

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Thurston
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "MM3" => DifferentialGeometry.Topology.Morse.MorseModel 3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem geometrizes_of_sectional_nonneg
    (P : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) P.Carrier) (hsec : Comparison.SectionalBoundedBelow g 0) :
    DifferentialGeometry.Topology.ThreeManifold.Geometrizes P :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston.geometrizes_of_nonnegative_of_classification DifferentialGeometry.Geometry.closedNonnegativeClassification
    DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston.flatStructurePrime
    sphericalProductStandardConnectedSum
    P g hsec

end DifferentialGeometry.Geometry

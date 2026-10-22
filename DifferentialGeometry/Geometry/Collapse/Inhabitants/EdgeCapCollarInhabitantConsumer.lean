import DifferentialGeometry.Geometry.Collapse.Inhabitants.EdgeCapCollarInhabitant

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set Metric
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Collapse.EdgeCapCarrier
open DifferentialGeometry.Geometry.Collapse.EdgeCapCylindrical
open DifferentialGeometry.Geometry.Collapse.EdgeCapDistance
open DifferentialGeometry.Geometry.Collapse.EdgeCapGeodesic
open DifferentialGeometry.Geometry.Collapse.EdgeCapHeight
open DifferentialGeometry.Geometry.Collapse.EdgeCapPlane
open DifferentialGeometry.Geometry.Collapse.EdgeCapProduct
open DifferentialGeometry.Geometry.Collapse.EdgeCapRadial
open DifferentialGeometry.Geometry.Collapse.EdgeCapSurface
open DifferentialGeometry.Geometry.Collapse.EdgeCapRankOne
open DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] capExampleSigma capExampleMetricSpace capExampleEDist
  capExampleDist capExampleUniform capExampleEMetric capExamplePseudo capExampleBundle
  capExampleRiemannian capExampleContinuous capExampleComplete capExampleProper capExampleDimension

open DifferentialGeometry.Geometry.Collapse.EdgeCapCollarInhabitant

namespace DifferentialGeometry.Geometry.Collapse.EdgeCapCollarInhabitantConsumer

local instance capProductSurfaceMetricSpace : MetricSpace E2 :=
  EdgeCapSplitting.capSurfaceMetricSpace
local instance capProductSurfaceSigma : SigmaCompactSpace E2 := by infer_instance
local instance capProductSurfaceEDist : EDist E2 := EdgeCapSplitting.capSurfaceEDist
local instance capProductSurfaceDist : Dist E2 := EdgeCapSplitting.capSurfaceDist
local instance capProductSurfaceUniform : UniformSpace E2 :=
  EdgeCapSplitting.capSurfaceUniform
local instance capProductSurfaceEMetric : PseudoEMetricSpace E2 :=
  EdgeCapSplitting.capSurfaceEMetric
local instance capProductSurfacePseudo : PseudoMetricSpace E2 :=
  EdgeCapSplitting.capSurfacePseudo
local instance capProductSurfaceBundle :
    RiemannianBundle (TangentSpace (𝓡 2) : E2 → Type _) :=
  ⟨(scaledCapMetric capExampleEpsilon capExampleEpsilon_pos).toRiemannianMetric⟩
local instance capProductSurfaceRiemannian : IsRiemannianManifold (𝓡 2) E2 :=
  ⟨fun _ _ => rfl⟩
local instance capProductSurfaceComplete : CompleteSpace E2 :=
  (scaledCapComplete capExampleEpsilon capExampleEpsilon_pos).complete

theorem capExampleClosedSlabConsumer (y : E3)
    (hy : y ∈ ball capExampleEdgeChart.center (100 * capExampleDelta))
    (hc : |capExampleEdgeChart.coord y| ≤ 4 * capExampleDelta)
    (hH : edgeRowHeight capExampleDelta capExampleF (fun _ => 1) y ≤
      4 * capExampleDelta) :
    y ∈ (capExampleEdgeDiskPacket.slabOpen : Set E3) ∧
      (∃ s : ℝ × E2, |s.1| < 5 * capExampleDelta ∧
        dist s.2 (0 : E2) < 5 * capExampleDelta ∧
        capProductTheta s ∈ capProductEmbedding.source ∧
        capProductEmbedding (capProductTheta s) = y) := by
  constructor
  · exact capExampleEdgeDiskPacket.slab_subset y hy hc hH
  · exact capExampleEdgeProductModel.slab y hy hc hH

end DifferentialGeometry.Geometry.Collapse.EdgeCapCollarInhabitantConsumer

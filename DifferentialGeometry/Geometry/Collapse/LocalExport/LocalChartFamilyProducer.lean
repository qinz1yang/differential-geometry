import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimFibreTypeThresholdApplications
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelEmbeddingThreshold
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeCoordinatesReordered
import DifferentialGeometry.Geometry.Collapse.SimultaneousSlimPackets

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u v

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem lt_of_sqrt_budget {ε τ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 100) (hτ : 0 ≤ τ)
    (hθ : 140 * Real.sqrt τ < ε ^ 2 / 20) : τ < 1 / 10000 := by
  have hs0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hε2 : ε ^ 2 < 1 / 10000 := by nlinarith
  have hs : Real.sqrt τ < 1 / 100 := by nlinarith
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ
  nlinarith

end DifferentialGeometry.Geometry.Collapse

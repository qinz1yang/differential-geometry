import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14StagedApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14StagedSTG
import DifferentialGeometry.Geometry.Fibration.EdgeCollarCircleApplications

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

def collarCircleWidthThreshold (p : C14PreLip) : ℝ :=
  (eventually_collar_point_mem_two_stratum_and_near_circle_centre p.Λ_pos).choose

theorem collarCircleWidthThreshold_pos (p : C14PreLip) : 0 < collarCircleWidthThreshold p :=
  (eventually_collar_point_mem_two_stratum_and_near_circle_centre p.Λ_pos).choose_spec.1

def collarCircleTolerances : C14StagedRequestsSTG :=
  { C14StagedRequestsSTG.trivial with
    w := fun p => collarCircleWidthThreshold p / 2
    w_pos := fun p => half_pos (collarCircleWidthThreshold_pos p) }

def collarRowsBeta2 (p : C14PreGcSTG) : ℝ :=
  min 1 (min 1 (min (tcp03η₂ p.toC14Tol) (tcp03σ p.toC14Tol / 3)))

theorem collarRowsBeta2_pos (p : C14PreGcSTG) : 0 < collarRowsBeta2 p := by
  unfold collarRowsBeta2
  exact lt_min one_pos (lt_min one_pos (lt_min (tcp03η₂_pos p.toC14Tol)
    (div_pos (tcp03σ_pos p.toC14Tol) (by norm_num))))

theorem collarRowsBeta2_le (q : C14PreCollar) :
    collarRowsBeta2 q.toGc ≤ c14RowsRq.β₂ q :=
  le_rfl

def collarRowsTolerances : C14StagedRequestsSTG :=
  c14RowsRq.withEarlyβ₂ collarRowsBeta2 collarRowsBeta2_pos

theorem C14Pre.rows_meets_of_collarRowsTolerances {P : C14Pre} (h : collarRowsTolerances.toStagedRequests.Meets P) :
    sgp03StagedRq.Meets P ∧ egp04StagedRq.Meets P ∧ tcp03StagedRq.Meets P := by
  have hM := C14StagedRequests.Meets.of_withEarlyβ₂ collarRowsBeta2_le h
  exact ⟨hM.inf_left, hM.inf_right.inf_left, hM.inf_right.inf_right⟩

end DifferentialGeometry.Geometry.Collapse

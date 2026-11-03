module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyRowTolerances
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCollarScaleTolerances
public import DifferentialGeometry.Geometry.Fibration.EdgeCollarCircleApplications

@[expose] public section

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

def collarCircleWidthThreshold (p : LocalChartFamilyLipschitzParameters) : ℝ :=
  (eventually_collar_point_mem_two_stratum_and_near_circle_centre p.Λ_pos).choose

theorem collarCircleWidthThreshold_pos (p : LocalChartFamilyLipschitzParameters) : 0 < collarCircleWidthThreshold p :=
  (eventually_collar_point_mem_two_stratum_and_near_circle_centre p.Λ_pos).choose_spec.1

def collarCircleTolerances : LocalChartFamilyCollarScaleToleranceBounds :=
  { LocalChartFamilyCollarScaleToleranceBounds.trivial with
    w := fun p => collarCircleWidthThreshold p / 2
    w_pos := fun p => half_pos (collarCircleWidthThreshold_pos p) }

def collarRowsBeta2 (p : LocalChartFamilyCollarScaleParameters) : ℝ :=
  min 1 (min 1 (min (circleZeroComparisonBetaTwoThreshold p.toLocalChartFamilyTolerances) (circleZeroComparisonBetaTwoBound p.toLocalChartFamilyTolerances / 3)))

theorem collarRowsBeta2_pos (p : LocalChartFamilyCollarScaleParameters) : 0 < collarRowsBeta2 p := by
  unfold collarRowsBeta2
  exact lt_min one_pos (lt_min one_pos (lt_min (circleZeroComparisonBetaTwoThreshold_pos p.toLocalChartFamilyTolerances)
    (div_pos (circleZeroComparisonBetaTwoBound_pos p.toLocalChartFamilyTolerances) (by norm_num))))

theorem collarRowsBeta2_le (q : LocalChartFamilyCollarParameters) :
    collarRowsBeta2 q.toGc ≤ c14RowsRq.β₂ q :=
  le_rfl

def collarRowsTolerances : LocalChartFamilyCollarScaleToleranceBounds :=
  c14RowsRq.withEarlyβ₂ collarRowsBeta2 collarRowsBeta2_pos

theorem LocalChartFamilyParameters.rows_meets_of_collarRowsTolerances {P : LocalChartFamilyParameters} (h : collarRowsTolerances.toStagedRequests.Meets P) :
    slimZeroComparisonToleranceBounds.Meets P ∧ edgeComparisonToleranceBounds.Meets P ∧ circleZeroComparisonToleranceBounds.Meets P := by
  have hM := LocalChartFamilyToleranceBounds.Meets.of_withEarlyβ₂ collarRowsBeta2_le h
  exact ⟨hM.inf_left, hM.inf_right.inf_left, hM.inf_right.inf_right⟩

end DifferentialGeometry.Geometry.Collapse

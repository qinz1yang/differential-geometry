import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeComparisonDeriv
import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelClosed
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

def edgeComparisonTolerances : LocalChartFamilyTolerances where
  γT := 1
  θs := 1 / 2
  θe := 1 / 2
  θ2 := 1 / 2
  Cρ := 1
  e₁ := 1
  C₁ := 1
  γT_pos := by norm_num
  γT_le := le_rfl
  θs_pos := by norm_num
  θs_lt := by norm_num
  θe_pos := by norm_num
  θe_lt := by norm_num
  θ2_pos := by norm_num
  θ2_lt := by norm_num
  Cρ_pos := one_pos
  e₁_pos := one_pos
  C₁_pos := one_pos

end DifferentialGeometry.Geometry.Collapse

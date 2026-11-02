import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightBinding
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithZeroCurvatureConsequences
import DifferentialGeometry.Geometry.Collapse.BoundaryLocalChartFamilyConstructionCusp

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem value_oscillation_of_sign {Y : Type} {S : Set Y} {U u : Y → ℝ} {j : Y} {a θ : ℝ}
    (ha : a = 1 ∨ a = -1) (h : ∀ y ∈ S, |U y - a * (u y - u j)| < θ) :
    ∀ y ∈ S, ∀ y' ∈ S, |U y - U y'| < |u y - u y'| + 2 * θ := by
  intro y hy y' hy'
  have h1 := h y hy
  have h2 := h y' hy'
  have hsplit : U y - U y' = (U y - a * (u y - u j)) - (U y' - a * (u y' - u j)) +
      a * (u y - u y') := by ring
  have habs : |a * (u y - u y')| = |u y - u y'| := by
    rcases ha with rfl | rfl
    · simp
    · simp [abs_sub_comm]
  calc |U y - U y'| ≤ |(U y - a * (u y - u j)) - (U y' - a * (u y' - u j))| +
        |a * (u y - u y')| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ |U y - a * (u y - u j)| + |U y' - a * (u y' - u j)| + |a * (u y - u y')| := by
        gcongr; exact abs_sub _ _
    _ < θ + θ + |u y - u y'| := by rw [habs]; linarith
    _ = |u y - u y'| + 2 * θ := by ring

end DifferentialGeometry.Geometry.Collapse

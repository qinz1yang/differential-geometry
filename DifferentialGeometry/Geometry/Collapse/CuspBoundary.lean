module

public import DifferentialGeometry.Geometry.Collapse.CuspBoundary.Defs
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Collapse.Parameters
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Defs
public import Mathlib.RingTheory.RegularLocalRing.Defs

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Topology.ThreeManifold Bundle
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem distanceToBoundary_eq_top_of_boundary_empty (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
    (h : W.model.boundary W.Carrier = ∅) (p : W.Carrier) :
    distanceToBoundary W g p = ⊤ := by
  unfold distanceToBoundary
  have : IsEmpty (W.model.boundary W.Carrier) := by
    rw [h]
    exact Set.isEmpty_coe_sort.mpr rfl
  exact iInf_of_empty _

end DifferentialGeometry.Geometry.Collapse

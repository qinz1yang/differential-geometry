import DifferentialGeometry.Geometry.Comparison.Synge.Even
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalSurfaceProductEuclidean
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5Closure
import DifferentialGeometry.Topology.Morse.EuclideanModelReverse
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Topology.Morse.NormalForm.Local

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.ClosedSurface

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

theorem simplyConnectedSpace_of_scalar_pos (o : ManifoldOrientation (𝓡 2) Z 2)
    (h : SmoothRiemannianMetric (𝓡 2) Z) (hscal : ∀ x, 0 < metricScalarAt h x) :
    SimplyConnectedSpace Z :=
  synge_simplyConnected_of_even_dim (n := 2) (by simp) le_rfl even_two h
    (Riemannian.hasPositiveSectionalCurvature_of_forall_metricScalarAt_pos_of_finrank_eq_two h
      (by simp) hscal)
    ⟨o.orientation, DifferentialGeometry.Topology.Manifold.isCompatibleOrientation_of_manifoldOrientation o⟩

end DifferentialGeometry.Geometry.ClosedSurface

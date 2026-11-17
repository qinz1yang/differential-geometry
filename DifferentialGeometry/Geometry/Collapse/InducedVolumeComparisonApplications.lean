module

public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.RiemannianBallVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeComparison
public import DifferentialGeometry.Topology.Manifold.ClosedOriented
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Riemannian

universe u

theorem closedManifold_curvatureScale_ballVolume_bounds
    (N : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N.Carrier)
    (hneg : ¬ SectionalBoundedBelow g 0) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    (p : N.Carrier) :
    curvatureRadius g p ≠ ⊤ ∧ 0 < (curvatureRadius g p).toReal ∧ 0 < firstVolumeScale g p w ∧
      (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
        4 * Real.pi * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 ∧
      ((curvatureRadius g p).toReal < firstVolumeScale g p w →
        w < (ballVolume g p (curvatureRadius g p).toReal).toReal /
          (curvatureRadius g p).toReal ^ 3) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
          (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (curvatureRadius g p).toReal ≤ 2 * firstVolumeScale g p w →
        w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
          (ballVolume g p (curvatureRadius g p).toReal).toReal /
            (curvatureRadius g p).toReal ^ 3) :=
  curvatureScale_ballVolume_bounds g (by simp) hneg hw hwc p

theorem compactCarrier_curvatureScale_ballVolume_bounds (W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u})
    [W.model.Boundaryless] [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (hneg : ¬ SectionalBoundedBelow g 0) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    (p : W.Carrier) :
    curvatureRadius g p ≠ ⊤ ∧ 0 < (curvatureRadius g p).toReal ∧ 0 < firstVolumeScale g p w ∧
      (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
        4 * Real.pi * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 ∧
      ((curvatureRadius g p).toReal < firstVolumeScale g p w →
        w < (ballVolume g p (curvatureRadius g p).toReal).toReal /
          (curvatureRadius g p).toReal ^ 3) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
          (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (curvatureRadius g p).toReal ≤ 2 * firstVolumeScale g p w →
        w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
          (ballVolume g p (curvatureRadius g p).toReal).toReal /
            (curvatureRadius g p).toReal ^ 3) :=
  curvatureScale_ballVolume_bounds g (by simp) hneg hw hwc p

end DifferentialGeometry.Geometry.Collapse

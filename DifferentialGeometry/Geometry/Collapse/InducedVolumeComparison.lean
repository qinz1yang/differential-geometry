module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Collapse.CurvatureScaleBalls
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import Mathlib.Topology.Separation.CompletelyRegular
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

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Adapter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem riemannianMetricComplete_iff_inducedMetricSpace
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric I M} :
    RiemannianMetricComplete (I := I) g ↔
      letI := inducedMetricSpace g
      CompleteSpace M :=
  letI := inducedMetricSpace g
  riemannianMetricComplete_iff_completeSpace (inducedMetricSpace_hmetric g)

end Adapter

section Consequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem isCompact_riemannianClosedBallOf {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g) (p : M) (r : ℝ) :
    IsCompact (riemannianClosedBallOf g p r) :=
  hg.closedEBall_isCompact p r

theorem inducedMetricSpace_properSpace_of_riemannianMetricComplete [T3Space M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete (I := I) g) :
    letI := inducedMetricSpace g
    ProperSpace M := by
  let := inducedMetricSpace g
  refine ProperSpace.of_isCompact_closedBall_of_le 0 fun p r hr => ?_
  rw [inducedMetricSpace_closedBall g p hr]
  exact isCompact_riemannianClosedBallOf hg p r

end Consequences

namespace Geometry.Collapse

open Geometry.Riemannian

section CurvatureScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius (g : SmoothRiemannianMetric I M)
    {p : M} {r : ℝ} (hr : 0 < r) (hR : ENNReal.ofReal r ≤ curvatureRadius g p) :
    ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹) := by
  rcases hR.lt_or_eq with hlt | heq
  · exact fun q hq => sectionalBoundedBelowAt_of_lt_curvatureRadius g hlt hq
  · have hfin : curvatureRadius g p ≠ ⊤ := heq ▸ ENNReal.ofReal_ne_top
    have hreal : (curvatureRadius g p).toReal = r := by
      rw [← heq, ENNReal.toReal_ofReal hr.le]
    simpa only [hreal] using sectionalBoundedBelowAt_of_curvatureRadius_ne_top g hfin

end CurvatureScale
end Geometry.Collapse

end DifferentialGeometry

import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
import DifferentialGeometry.Geometry.Comparison.RiemannianFourPoint
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M]

theorem fourPointComparison_of_sectional_lower_bound_on_compact_induced_ball
    (g : SmoothRiemannianMetric I M) (o : M) {κ R : ℝ} (hκ : 0 ≤ κ)
    (hsec : ∀ y ∈ riemannianBallOf g o (8 * R), SectionalBoundedBelowAt g y (-κ)) :
    letI := inducedMetricSpace g
    fourPointComparison κ (riemannianBallOf g o R) := by
  have hg : RiemannianMetricComplete (I := I) g :=
    riemannianMetricComplete_iff_inducedEMetricSpace.mpr
      (inducedEMetricSpace_completeSpace g)
  let := inducedMetricSpace g
  let : CompleteSpace M := riemannianMetricComplete_iff_inducedMetricSpace.mp hg
  rw [← inducedMetricSpace_ball g o R]
  apply fourPointComparison_of_sectional_lower_bound_on_eight_ball
    g (inducedMetricSpace_hmetric g) o hκ
  intro y hy
  rw [inducedMetricSpace_ball g o (8 * R)] at hy
  exact hsec y hy

end DifferentialGeometry.Geometry.Comparison.Toponogov

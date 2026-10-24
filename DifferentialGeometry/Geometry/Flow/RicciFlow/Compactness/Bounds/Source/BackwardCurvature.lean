import DifferentialGeometry.Analysis.ODE.QuadraticBackwardBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.CheegerGromovCompactness


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2

theorem eventually_scalar_le_on_backward_interval_of_tendstoUniformlyOn
    {ι X : Type*} {l : Filter ι} {K : Set X}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (F : ι → PointedFlowData.{u, uE, uH} (I := I) D)
    (f : ∀ i, X → (F i).M) {q : ι → ℝ} {σ b : ℝ} {C : ℝ≥0}
    (hC : 0 < C)
    (hslab : Icc (b - (6 * C * max σ 1)⁻¹) b ⊆ D.carrier)
    (hconv : TendstoUniformlyOn (fun i x => (F i).S.scalar b (f i x)) (fun _ => σ) l K)
    (hq : ∀ᶠ i in l, q i ≤ max σ 1)
    (hb : ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Ioo (b - (6 * C * max σ 1)⁻¹) b,
      q i < (F i).S.scalar t (f i x) →
      |derivWithin (fun s => (F i).S.scalar s (f i x)) (Iic t) t| ≤
        C * (F i).S.scalar t (f i x) ^ 2) :
    0 < (6 * C * max σ 1)⁻¹ ∧
      ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Icc (b - (6 * C * max σ 1)⁻¹) b,
        (F i).S.scalar t (f i x) ≤ 2 * max σ 1 := by
  apply DifferentialGeometry.Analysis.ODE.eventually_le_two_mul_on_backward_interval_of_tendstoUniformlyOn
    (r' := fun i t x => derivWithin (fun s => (F i).S.scalar s (f i x)) (Iic t) t)
    hC hconv hq _ _ hb
  · exact Filter.Eventually.of_forall fun i x hx => fun t ht =>
      ((F i).isSolution.scalarTime ht hslab (f i x)).continuousWithinAt
  · apply Filter.Eventually.of_forall
    intro i x hx t ht hqt
    have hderiv := ((F i).isSolution.scalarTime (K := Ioo (b - (6 * C * max σ 1)⁻¹) b)
      ht (Ioo_subset_Icc_self.trans hslab) (f i x)).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have hwithin := hderiv.hasDerivAt.hasDerivWithinAt (s := Iic t)
    rw [hwithin.derivWithin (uniqueDiffWithinAt_Iic t)]
    exact hderiv.hasDerivAt

end DifferentialGeometry.CheegerGromovCompactness

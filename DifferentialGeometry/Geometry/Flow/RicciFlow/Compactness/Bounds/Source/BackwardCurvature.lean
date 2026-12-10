module

public import DifferentialGeometry.Analysis.ODE.QuadraticBackwardBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.sigmaCompact Foundations.PointedFlowData.t2

theorem eventually_scalar_le_on_backward_interval_of_tendstoUniformlyOn
    {ι X : Type*} {l : Filter ι} {K : Set X}
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : ι → Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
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

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source

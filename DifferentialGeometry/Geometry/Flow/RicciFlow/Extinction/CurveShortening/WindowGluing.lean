module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.WindowGluing
import all DifferentialGeometry.Geometry.Flow.CurveShortening.WindowGluing
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalExistence
public import DifferentialGeometry.Analysis.Calculus.TimeJet.SliceDerivative
public import DifferentialGeometry.Topology.Continuous.Extremum
public import DifferentialGeometry.Analysis.Multilinear.Norm.OperatorNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace CurveMap

end CurveMap

variable [SigmaCompactSpace M] [t2M : T2Space M] [compactM : CompactSpace M] [nonemptyM : Nonempty M]
  [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

def curveShorteningTerminalClosure (B : RicciBackground (I := I) (M := M) D a b) : Prop :=
  ∀ (T : ℝ), a < T → T ≤ b → ∀ (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (K : ℝ), 0 ≤ K →
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.IsSolutionOn (I := I) c B.family.metric (Ico a T) →
    (∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K) →
    ∃ closed : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M,
      DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.IsSolutionOn (I := I) closed B.family.metric (Icc a T) ∧
      ∀ z t, t ∈ Ico a T → closed z t = c z t

omit compactM nonemptyM hBoundary in
def curveShorteningContinuation (B : RicciBackground (I := I) (M := M) D a b) : Prop :=
  ∀ (T : ℝ), a < T → T ≤ b → ∀ (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M)
    (hc : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.IsSolutionOn (I := I) c B.family.metric (Ico a T)) (K : ℝ), 0 ≤ K →
    (∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K) →
    ∃ cT : DifferentialGeometry.Geometry.Flow.CurveShortening.SmoothImmersion (I := I) (M := M),
      (∀ (N : ℕ) (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N),
        letI := DifferentialGeometry.Geometry.Flow.CurveShortening.smoothImmersionTopology e
        Tendsto
          (fun t : {t : ℝ // t ∈ Ico a T} =>
            DifferentialGeometry.Geometry.Flow.CurveShortening.SmoothImmersion.slice c hc.smooth hc.immersed t.1 t.2)
          (Filter.comap Subtype.val (𝓝[<] T)) (𝓝 cT)) ∧
      (∃ closed : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M, closed.IsSolutionOn B.family.metric (Icc a T) ∧
        (∀ z t, t ∈ Ico a T → closed z t = c z t) ∧ (∀ z, closed z T = cT.map z)) ∧
      (T < b → ∃ τ > 0, T + τ ≤ b ∧ ∃ extended : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M,
        extended.IsSolutionOn B.family.metric (Icc a (T + τ)) ∧
        (∀ z t, t ∈ Ico a T → extended z t = c z t))

omit compactM nonemptyM hBoundary in
def curveShorteningExtension (B : RicciBackground (I := I) (M := M) D a b) : Prop :=
  ∀ (T : ℝ), a < T → T < b → ∀ (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (K : ℝ), 0 ≤ K →
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.IsSolutionOn (I := I) c B.family.metric (Ico a T) →
    (∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K) →
    ∃ τ > 0, T + τ ≤ b ∧ ∃ extended : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M,
      DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.IsSolutionOn (I := I) extended B.family.metric (Icc a (T + τ)) ∧
      ∀ z t, t ∈ Ico a T → extended z t = c z t

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end
open Set
open scoped Pointwise

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

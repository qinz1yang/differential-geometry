module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Product
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

def arcLength (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) (p q t : ℝ) : ℝ :=
  ∫ x in p..q, c.speed g x t

def arcTotalCurvature (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (p q t : ℝ) : ℝ :=
  ∫ x in p..q, c.curvature g x t * c.speed g x t

def arcEnergy (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) (p q t : ℝ) : ℝ :=
  ∫ x in p..q, c.curvatureSq g x t * c.speed g x t

structure SliceRegularity (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) : Prop where
  speed_continuous : Continuous fun x => c.speed g x t
  curvatureSq_continuous : Continuous fun x => c.curvatureSq g x t
  curvatureSq_speed_periodic : Function.Periodic (fun x => c.curvatureSq g x t * c.speed g x t) 1

end CurveMap

namespace ProductCurve

structure SliceRegularity (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda t : ℝ) : Prop where
  speed_continuous : Continuous fun x => c.speed g lambda x t
  curvatureSq_continuous : Continuous fun x => c.curvatureSq g lambda x t
  curvatureSq_speed_periodic :
    Function.Periodic (fun x => c.curvatureSq g lambda x t * c.speed g lambda x t) 1

end ProductCurve

variable [SigmaCompactSpace M] [t2M : T2Space M]

variable [compactM : CompactSpace M] [nonemptyM : Nonempty M] [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

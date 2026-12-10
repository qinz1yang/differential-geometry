module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalExistence
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LoopFamilyVelocityExtension
public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

def _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normalVelocityError (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) : c.Field (I := I) := fun x t =>
  let W := c.velocity (I := I) J x t - c.curvatureVector g x t
  W - (g t).inner (c.lift x t) W (c.unitTangent g x t) • c.unitTangent g x t

def _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.areaError (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) : ℝ → ℝ :=
  c.integral g (fun x t => Real.sqrt (c.normSq g (c.normalVelocityError g J) x t))

end CurveMap

def loopFamilyLeastArea (g : ℝ → SmoothRiemannianMetric I M)
    (γ : ℝ → ContinuousFreeLoop M) (t : ℝ) : ℝ :=
  sInf (DifferentialGeometry.Geometry.Measure.Area.competitorAreas (g t) (γ t))

def regularLoopSlice (γ : ℝ → ContinuousFreeLoop M) {J : Set ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    DifferentialGeometry.Topology.LoopSpace.RegularLoop I M where
  toContinuousLoop := γ t
  contMDiff_lift := ((curveOfLoopFamily γ).smooth_slice hγ ht).of_le (by simp)

def scalarMinimum (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) : ℝ :=
  sInf (Set.range (G.scalar t))

def areaIntegratingFactor (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (s v : ℝ) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * ∫ w in s..v, scalarMinimum G w)

end DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic

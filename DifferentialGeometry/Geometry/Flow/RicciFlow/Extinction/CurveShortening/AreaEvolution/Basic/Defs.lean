module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LoopFamilyVelocityExtension
public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

def normalVelocityError (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) : c.Field (I := I) := fun x t =>
  let W := c.velocity (I := I) J x t - c.curvatureVector g x t
  W - (g t).inner (c.lift x t) W (c.unitTangent g x t) • c.unitTangent g x t

def areaError (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) : ℝ → ℝ :=
  c.integral g (fun x t => Real.sqrt (c.normSq g (c.normalVelocityError g J) x t))

end CurveMap

def loopFamilyLeastArea (g : ℝ → SmoothRiemannianMetric I M)
    (γ : ℝ → ContinuousFreeLoop M) (t : ℝ) : ℝ :=
  sInf (Geometry.Measure.Area.FreeLoop.competitorAreas (g t) (γ t))

def regularLoopSlice (γ : ℝ → ContinuousFreeLoop M) {J : Set ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    Width.RegularLoop I M where
  toContinuousLoop := γ t
  contMDiff_lift := ((curveOfLoopFamily γ).smooth_slice hγ ht).of_le (by simp)

def scalarMinimum (G : SolutionFamily (I := I) (M := M)) (t : ℝ) : ℝ :=
  sInf (Set.range (G.scalar t))

def areaIntegratingFactor (G : SolutionFamily (I := I) (M := M)) (s v : ℝ) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * ∫ w in s..v, scalarMinimum G w)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

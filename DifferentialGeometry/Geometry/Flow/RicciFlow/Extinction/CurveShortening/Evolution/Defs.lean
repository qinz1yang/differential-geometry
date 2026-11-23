module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Algebra.Ring.IsFormallyReal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

namespace CurveMap

def ricciTangent (c : CurveMap M) (G : SolutionFamily (I := I) (M := M)) (x t : ℝ) : ℝ :=
  G.ricciAt t (c.lift x t) (vec2 (c.unitTangent G.metric x t) (c.unitTangent G.metric x t))

def q (c : CurveMap M) (G : SolutionFamily (I := I) (M := M)) (x t : ℝ) : ℝ :=
  c.curvatureSq G.metric x t + c.ricciTangent G x t

def normalCurvatureDerivative (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) :
    c.Field (I := I) := fun x t =>
  c.Ds g (c.curvatureVector g) x t + c.curvatureSq g x t • c.unitTangent g x t

def regularizedCurvature (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (ε x t : ℝ) : ℝ := Real.sqrt (c.curvatureSq g x t + ε ^ 2)


end CurveMap

variable {D : RealTimeInterval} {a b s u : ℝ}

def CurveMap.PairingEvolution (B : RicciBackground (I := I) (M := M) D a b)
    (c : CurveMap M) : Prop :=
  ∀ x t, t ∈ Icc s u → HasDerivWithinAt
    (fun r => c.normSq B.family.metric (c.X) x r)
    (-2 * c.normSq B.family.metric (c.X) x t * c.q B.family x t) (Icc s u) t

def CurveMap.SpeedEvolution (B : RicciBackground (I := I) (M := M) D a b)
    (c : CurveMap M) : Prop :=
  ∀ x t, t ∈ Icc s u → HasDerivWithinAt (c.speed B.family.metric x)
    (-(c.q B.family x t) * c.speed B.family.metric x t) (Icc s u) t

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

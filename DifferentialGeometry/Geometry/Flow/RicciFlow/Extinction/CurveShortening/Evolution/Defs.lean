module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution.Defs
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

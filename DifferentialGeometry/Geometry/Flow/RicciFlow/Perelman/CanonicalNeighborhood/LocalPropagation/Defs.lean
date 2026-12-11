module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.Interfaces
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.ScalarDifferential
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

universe u uE uH

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open _root_.Bundle
open Filter
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

section Interfaces

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

def GoodPointBoundsOn (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (eps kappa CStar : Real) : Prop :=
  ∀ (x : M) (t : Real), IsGoodPoint.{u, uE, uH} (I := I) eps kappa S D x t →
    (∀ v : TangentSpace I x,
        |Evolution.Curvature.scalarDifferential (I := I) S t x v| ≤
          2 * CStar * (S.scalar t x * Real.sqrt (S.scalar t x)) *
            Real.sqrt ((S.metric t).inner x v v)) ∧
      |deriv (fun tau : Real => S.scalar tau x) t| ≤ CStar * S.scalar t x ^ 2

def localPropagationRadius (CStar : Real) : Real := 1 / (20 * (CStar + 1))

end Interfaces

section Pinching

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

def RmNormLeOfCurvatureOperatorBounds (I : ModelWithCorners Real E H) : Prop :=
  ∃ C : Real, 0 ≤ C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
      (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      OrthonormalBasisAt (I := I) (S.metric t) x basis →
      ∀ a : Real,
        (∀ i : Fin 3, |orderedSectionalCurvaturesAt (I := I) x basis
            ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.metric t) x⟩ i| ≤ a) →
          Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := I) S t x) ≤ C * a

def RmNormBoundOn (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (C3 : Real) : Prop :=
  ∀ (t : Real) (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
    OrthonormalBasisAt (I := I) (S.metric t) x basis →
    ∀ a : Real,
      (∀ i : Fin 3, |orderedSectionalCurvaturesAt (I := I) x basis
          ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.metric t) x⟩ i| ≤ a) →
        Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := I) S t x) ≤ C3 * a

end Pinching

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.AllScales

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]

def CurvatureOperatorNonnegative
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) : Prop :=
  ∀ t ∈ (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.ancient T).carrier,
    ∀ x : M,
      (⟨S.rm04 t x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.metric t) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)

structure KappaSolution
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T kappa : Real) : Prop where
  nonempty : Nonempty M
  connected : ConnectedSpace M
  isSolution : IsSolutionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.ancient T)
  complete : ∀ t ∈ (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.ancient T).carrier,
    DifferentialGeometry.RiemannianMetricComplete (I := I) (S.metric t)
  curvatureOperator_nonnegative : CurvatureOperatorNonnegative (I := I) S T
  kappa_pos : 0 < kappa
  noncollapsed : KappaNoncollapsedOnAllScales S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.ancient T) kappa
  bounded_curvature :
    ∀ t ∈ (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.ancient T).carrier,
      ∃ C : Real, 0 ≤ C ∧ ∀ x : M, Noncollapsing.FlowMetricBall.rmNormSq S t x ≤ C
  nonflat :
    ¬ (∀ t ∈ (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.ancient T).carrier,
      ∀ x : M, S.rm04 t x = 0)

theorem KappaSolution.curvatureOperator_nonnegative_at
    {T kappa : Real}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : KappaSolution (I := I) S T kappa)
    {t : Real} (ht : t ∈ (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.ancient T).carrier)
    (x : M) :
    (⟨S.rm04 t x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩ :
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :=
  hS.curvatureOperator_nonnegative t ht x

end

end DifferentialGeometry.RicciFlow.Perelman

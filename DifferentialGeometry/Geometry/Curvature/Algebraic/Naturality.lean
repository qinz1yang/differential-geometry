module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [IsManifold I 3 M]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] in
theorem algebraicCurvatureTensorProjection_comp_linearIsometry
    (g : SmoothRiemannianMetric I M) (p y : M)
    (e : TangentSpace I p ≃L[Real] TangentSpace I y)
    (he : ∀ v w : TangentSpace I p,
      g.inner y (e v) (e w) = g.inner p v w)
    (A B : Tensor04At (I := I) (M := M) p) :
    inner0S (I := I) g y 4
        (A.compContinuousLinearMap (fun _ : Fin 4 => e.symm.toContinuousLinearMap))
        (B.compContinuousLinearMap (fun _ : Fin 4 => e.symm.toContinuousLinearMap)) =
      inner0S (I := I) g p 4 A B ∧
    (algebraicCurvatureTensorProjection (I := I) g y
        (A.compContinuousLinearMap (fun _ : Fin 4 => e.symm.toContinuousLinearMap)) :
      Tensor04At (I := I) (M := M) y) =
      (algebraicCurvatureTensorProjection (I := I) g p A :
        Tensor04At (I := I) (M := M) p).compContinuousLinearMap
        (fun _ : Fin 4 => e.symm.toContinuousLinearMap) := by
  classical
  have hesymm : ∀ v w : TangentSpace I y,
      g.inner p (e.symm v) (e.symm w) = g.inner y v w := by
    intro v w
    simpa using (he (e.symm v) (e.symm w)).symm
  constructor
  · exact DifferentialGeometry.Geometry.Metric.TensorInner.inner0S_comp_of_isometry (I := I) (M := M)
      (g0 := g) (g1 := g) (p := y) (y := p)
      (e := e.symm) hesymm 4 A B
  · exact algebraicCurvatureTensorProjection_comp_of_isometry (I := I) (M := M)
      (g0 := g) (g1 := g) (p := y) (y := p)
      (e := e.symm) hesymm A

theorem isAlgCurvForm_compContinuousLinearMap
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    (ι : F ≃L[Real] TangentSpace I x) :
    IsAlgCurvForm (fun a b c d =>
      (metricRm04At (I := I) (M := M) g x).compContinuousLinearMap
        (fun _ => ι.toContinuousLinearMap) ![a, b, c, d]) := by
  have hT := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) g x)
  change IsAlgCurvForm
    (fun a b c d => metricRm04At (I := I) (M := M) g x ![a, b, c, d]) at hT
  exact hT.compContinuousLinearMap ι.toContinuousLinearMap

end DifferentialGeometry.Geometry.Curvature

end

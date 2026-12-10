module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
public import DifferentialGeometry.Geometry.Operator.Hessian.Realization

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hasDerivAt_normGradSq {x : M} {t : Real}
    (g : Real -> SmoothRiemannianMetric I M)
    (f : Real -> M -> Real) (ft : M -> Real)
    (Q : TensorField.Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hdf : ∀ X : TangentSpace I x,
      HasDerivAt
        (fun r : Real => mvfderiv (I := I) (f r) x X)
        (mvfderiv (I := I) ft x X) t) :
    HasDerivAt
      (fun r : Real =>
        (g r).inner x
          (gradientFun (I := I) (g r) (f r) x)
          (gradientFun (I := I) (g r) (f r) x))
      (2 * Q (fun a : Fin 2 =>
          if a = 0 then gradientFun (I := I) (g t) (f t) x
          else gradientFun (I := I) (g t) (f t) x) +
        2 * (g t).inner x
          (gradientFun (I := I) (g t) ft x)
          (gradientFun (I := I) (g t) (f t) x)) t := by
  let A : Real -> TensorField.Tensor0SSpace 1 I x := fun r =>
    differential1FormFun (I := I) (f r) x
  let Adot : TensorField.Tensor0SSpace 1 I x := differential1FormFun (I := I) ft x
  have hA (X : TangentSpace I x) :
      HasDerivAt
        (fun r : Real => A r (fun _ : Fin 1 => X))
        (Adot (fun _ : Fin 1 => X)) t := by
    simpa only [A, Adot, differential1FormFun_apply_eq_mvfderiv] using hdf X
  have hbase := hasDerivAt_normSq0S_one_of_metric_variation (I := I) g Q A Adot hg hA
  have hsharp (m : SmoothRiemannianMetric I M) (u : M -> Real) :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) m x (differential1FormFun (I := I) u x) =
        gradientFun (I := I) m u x := by
    apply DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatLinear_injective (I := I) m x
    ext X
    change m.inner x
        (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) m x (differential1FormFun (I := I) u x)) X =
      m.inner x (gradientFun (I := I) m u x) X
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp_inner, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
    exact differential1FormFun_apply_eq_inner_gradientFun (I := I) m u x X
  have hnorm (m : SmoothRiemannianMetric I M) (u : M -> Real) :
      normSq0S (I := I) m x 1 (differential1FormFun (I := I) u x) =
        m.inner x
          (gradientFun (I := I) m u x)
          (gradientFun (I := I) m u x) := by
    rw [normSq0S_eq_inner, inner0S_one_eq_cotangent, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentInner_eq_sharp,
      hsharp]
  have hcross :
      inner0S (I := I) (g t) x 1
          (differential1FormFun (I := I) ft x)
          (differential1FormFun (I := I) (f t) x) =
        (g t).inner x
          (gradientFun (I := I) (g t) ft x)
          (gradientFun (I := I) (g t) (f t) x) := by
    rw [inner0S_one_eq_cotangent, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentInner_eq_sharp,
      hsharp (g t) ft, hsharp (g t) (f t)]
  dsimp only [A, Adot] at hbase
  rw [hsharp (g t) (f t), hcross] at hbase
  exact hbase.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r => (hnorm (g r) (f r)).symm)

end DifferentialGeometry.Geometry

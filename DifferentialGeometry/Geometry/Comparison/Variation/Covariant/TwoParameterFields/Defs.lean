module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

noncomputable def covFst
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real) :
    TangentSpace I (f s t) :=
  covDerivAlong (I := I) g (fun r : Real => f r t)
    (fun r : Real => V r t) s

noncomputable def covSnd
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real) :
    TangentSpace I (f s t) :=
  covDerivAlong (I := I) g (fun v : Real => f s v)
    (fun v : Real => V s v) t

noncomputable def varFst (f : Real → Real → M) (s t : Real) :
    TangentSpace I (f s t) :=
  mfderiv (modelWithCornersSelf Real Real) I (fun r : Real => f r t) s
    (1 : Real)

noncomputable def varSnd (f : Real → Real → M) (s t : Real) :
    TangentSpace I (f s t) :=
  mfderiv (modelWithCornersSelf Real Real) I (fun v : Real => f s v) t
    (1 : Real)

noncomputable def covSnd2
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real) :
    TangentSpace I (f s t) :=
  covSnd (I := I) g f (fun r v => covSnd (I := I) g f V r v) s t

noncomputable def covFstSnd
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real) :
    TangentSpace I (f s t) :=
  covFst (I := I) g f (fun r v => covSnd (I := I) g f V r v) s t

noncomputable def covSndFst
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real) :
    TangentSpace I (f s t) :=
  covSnd (I := I) g f (fun r v => covFst (I := I) g f V r v) s t

noncomputable def curvAlong
    (g : SmoothRiemannianMetric I M) (γ : Real → M)
    (X Y Z : ∀ s : Real, TangentSpace I (γ s)) (t : Real) :
    TangentSpace I (γ t) :=
  (DifferentialGeometry.Geometry.Curvature.riemannOp
    (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) (γ t))
    (X t) (Y t) (Z t)

noncomputable def varCurv
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real) :
    TangentSpace I (f s t) :=
  curvAlong (I := I) g (fun v : Real => f s v)
    (fun v : Real => varFst (I := I) f s v)
    (fun v : Real => varSnd (I := I) f s v)
    (fun v : Real => V s v) t

noncomputable def jacobianCurv
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real) :
    TangentSpace I (f s t) :=
  curvAlong (I := I) g (fun r : Real => f r t)
    (fun r : Real => V r t)
    (fun r : Real => varSnd (I := I) f r t)
    (fun r : Real => varSnd (I := I) f r t) s

noncomputable def curvDerivAlong
    (g : SmoothRiemannianMetric I M) (γ : Real → M)
    (X Y Z : ∀ s : Real, TangentSpace I (γ s)) (t : Real) :
    TangentSpace I (γ t) :=
  covDerivAlong (I := I) g γ
      (fun s : Real => curvAlong (I := I) g γ X Y Z s) t -
    curvAlong (I := I) g γ
      (fun s : Real => covDerivAlong (I := I) g γ X s) Y Z t -
    curvAlong (I := I) g γ X
      (fun s : Real => covDerivAlong (I := I) g γ Y s) Z t -
    curvAlong (I := I) g γ X Y
      (fun s : Real => covDerivAlong (I := I) g γ Z s) t

noncomputable def jacobianVarForce
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (t : Real) :
    TangentSpace I (f 0 t) :=
  - (curvDerivAlong (I := I) g (fun v : Real => f 0 v)
        (fun v : Real => varFst (I := I) f 0 v)
        (fun v : Real => varSnd (I := I) f 0 v)
        (fun v : Real => V 0 v) t +
      curvAlong (I := I) g (fun v : Real => f 0 v)
        (fun v : Real =>
          covSnd (I := I) g f
            (fun s w => varFst (I := I) f s w) 0 v)
        (fun v : Real => varSnd (I := I) f 0 v)
        (fun v : Real => V 0 v) t +
      (2 : Real) •
        varCurv (I := I) g f
          (fun s v => covSnd (I := I) g f V s v) 0 t +
      curvDerivAlong (I := I) g (fun s : Real => f s t)
        (fun s : Real => V s t)
        (fun s : Real => varSnd (I := I) f s t)
        (fun s : Real => varSnd (I := I) f s t) 0 +
      curvAlong (I := I) g (fun v : Real => f 0 v)
        (fun v : Real => V 0 v)
        (fun v : Real =>
          covSnd (I := I) g f
            (fun s w => varFst (I := I) f s w) 0 v)
        (fun v : Real => varSnd (I := I) f 0 v) t +
      curvAlong (I := I) g (fun v : Real => f 0 v)
        (fun v : Real => V 0 v)
        (fun v : Real => varSnd (I := I) f 0 v)
        (fun v : Real =>
          covSnd (I := I) g f
            (fun s w => varFst (I := I) f s w) 0 v) t)

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

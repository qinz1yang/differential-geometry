module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
public import DifferentialGeometry.Geometry.Curvature.Contractions.CurvatureAction

public section

open DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Coordinates

open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem curvatureAction0SAt_nablaRm04Field_eq_neg_sum_metricRm04_raise
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    curvatureAction0SAt (I := I) (S.rm13 t)
        (nablaRm04Field (I := I) S t x₀)
        (coordinateFrameAt (I := I) x₀ a x₀) (coordinateFrameAt (I := I) x₀ c x₀)
        (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m) =
      -∑ q : Fin 5,
        S.rm04 t x₀
          (vec4 (I := I) (coordinateFrameAt (I := I) x₀ a x₀)
            (coordinateFrameAt (I := I) x₀ c x₀)
            (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m q)
            (cotangentSharp (I := I) (S.metric t) x₀
              (oneFormAtSlot0S (I := I) (nablaRm04Field (I := I) S t x₀)
                (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m) q))) :=
  curvatureAction0SAt_eq_neg_sum_riemann04_raise (I := I) (S.metric t) (S.rm13 t)
    (S.rm04 t x₀)
    (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04LowersRm13At (I := I) S t x₀)
    (nablaRm04Field (I := I) S t x₀)
    (coordinateFrameAt (I := I) x₀ a x₀) (coordinateFrameAt (I := I) x₀ c x₀)
    (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m)

end DifferentialGeometry.RicciFlow

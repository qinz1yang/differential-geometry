module

public import DifferentialGeometry.Geometry.Coordinates.Fields.Tensor
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.Formula
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.Basic

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS

open _root_.Bundle Set DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped BigOperators Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]

theorem nablaRS_coordFrame_1_2_of_smooth
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (A : TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 2)
    (x₀ : M)
    (k i j : CoordinateIdx (𝕜 := 𝕜) E) :
    coordComponentRSAt (I := I)
      (Connection.TensorNabla.nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        1 2 cov X A x₀)
      (Fields.upperIdx1 k)
      (Fields.lowerIdx2 i j)
    =
      coordDerivRSAt (I := I) (fun x => X x) x₀ (fun x => A x)
        (Fields.upperIdx1 k)
        (Fields.lowerIdx2 i j)
      +
      ∑ m : CoordinateIdx (𝕜 := 𝕜) E,
        Connection.christoffelAlongInFrame cov
          (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) m k
        *
        coordComponentRSAt (I := I)
          (A x₀)
          (Fields.upperIdx1 m)
          (Fields.lowerIdx2 i j)
      -
      ∑ m : CoordinateIdx (𝕜 := 𝕜) E,
        Connection.christoffelAlongInFrame cov
          (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) i m
        *
        coordComponentRSAt (I := I)
          (A x₀)
          (Fields.upperIdx1 k)
          (Fields.lowerIdx2 m j)
      -
      ∑ m : CoordinateIdx (𝕜 := 𝕜) E,
        Connection.christoffelAlongInFrame cov
          (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) j m
        *
        coordComponentRSAt (I := I)
          (A x₀)
          (Fields.upperIdx1 k)
          (Fields.lowerIdx2 i m) := by
  classical
  have h := nablaRS_coordFrame_slots_of_smooth
    (I := I) cov X A x₀ (Fields.upperIdx1 k) (Fields.lowerIdx2 i j)
  rw [h]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fields.upperIdx1_apply,
    Fields.lowerIdx2_zero, Fields.lowerIdx2_one, Fields.Function_update_upperIdx1,
    Fields.Function_update_lowerIdx2_zero, Fields.Function_update_lowerIdx2_one]
  abel

end DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS

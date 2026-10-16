import DifferentialGeometry.Geometry.Coordinates.NablaComponents.Tensor0S
import DifferentialGeometry.Geometry.Coordinates.Connection.Christoffel
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.Tensor0S

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor.Coordinates

open Bundle Set DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open scoped BigOperators Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]


omit [CompleteSpace E] [I.Boundaryless] in
theorem nabla0SFun_eval_coordFrame {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (α : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x₀ : M) (I0 : Fin s → CoordinateIdx (𝕜 := Real) E) :
    (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov X α x₀)
        (fun a => coordinateFrameAt (I := I) x₀ (I0 a) x₀) =
      coordDeriv0SAt (I := I) (fun x => X x) x₀ (fun x => α x) I0 -
        ∑ a : Fin s, ∑ k : CoordinateIdx (𝕜 := Real) E,
          christoffelAlongInFrame cov (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x₀ (X x₀) (I0 a) k *
            coordComponent0SAt (I := I) (α x₀) (Function.update I0 a k) := by
  simpa only [coordComponent0SAt_apply, coordinateFrameAt_toBasis_apply] using
    nabla0S_coordFrame_slots_of_smooth (I := I) cov X α x₀ I0

end DifferentialGeometry.Tensor.Coordinates

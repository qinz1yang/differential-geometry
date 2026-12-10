module

public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

def tensorQuadraticForm
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (v : TangentSpace I x) : Real :=
  A (fun _ : Fin 2 => v)

def tensorBilinearEval
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (v w : TangentSpace I x) : Real :=
  A (fun i : Fin 2 => if i = 0 then v else w)

end Quadratic

section ContinuousEvaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M]

noncomputable def tensor0SEvalCLM {s : ℕ} {x : M}
    (v : Fin s → TangentSpace I x) :
    Tensor0SSpace s I x →L[Real] Real :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ A v
    map_add' := by
      intro A B
      rfl
    map_smul' := by
      intro c A
      rfl }

noncomputable def tensor02EvalCLM {x : M} (v w : TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x →L[Real] Real :=
  tensor0SEvalCLM (I := I) (M := M) (fun i ↦ if i = 0 then v else w)

noncomputable def tensor02EvalSelfCLM {x : M} (v : TangentSpace I x) :
    StrongDual Real
      (Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :=
  tensor0SEvalCLM (I := I) (M := M) (fun _ ↦ v)

end ContinuousEvaluation

end DifferentialGeometry

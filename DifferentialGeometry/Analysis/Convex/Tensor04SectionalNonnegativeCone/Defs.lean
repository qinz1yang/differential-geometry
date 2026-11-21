module

public import DifferentialGeometry.Analysis.Convex.ProperConeFace
public import DifferentialGeometry.Geometry.TensorField.Functoriality.Pullback

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M]

def tensor04SectionalArgs {x : M} (v w : TangentSpace I x) :
    Fin 4 → TangentSpace I x :=
  fun i ↦ if i = 0 then v else if i = 1 then w else if i = 2 then w else v

def tensor04SectionalEval {x : M} (A : Tensor0SSpace 4 I x)
    (v w : TangentSpace I x) : Real :=
  A (tensor04SectionalArgs (I := I) v w)

noncomputable def tensor04SectionalEvalCLM {x : M}
    (v w : TangentSpace I x) : StrongDual Real (Tensor0SSpace 4 I x) :=
  {
    toFun := fun A ↦ tensor04SectionalEval (I := I) (M := M) A v w
    map_add' := by
      intro A B
      rfl
    map_smul' := by
      intro c A
      rfl
    cont := by
      exact (ContinuousMultilinearMap.apply Real
        (fun _ : Fin 4 ↦ TangentSpace I x) Real
        (tensor04SectionalArgs (I := I) v w)).continuous.comp
          (tensor0SSpaceFiberContinuousLinearEquiv
            (I := I) 4 x).continuous }

noncomputable def tensor04SectionalNonnegativeCone {x : M} :
    ProperCone Real (Tensor0SSpace 4 I x) :=
  ⨅ v : TangentSpace I x, ⨅ w : TangentSpace I x,
    (ProperCone.positive Real Real).comap
      (tensor04SectionalEvalCLM (I := I) (M := M) v w)

noncomputable def tensor04SectionalPullbackValue {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace 4 I y) : Tensor0SSpace 4 I x :=
  tensor0SPullbackCLE (I := I) (M := M) 4 e A

noncomputable def tensor04SectionalPullbackCLM {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    Tensor0SSpace 4 I y →L[Real] Tensor0SSpace 4 I x where
  toFun := tensor04SectionalPullbackValue (I := I) (M := M) e
  map_add' A B := by
    apply tensor0SSpace_ext 4 x
    intro v
    change (A + B) (fun i ↦ e (v i)) =
      A (fun i ↦ e (v i)) + B (fun i ↦ e (v i))
    rfl
  map_smul' c A := by
    apply tensor0SSpace_ext 4 x
    intro v
    change (c • A) (fun i ↦ e (v i)) = c • A (fun i ↦ e (v i))
    rfl
  cont := by
    change Continuous (fun A : Tensor0SSpace 4 I y =>
      tensor0SPullbackCLE (I := I) (M := M) 4 e A)
    exact (tensor0SPullbackCLE (I := I) (M := M) 4 e).continuous_toFun

noncomputable def tensor04SectionalPullbackCLE {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    Tensor0SSpace 4 I y ≃L[Real] Tensor0SSpace 4 I x where
  toFun := tensor04SectionalPullbackCLM (I := I) (M := M) e
  invFun := tensor04SectionalPullbackCLM (I := I) (M := M) e.symm
  left_inv A := by
    apply tensor0SSpace_ext 4 y
    intro v
    change A (fun i ↦ e (e.symm (v i))) = A v
    congr 1
    funext i
    simp
  right_inv A := by
    apply tensor0SSpace_ext 4 x
    intro v
    change A (fun i ↦ e.symm (e (v i))) = A v
    congr 1
    funext i
    simp
  map_add' A B := (tensor04SectionalPullbackCLM (I := I) (M := M) e).map_add A B
  map_smul' c A := (tensor04SectionalPullbackCLM (I := I) (M := M) e).map_smul c A
  continuous_toFun := (tensor04SectionalPullbackCLM (I := I) (M := M) e).continuous
  continuous_invFun := (tensor04SectionalPullbackCLM (I := I) (M := M) e.symm).continuous

end DifferentialGeometry

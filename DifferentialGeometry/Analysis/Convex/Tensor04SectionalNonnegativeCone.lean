module

public import DifferentialGeometry.Analysis.Convex.ProperConeFace
public import DifferentialGeometry.Geometry.TensorField.Functoriality.Pullback
public import DifferentialGeometry.Analysis.Convex.Tensor04SectionalNonnegativeCone.Defs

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

omit [FiniteDimensional Real E] in
@[simp]
theorem tensor04SectionalEvalCLM_apply {x : M}
    (v w : TangentSpace I x) (A : Tensor0SSpace 4 I x) :
    tensor04SectionalEvalCLM (I := I) (M := M) v w A =
      tensor04SectionalEval (I := I) (M := M) A v w :=
  rfl

omit [FiniteDimensional Real E] in
@[simp]
theorem mem_tensor04SectionalNonnegativeCone {x : M}
    {A : Tensor0SSpace 4 I x} :
    A ∈ tensor04SectionalNonnegativeCone (I := I) (M := M) ↔
      ∀ v w : TangentSpace I x,
        0 ≤ tensor04SectionalEval (I := I) (M := M) A v w := by
  simp [tensor04SectionalNonnegativeCone]

omit [FiniteDimensional Real E] in
theorem tensor04SectionalEvalCLM_isDualElement {x : M}
    (v w : TangentSpace I x) :
    ProperCone.IsDualElement
      (C := tensor04SectionalNonnegativeCone (I := I) (M := M))
      (tensor04SectionalEvalCLM (I := I) (M := M) v w) := by
  intro A hA
  exact (mem_tensor04SectionalNonnegativeCone.mp hA) v w

omit [FiniteDimensional Real E] in
theorem mem_tensor04SectionalNonnegative_dualZeroFace {x : M}
    {A : Tensor0SSpace 4 I x} {v w : TangentSpace I x} :
    A ∈ (tensor04SectionalNonnegativeCone (I := I) (M := M)).dualZeroFace
        (tensor04SectionalEvalCLM (I := I) (M := M) v w) ↔
      A ∈ tensor04SectionalNonnegativeCone (I := I) (M := M) ∧
        tensor04SectionalEval (I := I) (M := M) A v w = 0 := by
  simp [ProperCone.mem_dualZeroFace]

theorem tensor04SectionalEval_pullback {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace 4 I y) (v w : TangentSpace I x) :
    tensor04SectionalEval (I := I) (M := M)
        (tensor0SPullbackCLE (I := I) (M := M) 4 e A) v w =
      tensor04SectionalEval (I := I) (M := M) A (e v) (e w) := by
  unfold tensor04SectionalEval
  rw [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
  congr 1
  funext i
  fin_cases i <;> simp [tensor04SectionalArgs]

private theorem tensor04SectionalPullbackValue_apply {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace 4 I y) (v : Fin 4 → TangentSpace I x) :
    tensor04SectionalPullbackValue (I := I) (M := M) e A v =
      A (fun i ↦ e (v i)) := by
  unfold tensor04SectionalPullbackValue
  rw [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]

@[simp]
theorem tensor04SectionalPullbackCLE_apply {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace 4 I y) (v : Fin 4 → TangentSpace I x) :
    tensor04SectionalPullbackCLE (I := I) (M := M) e A v =
      A (fun i ↦ e (v i)) :=
  tensor04SectionalPullbackValue_apply (I := I) (M := M) e A v

theorem tensor04SectionalEval_normPullback {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace 4 I y) (v w : TangentSpace I x) :
    tensor04SectionalEval (I := I) (M := M)
        (tensor04SectionalPullbackCLE (I := I) (M := M) e A) v w =
      tensor04SectionalEval (I := I) (M := M) A (e v) (e w) := by
  unfold tensor04SectionalEval
  rw [tensor04SectionalPullbackCLE_apply]
  congr 1
  funext i
  fin_cases i <;> simp [tensor04SectionalArgs]

theorem tensor04SectionalNonnegativeCone_map_pullback {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    (tensor04SectionalNonnegativeCone (I := I) (M := M) :
      ProperCone Real (Tensor0SSpace 4 I y)).map
        (tensor04SectionalPullbackCLE (I := I) (M := M) e).toContinuousLinearMap =
      (tensor04SectionalNonnegativeCone (I := I) (M := M) :
        ProperCone Real (Tensor0SSpace 4 I x)) := by
  apply ProperCone.ext
  intro A
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  change tensor04SectionalPullbackCLE (I := I) (M := M) e.symm A ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M) ↔
    A ∈ tensor04SectionalNonnegativeCone (I := I) (M := M)
  constructor
  · intro hA
    apply mem_tensor04SectionalNonnegativeCone.mpr
    intro v w
    have h := mem_tensor04SectionalNonnegativeCone.mp hA (e v) (e w)
    rw [tensor04SectionalEval_normPullback] at h
    simpa using h
  · intro hA
    apply mem_tensor04SectionalNonnegativeCone.mpr
    intro v w
    rw [tensor04SectionalEval_normPullback]
    exact mem_tensor04SectionalNonnegativeCone.mp hA (e.symm v) (e.symm w)

theorem tensor04SectionalPullbackCLE_mem_sectionalNonnegativeCone_iff {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace 4 I y) :
    tensor04SectionalPullbackCLE (I := I) (M := M) e A ∈
        tensor04SectionalNonnegativeCone (I := I) (M := M) ↔
      A ∈ tensor04SectionalNonnegativeCone (I := I) (M := M) := by
  rw [← tensor04SectionalNonnegativeCone_map_pullback (I := I) (M := M) e]
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  simp

theorem tensor04SectionalNonnegative_dualZeroFace_map_pullback {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (v w : TangentSpace I x) :
    ((tensor04SectionalNonnegativeCone (I := I) (M := M) :
      ProperCone Real (Tensor0SSpace 4 I y)).dualZeroFace
        (tensor04SectionalEvalCLM (I := I) (M := M) (e v) (e w))).map
          (tensor04SectionalPullbackCLE (I := I) (M := M) e).toContinuousLinearMap =
      ((tensor04SectionalNonnegativeCone (I := I) (M := M) :
        ProperCone Real (Tensor0SSpace 4 I x)).dualZeroFace
          (tensor04SectionalEvalCLM (I := I) (M := M) v w)) := by
  rw [ProperCone.dualZeroFace_map_continuousLinearEquiv]
  rw [tensor04SectionalNonnegativeCone_map_pullback]
  congr 1
  apply ContinuousLinearMap.ext
  intro A
  change tensor04SectionalEval (I := I) (M := M)
      ((tensor04SectionalPullbackCLE (I := I) (M := M) e).symm A) (e v) (e w) =
    tensor04SectionalEval (I := I) (M := M) A v w
  change tensor04SectionalEval (I := I) (M := M)
      (tensor04SectionalPullbackCLE (I := I) (M := M) e.symm A) (e v) (e w) = _
  rw [tensor04SectionalEval_normPullback]
  simp

end DifferentialGeometry

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace DifferentialGeometry
namespace Geometry
namespace Operator

def symmBilinSubmodule (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Submodule ℝ (V →L[ℝ] V →L[ℝ] ℝ) where
  carrier := {B | ∀ v w, B v w = B w v}
  zero_mem' := by
    intro v w
    simp
  add_mem' := by
    intro B C hB hC v w
    simp [hB v w, hC v w]
  smul_mem' := by
    intro a B hB v w
    simp [hB v w]

abbrev SymmetricBilinForm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ↥(symmBilinSubmodule V)


noncomputable def continuousBilinFormToBilin (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun v w => B v w)
    (fun v₁ v₂ w => by simp)
    (fun c v w => by simp)
    (fun v w₁ w₂ => by simp)
    (fun c v w => by simp)

noncomputable def symmRaiseEndoOfForm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : (continuousBilinFormToBilin V B).Nondegenerate)
    (T : SymmetricBilinForm V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.BilinForm.toDual (continuousBilinFormToBilin V B) hB).symm.toLinearMap.comp
      (continuousBilinFormToBilin V T.1))

theorem symmRaiseEndoOfForm_inner {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : (continuousBilinFormToBilin V B).Nondegenerate)
    (T : SymmetricBilinForm V) (v w : V) :
    B (symmRaiseEndoOfForm B hB T v) w = T.1 v w := by
  let b := continuousBilinFormToBilin V B
  change B ((LinearMap.toContinuousLinearMap
    ((LinearMap.BilinForm.toDual b hB).symm.toLinearMap.comp
      (continuousBilinFormToBilin V T.1))) v) w = T.1 v w
  rw [LinearMap.coe_toContinuousLinearMap']
  exact LinearMap.BilinForm.apply_toDual_symm_apply (B := b) (hB := hB)
    (f := continuousBilinFormToBilin V T.1 v) (v := w)

theorem symmRaiseEndoOfForm_add {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : (continuousBilinFormToBilin V B).Nondegenerate)
    (T U : SymmetricBilinForm V) :
    symmRaiseEndoOfForm B hB (T + U) =
      symmRaiseEndoOfForm B hB T + symmRaiseEndoOfForm B hB U := by
  apply ContinuousLinearMap.ext
  intro v
  apply (LinearMap.BilinForm.toDual (continuousBilinFormToBilin V B) hB).injective
  ext w
  rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def,
    add_apply, map_add]
  change B ((symmRaiseEndoOfForm B hB (T + U)) v) w =
    B ((symmRaiseEndoOfForm B hB T) v) w + B ((symmRaiseEndoOfForm B hB U) v) w
  rw [symmRaiseEndoOfForm_inner, symmRaiseEndoOfForm_inner,
    symmRaiseEndoOfForm_inner]
  rfl

theorem symmRaiseEndoOfForm_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : (continuousBilinFormToBilin V B).Nondegenerate)
    (a : ℝ) (T : SymmetricBilinForm V) :
    symmRaiseEndoOfForm B hB (a • T) =
      a • symmRaiseEndoOfForm B hB T := by
  apply ContinuousLinearMap.ext
  intro v
  apply (LinearMap.BilinForm.toDual (continuousBilinFormToBilin V B) hB).injective
  ext w
  rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def,
    smul_apply, map_smul]
  change B ((symmRaiseEndoOfForm B hB (a • T)) v) w =
    a * B ((symmRaiseEndoOfForm B hB T) v) w
  rw [symmRaiseEndoOfForm_inner, symmRaiseEndoOfForm_inner]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

protected noncomputable def symmRaiseEndo :
    SymmetricBilinForm V ≃ₗ[ℝ] selfAdjoint (V →L[ℝ] V) where
  toFun T :=
    ⟨InnerProductSpace.continuousLinearMapOfBilin T.1, by
      change IsSelfAdjoint (InnerProductSpace.continuousLinearMapOfBilin T.1)
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro v w
      calc
        inner ℝ (InnerProductSpace.continuousLinearMapOfBilin T.1 v) (w) =
            T.1 v w := InnerProductSpace.continuousLinearMapOfBilin_apply T.1 v w
        _ = T.1 w v := T.2 v w
        _ = inner ℝ (InnerProductSpace.continuousLinearMapOfBilin T.1 w) (v) :=
          (InnerProductSpace.continuousLinearMapOfBilin_apply T.1 w v).symm
        _ = inner ℝ (v) (InnerProductSpace.continuousLinearMapOfBilin T.1 w) :=
          real_inner_comm _ _⟩
  invFun A :=
    ⟨(innerSL ℝ).comp A.1, by
      intro v w
      change inner ℝ (A.1 v) (w) = inner ℝ (A.1 w) (v)
      calc
        inner ℝ (A.1 v) (w) = inner ℝ (v) (A.1 w) := A.2.isSymmetric v w
        _ = inner ℝ (A.1 w) (v) := real_inner_comm _ _⟩
  left_inv T := by
    apply Subtype.ext
    ext v w
    exact InnerProductSpace.continuousLinearMapOfBilin_apply T.1 v w
  right_inv A := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℝ
    intro w
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ v w
  map_add' T U := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℝ
    intro w
    simp [InnerProductSpace.continuousLinearMapOfBilin_apply, inner_add_left]
  map_smul' a T := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℝ
    intro w
    simp [InnerProductSpace.continuousLinearMapOfBilin_apply, inner_smul_left]

@[simp] protected theorem symmRaiseEndo_inner (T : SymmetricBilinForm V) (v w : V) :
    inner ℝ ((Operator.symmRaiseEndo T).1 v) (w) = T.1 v w :=
  InnerProductSpace.continuousLinearMapOfBilin_apply T.1 v w

@[simp] protected theorem symmRaiseEndo_symm_apply (A : selfAdjoint (V →L[ℝ] V)) (v w : V) :
    (Operator.symmRaiseEndo.symm A).1 v w = inner ℝ (A.1 v) w := rfl

end Operator
end Geometry
end DifferentialGeometry

end

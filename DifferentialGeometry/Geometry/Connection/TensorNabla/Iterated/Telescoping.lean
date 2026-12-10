module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TotalNabla0S
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

noncomputable def covariantDerivativeStep
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (s : ℕ)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1) :=
  TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    s cov A (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      s cov hcov A)

noncomputable def iteratedCovariantDerivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (r : ℕ)
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r) :
    (N : ℕ) → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (r + N)
  | 0 => T
  | N + 1 => covariantDerivativeStep cov hcov (r + N)
      (iteratedCovariantDerivative cov hcov r T N)

omit [CompleteSpace E] in
@[simp] theorem covariantDerivativeStep_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (s : ℕ)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    covariantDerivativeStep cov hcov s A x =
      TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        s cov A x :=
  TensorNabla.Iterated.totalNabla0S_apply (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    s cov A _ x

omit [CompleteSpace E] in
@[simp] theorem iteratedCovariantDerivative_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (r : ℕ)
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r) :
    iteratedCovariantDerivative cov hcov r T 0 = T := rfl

omit [CompleteSpace E] in
theorem iteratedCovariantDerivative_succ
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (r : ℕ)
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r) (N : ℕ) :
    iteratedCovariantDerivative cov hcov r T (N + 1) =
      covariantDerivativeStep cov hcov (r + N)
        (iteratedCovariantDerivative cov hcov r T N) := rfl

omit [CompleteSpace E] in
theorem covariantDerivativeStep_add
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (s : ℕ)
    (A B : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    covariantDerivativeStep cov hcov s (A + B) =
      covariantDerivativeStep cov hcov s A + covariantDerivativeStep cov hcov s B := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [covariantDerivativeStep_apply, ContMDiffSection.coe_add, Pi.add_apply,
    covariantDerivativeStep_apply, covariantDerivativeStep_apply,
    TensorNabla.Iterated.totalNabla0SFun_add]

noncomputable def covariantDerivativeDifference
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov'
      (∞ : WithTop ℕ∞))
    (s : ℕ)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1) :=
  covariantDerivativeStep cov hcov s A - covariantDerivativeStep cov' hcov' s A

noncomputable def telescopingTerm
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov'
      (∞ : WithTop ℕ∞))
    (r : ℕ)
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r) :
    (N : ℕ) → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (r + N)
  | 0 => 0
  | N + 1 =>
      covariantDerivativeStep cov hcov (r + N)
          (telescopingTerm cov cov' hcov hcov' r T N) +
        covariantDerivativeDifference cov cov' hcov hcov' (r + N)
          (iteratedCovariantDerivative cov' hcov' r T N)

omit [CompleteSpace E] in
@[simp] theorem telescopingTerm_zero
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov'
      (∞ : WithTop ℕ∞))
    (r : ℕ)
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r) :
    telescopingTerm cov cov' hcov hcov' r T 0 = 0 := rfl

omit [CompleteSpace E] in
theorem iteratedCovariantDerivative_eq_add_telescoping
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov'
      (∞ : WithTop ℕ∞))
    (r : ℕ)
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r) (N : ℕ) :
    iteratedCovariantDerivative cov hcov r T N =
      iteratedCovariantDerivative cov' hcov' r T N +
        telescopingTerm cov cov' hcov hcov' r T N := by
  induction N with
  | zero => simp [telescopingTerm_zero]
  | succ N ih =>
      rw [iteratedCovariantDerivative_succ, ih, covariantDerivativeStep_add,
        iteratedCovariantDerivative_succ (cov := cov')]
      simp only [telescopingTerm, covariantDerivativeDifference]
      abel

omit [CompleteSpace E] in
theorem totalNabla0S_add {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A B : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (hA : TensorNabla.Iterated.TotalNabla0SRegular (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      s cov A)
    (hB : TensorNabla.Iterated.TotalNabla0SRegular (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      s cov B)
    (hAB : TensorNabla.Iterated.TotalNabla0SRegular (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      s cov (A + B)) :
    TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s cov (A + B) hAB =
      TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s cov A hA +
        TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s cov B hB := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [TensorNabla.Iterated.totalNabla0S_apply, ContMDiffSection.coe_add, Pi.add_apply,
    TensorNabla.Iterated.totalNabla0S_apply, TensorNabla.Iterated.totalNabla0S_apply, TensorNabla.Iterated.totalNabla0SFun_add]

end Connection
end Geometry
end DifferentialGeometry

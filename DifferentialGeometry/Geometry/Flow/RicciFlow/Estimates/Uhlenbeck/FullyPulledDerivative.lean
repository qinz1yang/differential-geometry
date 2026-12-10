module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.Isometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M]

noncomputable def uhlenbeckPulledTensor0SAt
    {s : Nat} {x : M}
    (U : TangentSpace I x →L[Real] TangentSpace I x)
    (A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I x) : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I x :=
  A.compContinuousLinearMap (fun _ : Fin s ↦ U)

noncomputable def uhlenbeckPulledCovariantDerivativeAt
    {s : Nat}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (U : TangentSpace I x →L[Real] TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (s + 1) I x :=
  uhlenbeckPulledTensor0SAt (I := I) U
    (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov A x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem uhlenbeckPulledCovariantDerivativeAt_eq_realized
    {s : Nat}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (DA : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (hDA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s cov A DA)
    (x : M) (U : TangentSpace I x →L[Real] TangentSpace I x)
    (slots : Fin (s + 1) → TangentSpace I x) :
    uhlenbeckPulledCovariantDerivativeAt (I := I) cov A x U slots =
      DA x (fun i => U (slots i)) := by
  classical
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨smoothExtensionTangent (I := I) x (U (slots 0)),
      smoothExtensionTangent_contMDiff (I := I) x (U (slots 0))⟩
  let rest : Fin s → TangentSpace I x :=
    fun i => U (slots i.succ)
  have hX : X x = U (slots 0) := by
    simp [X]
  have hcons :
      (Fin.cons (X x) rest : Fin (s + 1) → TangentSpace I x) =
        (fun i => U (slots i)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [hX]
    | succ j => rfl
  have hreal := hDA X x rest
  have htotal := totalNabla0SFun_apply_section
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    s cov X A x rest
  rw [show uhlenbeckPulledCovariantDerivativeAt (I := I) cov A x U slots = totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov A x (fun i => U (slots i)) from ContinuousMultilinearMap.compContinuousLinearMap_apply _ (fun _ => U) slots]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov A x (fun i => U (slots i)) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov A x (Fin.cons (X x) rest) := by rw [hcons]
    _ = DifferentialGeometry.Geometry.Connection.TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov X A x rest := htotal
    _ = DA x (Fin.cons (X x) rest) := hreal.symm
    _ = DA x (fun i => U (slots i)) := by rw [hcons]

noncomputable def uhlenbeckPulledNablaKRm04At
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Idx : Type*} [Fintype Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx) (t : Real) (x : M) (k : Nat) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + k) I x :=
  uhlenbeckPulledTensor0SAt (I := I)
    (uhlenbeckEndomorphismAt (basisAt x) iota t)
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x)

omit [SigmaCompactSpace M] in
theorem uhlenbeckPulledNablaKRm04At_succ
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Idx : Type*} [Fintype Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx) (t : Real) (x : M) (k : Nat) :
    uhlenbeckPulledNablaKRm04At (I := I) S basisAt iota t x (k + 1) =
      uhlenbeckPulledCovariantDerivativeAt (I := I)
        (S.connection t) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k) x
        (uhlenbeckEndomorphismAt (basisAt x) iota t) := by
  simp only [uhlenbeckPulledNablaKRm04At,
    uhlenbeckPulledCovariantDerivativeAt, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_succ]
  rfl

end DifferentialGeometry.RicciFlow

module

public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import DifferentialGeometry.Geometry.Connection.TensorNabla.InducedConnection

public section

namespace DifferentialGeometry.Geometry.Connection.TensorNabla.Model


noncomputable section

open _root_.Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Geometry.TensorField Function
open scoped Manifold Topology _root_.Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ⊤) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

section ModelCovariantDerivative

theorem contDiffWithinAt_covariantDeriv_tensor0SModelWithin (s : ℕ)
    {m n' : WithTop ℕ∞} {X : E → E} {ΓX : E → E →L[𝕜] E}
    {α : E → Tensor0SModel (𝕜 := 𝕜) (E := E) s}
    {u : Set E} {x : E}
    (hα : ContDiffWithinAt 𝕜 n' α u x)
    (hX : ContDiffWithinAt 𝕜 m X u x)
    (hΓ : ContDiffWithinAt 𝕜 m ΓX u x)
    (hu : UniqueDiffOn 𝕜 u) (hmn : m + 1 ≤ n') (hx : x ∈ u) :
    ContDiffWithinAt 𝕜 m
      (fun y => covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E)
        s X ΓX α u y) u x := by
  have hprincipal :
      ContDiffWithinAt 𝕜 m
        (fun y => fderivWithin 𝕜 α u y (X y)) u x :=
    hα.fderivWithin_right_apply hX hu hmn hx
  have hα_m : ContDiffWithinAt 𝕜 m α u x :=
    hα.of_le (le_trans le_self_add hmn)
  have hCorrectionOp :
      ContDiffWithinAt 𝕜 m
        (fun y => LieDerivative.lieDerivCorrectionL (𝕜 := 𝕜) (E := E) s (ΓX y)) u x := by
    let h := hΓ.continuousLinearMap_comp
      (LieDerivative.lieDerivCorrectionOpL (𝕜 := 𝕜) (E := E) s)
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦
        (LieDerivative.lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := s) (ΓX y)).symm)
      (LieDerivative.lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := s) (ΓX x)).symm
  have hCorrection :
      ContDiffWithinAt 𝕜 m
        (fun y => LieDerivative.lieDerivCorrection (𝕜 := 𝕜) (E := E) s (ΓX y) (α y)) u x := by
    simpa [LieDerivative.lieDerivCorrectionL] using hCorrectionOp.clm_apply hα_m
  simpa [covariantDerivTensor0SModelWithin, covariantDerivTensor0SModelAt] using
    hprincipal.sub hCorrection

theorem contDiffWithinAt_covariantDeriv_tensorRSModelWithin (r s : ℕ)
    {m n' : WithTop ℕ∞} {X : E → E} {ΓX : E → E →L[𝕜] E}
    {T : E → TensorRSModel r s 𝕜 E}
    {u : Set E} {x : E}
    (hT : ContDiffWithinAt 𝕜 n' T u x)
    (hX : ContDiffWithinAt 𝕜 m X u x)
    (hΓ : ContDiffWithinAt 𝕜 m ΓX u x)
    (hu : UniqueDiffOn 𝕜 u) (hmn : m + 1 ≤ n') (hx : x ∈ u) :
    ContDiffWithinAt 𝕜 m
      (fun y => covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E)
        r s X ΓX T u y) u x := by
  have hprincipal :
      ContDiffWithinAt 𝕜 m
        (fun y => fderivWithin 𝕜 T u y (X y)) u x :=
    hT.fderivWithin_right_apply hX hu hmn hx
  have hT_m : ContDiffWithinAt 𝕜 m T u x :=
    hT.of_le (le_trans le_self_add hmn)
  have hCorrectionS :
      ContDiffWithinAt 𝕜 m
        (fun y => LieDerivative.lieDerivCorrectionL (𝕜 := 𝕜) (E := E) s (ΓX y)) u x := by
    let h := hΓ.continuousLinearMap_comp
      (LieDerivative.lieDerivCorrectionOpL (𝕜 := 𝕜) (E := E) s)
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦
        (LieDerivative.lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := s) (ΓX y)).symm)
      (LieDerivative.lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := s) (ΓX x)).symm
  have hCorrectionR :
      ContDiffWithinAt 𝕜 m
        (fun y => LieDerivative.lieDerivCorrectionL (𝕜 := 𝕜) (E := E) r (ΓX y)) u x := by
    let h := hΓ.continuousLinearMap_comp
      (LieDerivative.lieDerivCorrectionOpL (𝕜 := 𝕜) (E := E) r)
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦
        (LieDerivative.lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := r) (ΓX y)).symm)
      (LieDerivative.lieDeriv_correctionOpL_apply (𝕜 := 𝕜) (E := E) (s := r) (ΓX x)).symm
  have hOut :
      ContDiffWithinAt 𝕜 m
        (fun y => (LieDerivative.lieDerivCorrectionL (𝕜 := 𝕜) (E := E) s (ΓX y)).comp (T y)) u x :=
    hCorrectionS.clm_comp hT_m
  have hIn :
      ContDiffWithinAt 𝕜 m
        (fun y => (T y).comp (LieDerivative.lieDerivCorrectionL (𝕜 := 𝕜) (E := E) r (ΓX y))) u x :=
    hT_m.clm_comp hCorrectionR
  simpa [covariantDerivTensorRSModelWithin, covariantDerivTensorRSModelAt] using
    (hprincipal.sub hOut).add hIn

end ModelCovariantDerivative

end


end DifferentialGeometry.Geometry.Connection.TensorNabla.Model

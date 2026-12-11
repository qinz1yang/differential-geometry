module

public import DifferentialGeometry.Analysis.Calculus.CovariantDerivative.OperatorApplication
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion

open DifferentialGeometry.Geometry.TensorField.SlotSubstitution

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

private local instance slotIterTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedAddCommGroup r s

private local instance slotIterTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedSpace r s

private local instance slotIterTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology r s

private local instance slotIterTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleFiber r s

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem slotExtIter_apply (g : SmoothRiemannianMetric I M) (s w : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (x : M) (A : Tensor0SSpace ((s + 1) + w) I x) :
    (show Tensor0SSpace ((s + 1) + w) I x →L[ℝ]
        Tensor0SSpace ((s + 1) + w) I x from
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) w
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)).toSection x) A =
      slotInsertEndoFib (I := I) (M := M) ((s + 1) + w) ⟨w, by omega⟩ x (Λ x) A := by
  induction w with
  | zero =>
      rfl
  | succ w ih =>
      change OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) ((s + 1) + w) ((s + 1) + w) x
          (show Tensor0SSpace ((s + 1) + w) I x →L[ℝ]
              Tensor0SSpace ((s + 1) + w) I x from
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) w
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)).toSection x) A = _
      change _ =
        (slotInsertEndoFib (I := I) (M := M) (((s + 1) + w) + 1)
          (⟨w, by omega⟩ : Fin ((s + 1) + w)).succ x (Λ x)) A
      rw [slotInsertEndoFib_succ (I := I) (M := M) ((s + 1) + w)
        ⟨w, by omega⟩ x (Λ x)]
      apply Tensor0SSpace.toModel_injective
      refine ContinuousMultilinearMap.ext (fun m => ?_)
      rw [show m = Fin.cons (m 0) (Matrix.vecTail m) from (Fin.cons_self_tail m).symm]
      rw [OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) ((s + 1) + w) ((s + 1) + w),
        OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) ((s + 1) + w) ((s + 1) + w)]
      rw [ih]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem app_slotExt_apply (g : SmoothRiemannianMetric I M) (s w : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (W : SmoothCcTensor g 0 ((s + 1) + w)) (x : M) (d : Tensor0SSpace 0 I x) :
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 ((s + 1) + w) ((s + 1) + w)
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) w
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g s Λ)) W).toSection x d =
      slotInsertEndoFib (I := I) (M := M) ((s + 1) + w) ⟨w, by omega⟩ x (Λ x)
        (W.toSection x d) := by
  rw [OperatorField.operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply]
  exact slotExtIter_apply (I := I) (M := M) g s w Λ x (W.toSection x d)

end Spectral
end Analysis
end DifferentialGeometry

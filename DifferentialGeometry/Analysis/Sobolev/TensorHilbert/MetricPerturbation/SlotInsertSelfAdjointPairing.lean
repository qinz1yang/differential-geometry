module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotPairing
public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent tensorInnerPointwise_eq_sum_componentS_mul)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert


open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem tensorL2Inner_operatorFieldApplication_slotInsertEndoCc_self_adjoint
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (hadj : ∀ (x : M) (a b : TangentSpace I x),
      g₀.inner x (Λ x a) b = g₀.inner x a (Λ x b))
    (A B : SmoothCcTensor g₀ 0 (s + 1)) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + 1)
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 1) (s + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ) A).toFun
        B.toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + 1)
        A.toFun
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 1) (s + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ) B).toFun := by
  classical
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only []
  obtain ⟨e, bse, hbse, horth⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.exists_orthoFrame_basis_E (I := I) (M := M) g₀ x
  have hslotA :
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 1) (s + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ) A).toFun x =
        TensorRSSpace.toModel
          (show TensorRSSpace 0 (s + 1) I x from
            TensorRSSpace.ofCLM ((SlotSubstitution.slotInsertEndoFib (s + 1) 0 x (Λ x)).comp
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
                A.toSection x))) := rfl
  have hslotB :
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 1) (s + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ) B).toFun x =
        TensorRSSpace.toModel
          (show TensorRSSpace 0 (s + 1) I x from
            TensorRSSpace.ofCLM ((SlotSubstitution.slotInsertEndoFib (s + 1) 0 x (Λ x)).comp
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
                B.toSection x))) := rfl
  rw [hslotA, hslotB, SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply]
  exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.tensorInnerPointwise_slotΛ_self_adjoint (I := I) (M := M) g₀ s x (Λ x)
    (hadj x) (A.toSection x) (B.toSection x) e bse hbse horth

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert

end

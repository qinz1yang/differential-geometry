module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.FrameContraction
public import DifferentialGeometry.Geometry.Operator.Extensionality
public import DifferentialGeometry.Geometry.Operator.Curvature.RiemannCoefficientDifference
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.MultilinearIdentities
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.CoefficientFields

public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem eq_metricDifferenceCcTensor_of_inner_eq_add_symm (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ P x v w = smoothCcTensorBilinForm (I := I) g₀ P x w v) :
    P = metricDifferenceCcTensor (I := I) (M := M) g₀ g₁ := by
  have hsymm : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P = P :=
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g₀ P hPsymm
  have hmd : metricDifferenceCcTensor (I := I) (M := M) g₀ g₁ =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P := by
    refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
    refine ContinuousMultilinearMap.ext (fun m => ?_)
    rw [show metricDifferenceCcTensor (I := I) (M := M) g₀ g₁ =
        metricCcTensor (I := I) (M := M) g₀ g₁ - metricCcTensor (I := I) (M := M) g₀ g₀
        from rfl]
    rw [Tensor.CovGrad.unitModel_sub (I := I) (M := M) g₀ 2
      (metricCcTensor (I := I) (M := M) g₀ g₁) (metricCcTensor (I := I) (M := M) g₀ g₀) x]
    rw [sub_apply]
    rw [TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.metricCcTensor_unitModel_apply (I := I) (M := M) g₀ g₁ x m,
      TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.metricCcTensor_unitModel_apply (I := I) (M := M) g₀ g₀ x m]
    rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) x m =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) x ![m 0, m 1]
          from by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl]
    rw [CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) x (m 0) (m 1)]
    rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P x (m 0) (m 1)]
    rw [htie x (m 0) (m 1)]
    ring
  rw [hmd, hsymm]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem eq_of_operatorFieldApply_eq (g₀ : SmoothRiemannianMetric I M)
    (C D : SmoothCcTensor g₀ 2 2)
    (h : ∀ W : SmoothCcTensor g₀ 0 2,
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 C W = OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
        D W) : C = D :=
  DifferentialGeometry.Geometry.Operator.operatorFieldApply_ext (g := g₀) h

omit [SigmaCompactSpace M] in
theorem halfRiemannBackgroundDifference_eq_residualFieldSum_add_kernelContraction
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ P x v w = smoothCcTensorBilinForm (I := I) g₀ P x w v) :
    (1 / 2 : ℝ) • (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
        - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) =
      ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁
        + backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁
        + decompositionKernelContractionField (I := I) (M := M) g₀ g₁
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P)
            (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
            (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 := by
  classical
  have hP := eq_metricDifferenceCcTensor_of_inner_eq_add_symm (I := I) (M := M) g₀ g₁ P htie hPsymm
  rw [hP]
  refine eq_of_operatorFieldApply_eq (I := I) (M := M) g₀ _ _ (fun W => ?_)
  have hprim :=
    DifferentialGeometry.Geometry.Operator.Curvature.riemannCoefficientDifference_eq_algebraic_add_curvatureAction_hessian
      (I := I) (M := M) g₀ g₁ P htie hPsymm W
  rw [hP] at hprim
  simp only [DifferentialGeometry.Geometry.Operator.Curvature.riemannCoefficient,
    DifferentialGeometry.Geometry.Operator.Curvature.algebraicCoefficient,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureKernel] at hprim
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_smul_left (I := I) (M := M) g₀ 2 2, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left (I := I) (M := M) g₀ 2 2]
  rw [hprim]
  rw [show (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
        (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
          - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)
        (ccInputSlotSwapField (I := I) (M := M) g₀)
      + (1 / 2 : ℝ) •
          ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
            (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁)
      - ricciContractionRemainderField (I := I) (M := M) g₀ g₁
          (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁)) =
      backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁ from rfl]
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_left (I := I) (M := M) g₀ 2 2
    (ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁)
    (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁) W]
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_left (I := I) (M := M) g₀ 2 2
    (ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁
      + backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁)
    (decompositionKernelContractionField (I := I) (M := M) g₀ g₁
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
        (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))
      (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1) W]
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_left (I := I) (M := M) g₀ 2 2
    (ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁)
    (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁) W]
  rw [operatorFieldApplication_decompositionKernelContractionField (I := I) (M := M) g₀ g₁
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
      (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))
    (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 W]

omit [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder0RiemannHalfBackgroundDiffCombInputSymm_eq_residualFieldSum
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ P x v w = smoothCcTensorBilinForm (I := I) g₀ P x w v) :
    ccInputSlotSymm (I := I) (M := M) g₀
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
              - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)) =
      ccInputSlotSymm (I := I) (M := M) g₀
          (ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁)
        + ccInputSlotSymm (I := I) (M := M) g₀
            (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁)
        + ccInputSlotSymm (I := I) (M := M) g₀
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
        + ccInputSlotSymm (I := I) (M := M) g₀
            (decompositionKernelContractionField (I := I) (M := M) g₀ g₁
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P)
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1) := by
  rw [halfRiemannBackgroundDifference_eq_residualFieldSum_add_kernelContraction
    (I := I) (M := M) g₀ g₁ P htie hPsymm]
  rw [ccInputSlotSymm_add (I := I) (M := M) g₀, ccInputSlotSymm_add (I := I) (M := M) g₀,
    ccInputSlotSymm_add (I := I) (M := M) g₀]
  abel

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricCcTensor_apply (g₀ g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) g₀ (metricCcTensor (I := I) (M := M) g₀ g) x v w =
      g.inner x v w := by
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology
    (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  have hround : DifferentialGeometry.Geometry.TensorField.Mixed.ccTensorMultilinear (I := I) g₀ (metricCcTensor (I := I) (M := M) g₀ g) x =
      metricCcTensorFib (I := I) g x := by
    unfold DifferentialGeometry.Geometry.TensorField.Mixed.ccTensorMultilinear metricCcTensor
    unfold MixedSection.toMultilinearSection MixedSection.fromMultilinearSection
    change
      (MixedSection.eval₀ (𝕜 := ℝ) (F := E)
        (E := (TangentSpace I : M → Type _)) x).smulRight
          (metricCcTensorFib (I := I) g x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) 1) =
        metricCcTensorFib (I := I) g x
    rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
      ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rw [ccTensorBilin_apply]
  unfold ccTensorModel
  rw [hround]
  rfl




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient

end

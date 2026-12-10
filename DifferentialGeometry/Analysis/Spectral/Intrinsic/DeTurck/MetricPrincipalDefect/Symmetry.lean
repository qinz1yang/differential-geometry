module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Defs
public import DifferentialGeometry.Geometry.Curvature.HessianContraction

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel (unitModel unitTensor)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (smoothCcTensor_ext_of_unitModel)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition (traceHessianCoeff)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (ricciDeTurckPrincipalCoefficient)
open DifferentialGeometry.Geometry.Operator.Curvature (gradSlot_sub_eq_curv)
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace (cometricLmodel)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem metricPrincipalDefect_symm_zero
    (g₀ g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (hWsymm : ∀ (x : M) (u₀ u₁ u₂ u₃ : E),
      unitModel (I := I) (M := M) g₀ 4 W x ![u₀, u₁, u₂, u₃] =
        unitModel (I := I) (M := M) g₀ 4 W x ![u₁, u₀, u₂, u₃]) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g
          - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient
              (I := I) (M := M) g₀ g) W = 0 := by
  classical
  apply smoothCcTensor_ext_of_unitModel
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_zero, zero_apply]
  rw [deTurckMetricPrincipalDefectTotal, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_add_left]
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_sub, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_sub, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add,
    sub_apply, sub_apply, add_apply, add_apply]
  have hLie :=
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderPrincipalCoeff_operatorFieldApplication_eq
      (I := I) g₀ g W x v
  have hTHraw :=
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff_apply_eq
      (I := I) (M := M) g₀ g W x v
  have hRACraw :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient_operatorFieldApplication_eq_combinedTrace
      (I := I) (M := M) g₀ g W x v
  have hPure :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient_operatorFieldApplication_eq_roughLaplacian
      (I := I) (M := M) g₀ g W x v
  have hTH : unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (traceHessianCoeff (I := I) (M := M) g₀ g) W) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 W x
          ![v 0, v 1,
            cometricLmodel (I := I) g x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (Module.finBasis ℝ E) k] := by
    rw [hTHraw]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg (fun t : Fin 4 → E => unitModel (I := I) (M := M) g₀ 4 W x t)
      (by funext i; fin_cases i <;> rfl)
  have hRAC : unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g) W) x v =
      (1 / 2 : ℝ) *
        ((∑ k : Fin (Module.finrank ℝ E),
            unitModel (I := I) (M := M) g₀ 4 W x
              ![cometricLmodel (I := I) g x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)),
                v 0, v 1, (Module.finBasis ℝ E) k]
          + ∑ k : Fin (Module.finrank ℝ E),
              unitModel (I := I) (M := M) g₀ 4 W x
                ![cometricLmodel (I := I) g x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)),
                  v 1, v 0, (Module.finBasis ℝ E) k])
        - ∑ k : Fin (Module.finrank ℝ E),
            unitModel (I := I) (M := M) g₀ 4 W x
              (Fin.cons (cometricLmodel (I := I) g x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                (Fin.cons ((Module.finBasis ℝ E) k) v))) := by
    rw [hRACraw, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    refine congrArg (fun t : ℝ => (1 / 2 : ℝ) * t) ?_
    refine congrArg₂ (fun a b : ℝ => a - b) (congrArg₂ (fun a b : ℝ => a + b) ?_ ?_) rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (fun t : Fin 4 → E => unitModel (I := I) (M := M) g₀ 4 W x t)
        (by funext i; fin_cases i <;> rfl)
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (fun t : Fin 4 → E => unitModel (I := I) (M := M) g₀ 4 W x t)
        (by funext i; fin_cases i <;> rfl)
  rw [hLie, hTH, hRAC, hPure]
  have hswapA : ∑ k : Fin (Module.finrank ℝ E),
      unitModel (I := I) (M := M) g₀ 4 W x
        ![v 0,
          cometricLmodel (I := I) g x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)),
          v 1, (Module.finBasis ℝ E) k] =
      ∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 W x
          ![cometricLmodel (I := I) g x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            v 0, v 1, (Module.finBasis ℝ E) k] :=
    Finset.sum_congr rfl fun k _ => hWsymm x (v 0)
      (cometricLmodel (I := I) g x
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k)))
      (v 1) ((Module.finBasis ℝ E) k)
  have hswapB : ∑ k : Fin (Module.finrank ℝ E),
      unitModel (I := I) (M := M) g₀ 4 W x
        ![v 1,
          cometricLmodel (I := I) g x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)),
          v 0, (Module.finBasis ℝ E) k] =
      ∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 W x
          ![cometricLmodel (I := I) g x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            v 1, v 0, (Module.finBasis ℝ E) k] :=
    Finset.sum_congr rfl fun k _ => hWsymm x (v 1)
      (cometricLmodel (I := I) g x
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k)))
      (v 0) ((Module.finBasis ℝ E) k)
  rw [hswapA, hswapB]
  ring

noncomputable def gradSwapCurvCoeff (g₀ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 4 :=
  DifferentialGeometry.Geometry.Operator.Curvature.gradSlotCurvCoeff
    (I := I) (M := M) g₀

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem gradSwapCurv_apply (g₀ : SmoothRiemannianMetric I M) (x : M) :
    (gradSwapCurvCoeff (I := I) (M := M) g₀).toSection x =
      (show TensorRSSpace 2 4 I x from
        TensorRSSpace.ofCLM
          (DifferentialGeometry.Geometry.Curvature.slotFreeCurvOpFib
            (I := I) (M := M) g₀ 2 x)) :=
  DifferentialGeometry.Geometry.Operator.Curvature.gradSlotCurv_apply
    (I := I) (M := M) g₀ x

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradSwapCurv_spec (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) :
    CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S
        - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I)
            g₀ (Equiv.swap (0 : Fin 4) 1) (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4 (gradSwapCurvCoeff (I := I) g₀) S :=
  DifferentialGeometry.Geometry.Operator.Curvature.gradSlotCurv_spec
    (I := I) (M := M) g₀ S

noncomputable def metricPrincipalDefectCurvCoeff
    (g₀ g : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 2 2 :=
  (1 / 2 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
    (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g
      - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient
          (I := I) (M := M) g₀ g)
    (gradSwapCurvCoeff (I := I) g₀)

omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricPrincipalDefect_curvature_contraction
    (g₀ g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g
          - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient
              (I := I) (M := M) g₀ g)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (metricPrincipalDefectCurvCoeff (I := I) g₀ g)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 S) := by
  classical
  let Φd : SmoothCcTensor g₀ 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g
      - DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient
          (I := I) (M := M) g₀ g
  have hA : ∀ W : SmoothCcTensor g₀ 0 4,
      (∀ (x : M) (u₀ u₁ u₂ u₃ : E),
        unitModel (I := I) (M := M) g₀ 4 W x ![u₀, u₁, u₂, u₃] =
          unitModel (I := I) (M := M) g₀ 4 W x ![u₁, u₀, u₂, u₃]) →
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φd W = 0 := by
    intro W hW
    exact metricPrincipalDefect_symm_zero (I := I) (M := M) g₀ g W hW
  have h :=
    operatorFieldApply_iteratedCovGrad_eq_curvatureContractionCoefficient_of_annihilates_symmetric_slots
      (I := I) (M := M) g₀ Φd hA S
  simpa [CovariantGradient.iteratedCovGrad_zero, metricPrincipalDefectCurvCoeff, gradSwapCurvCoeff,
    curvatureContractionCoefficient] using h


end DifferentialGeometry.Analysis.Spectral

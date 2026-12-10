module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.UniformFirstOrderBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.Expansion
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.UniformSecondOrder
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.UniformProduct
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorSecondOrderBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformCoefficients
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.Uniform
import all DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.Decomposition

public section

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Application

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField
open DifferentialGeometry.Geometry.Operator.Tensor
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem insert_h1_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ R : ℝ, 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ gBase -
                lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
            (B R) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨Bt, hBt, htr⟩ := exists_uniform_deTurckLieTrace_h2_bound
    (I := I) (M := M) 1 hDim gBase hΛ0 hδ₀
  obtain ⟨CO, hCO, hoprod⟩ := operatorFieldComposition_h2_h2_to_h2_uniform_bound
    (I := I) (M := M) hDim gBase hΛ 0 3 1
  obtain ⟨BC, hBC, hc⟩ := connSec_h1_uniform
    (I := I) (M := M) hDim gBase hΛ0 hδ₀
  obtain ⟨CA, hCA, haprod⟩ := operatorFieldComposition_h1_uniform_bound
    (I := I) (M := M) hDim gBase hΛ 0 1 2
  obtain ⟨F, hF, hfix⟩ := exists_uniform_connectionDifferenceSection_jet_two_bound
    (I := I) (M := M) hDim gBase hΛ
  let BO : ℝ → ℝ := fun R => CO * Bt R * F
  let BA : ℝ → ℝ := fun R => CA * BC R * BO R
  let Q : ℝ → ℝ := fun R =>
    4 * (Module.finrank ℝ E : ℝ) * (BA R) ^ 2
  let B : ℝ → ℝ := fun R => Real.sqrt (Q R)
  have hBO : ∀ R : ℝ, 0 ≤ R → 0 ≤ BO R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCO (hBt R hR)) hF
  have hBA : ∀ R : ℝ, 0 ≤ R → 0 ≤ BA R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCA (hBC R hR)) (hBO R hR)
  have hQ : ∀ R : ℝ, 0 ≤ Q R := by
    intro R
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 g₁ P htie δ hδ_le hδ_nonneg hbound
    R hR hP
  let Tr : SmoothCcTensor g₀ 3 1 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 1 (Equiv.refl _)
  let Fix : SmoothCcTensor g₀ 0 3 :=
    Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase -
      Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₀
  let OD : SmoothCcTensor g₀ 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀ -
      deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gBase
  let AD : SmoothCcTensor g₀ 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g₀ -
      deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gBase
  let SD : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
      (TensorHilbert.LieCorrection.ZeroOrder.Coefficient.endoDiffSection (I := I) (M := M) g₀ g₁ gBase)
  have hTr : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i Tr‖ ^ 2) ≤ (Bt R) ^ 2 := by
    simpa only [Tr] using
      htr g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound
        (Equiv.refl _) R hR hP
  have hFixEq : Fix = Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase := by
    dsimp only [Fix]
    rw [Analysis.Parabolic.DeTurckRicci.RHS.metricLoweredConnectionDifferenceCoefficient_self_eq_zero (I := I) g₀, sub_zero]
  have hFix : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i Fix‖ ^ 2) ≤ F ^ 2 := by
    rw [hFixEq]
    calc
      _ = ∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
            (ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [EndomorphismInsertion.norm_iteratedCovGrad_connectionDifferenceLoweredCc_eq_connectionDifferenceSection
          (I := I) (M := M) g₀ gBase i]
      _ ≤ F ^ 2 := hfix g₀ hEq hjet1 hjet2 hjet3
  have hODform :
      OD = OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 Tr Fix := by
    simpa only [OD, Tr, Fix] using
      TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g₀ g₁ g₀ gBase
  have hOD : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 i OD‖ ^ 2) ≤ (BO R) ^ 2 := by
    rw [hODform]
    simpa only [BO] using
      hoprod g₀ hEq hjet1 hjet2 Tr Fix (Bt R) F
        (hBt R hR) hF hTr hFix
  have hCAjet : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ (BC R) ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [EndomorphismInsertion.norm_iteratedCovGrad_connectionDifferenceRaisedEndomorphism_eq_connectionDifferenceSection (I := I) (M := M) g₀ g₁ i]
      _ ≤ (BC R) ^ 2 :=
        hc g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound R hR hP
  have hADform :
      AD = OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁) OD := by
    dsimp only [AD, OD]
    unfold deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference
    calc
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2 (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
            (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀) -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2 (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
            (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gBase) =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2 (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
            (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀) -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2 (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
            (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gBase) := by
          exact congrArg₂ (fun X Y => X - Y)
            (OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g₀ 1 2
              (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
              (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀)).symm
            (OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g₀ 1 2
              (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
              (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gBase)).symm
      _ = OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀ -
            deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gBase) :=
        (OperatorField.ccOperatorFieldComp_sub_right (I := I) (M := M) g₀ 0 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gBase)).symm
  have hAD : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AD‖ ^ 2) ≤ (BA R) ^ 2 := by
    rw [hADform]
    have hnorm := haprod g₀ hEq hjet1 hjet2
      (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁) OD
      (BC R) (BO R) (hBC R hR) (hBO R hR) hCAjet hOD
    have hsquare := pow_le_pow_left₀
      (norm_nonneg
        (⟨OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁) OD⟩ :
            Tensor.Variational.SmoothCcTensorH1 g₀ 0 2))
      hnorm 2
    rw [h1_norm_sq_jet (I := I) (M := M) g₀ 0 2
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁) OD)] at hsquare
    simpa only [BA, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ, Nat.zero_add] using hsquare
  have hraise_sub :
      cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g₀ -
            deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gBase) =
        cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g₀) -
          cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gBase) := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro om
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
      sub_apply]
    simp only [cometricRaiseSlot0Field_toSection]
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
      sub_apply]
    rfl
  have hSDform :
      SD = cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 AD := by
    dsimp only [SD, AD, TensorHilbert.LieCorrection.ZeroOrder.Coefficient.endoDiffSection]
    rw [EndomorphismInsertion.slotInsertEndoCc_sub, EndomorphismInsertion.connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise,
      EndomorphismInsertion.connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise, ← hraise_sub]
  have hSD : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2) ≤ (BA R) ^ 2 := by
    rw [hSDform]
    calc
      _ = ∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AD‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [EndomorphismInsertion.norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
          (I := I) (M := M) g₀ 0 AD i]
      _ ≤ (BA R) ^ 2 := hAD
  have hraw :
      (∑ i ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ gBase -
            lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
        4 * (Module.finrank ℝ E : ℝ) *
          (∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 2,
          4 * (Module.finrank ℝ E : ℝ) *
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [SD] using
          TensorHilbert.LieCorrection.ZeroOrder.Coefficient.normSq_iteratedCovGrad_lieCorrectionZeroInsertionDiff_le
            (I := I) (M := M) g₀ g₁ gBase i
      _ = 4 * (Module.finrank ℝ E : ℝ) *
          (∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2) := by
        rw [Finset.mul_sum]
  calc
    _ ≤ 4 * (Module.finrank ℝ E : ℝ) *
        (∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2) := hraw
    _ ≤ 4 * (Module.finrank ℝ E : ℝ) * (BA R) ^ 2 :=
      mul_le_mul_of_nonneg_left hSD
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    _ = (B R) ^ 2 := by
      symm
      simp only [B, Real.sq_sqrt (hQ R), Q]

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Application

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.ConnectionInsertionFirstOrderBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformCoefficients
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.UniformProduct

public section

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.DeTurckLie

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField
open DifferentialGeometry.Geometry.Operator.Tensor
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem dom_h1_eq
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g 0 s) :
    (∑ q ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s q
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ S)‖ ^ 2) =
      ∑ q ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s q S‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro q _
  rw [SmoothCcTensor.norm_def,
    Analysis.Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    SmoothCcTensor.norm_def,
    Analysis.Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
      (I := I) (M := M) g σ S q x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem raise_sub
    (g : SmoothRiemannianMetric I M) (W W' : SmoothCcTensor g 0 2) :
    cometricRaiseSlot0Field (I := I) (M := M) g 0 (W - W') =
      cometricRaiseSlot0Field (I := I) (M := M) g 0 W -
        cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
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

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem wAlphaB_sub_eq_ccOperatorFieldComp
    (g₀ g₁ gA gB : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gA -
        deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA -
          deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB) := by
  unfold deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference
  calc
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA) -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB) =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA) -
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB) := by
      exact congrArg₂ (fun X Y => X - Y)
        (OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g₀ 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA)).symm
        (OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g₀ 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB)).symm
    _ = OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA -
          deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB) :=
      (OperatorField.ccOperatorFieldComp_sub_right (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA)
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB)).symm

theorem exists_uniform_deTurckLieCovariantDerivativeInsertionField_background_difference_jet_one_bound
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
              (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ gBase -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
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
  let BAB : ℝ → ℝ := fun R => CA * BC R * BO R
  let Q : ℝ → ℝ := fun R =>
    4 * (Module.finrank ℝ E : ℝ) *
      (2 * ((BO R) ^ 2 + (BAB R) ^ 2))
  let B : ℝ → ℝ := fun R => Real.sqrt (Q R)
  have hBO : ∀ R : ℝ, 0 ≤ R → 0 ≤ BO R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCO (hBt R hR)) hF
  have hBAB : ∀ R : ℝ, 0 ≤ R → 0 ≤ BAB R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCA (hBC R hR)) (hBO R hR)
  have hQ : ∀ R : ℝ, 0 ≤ Q R := by
    intro R
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 g₁ P htie δ hδ_le hδ_nonneg hbound
    R hR hP
  let Tr : SmoothCcTensor g₀ 3 1 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 1 (Equiv.refl _)
  let Fix : SmoothCcTensor g₀ 0 3 :=
    Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₀ -
      Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase
  let OD : SmoothCcTensor g₀ 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gBase -
      deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀
  let AA : SmoothCcTensor g₀ 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₁ gBase -
      deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₁ g₀
  let AB : SmoothCcTensor g₀ 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gBase -
      deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g₀
  let AD : SmoothCcTensor g₀ 0 2 :=
    deTurckVectorFieldCovariantDerivativeLowered (I := I) (M := M) g₀ g₁ gBase -
      deTurckVectorFieldCovariantDerivativeLowered (I := I) (M := M) g₀ g₁ g₀
  let WD : SmoothCcTensor g₀ 1 1 :=
    Analysis.Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ gBase -
      Analysis.Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀
  have hTr : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i Tr‖ ^ 2) ≤ (Bt R) ^ 2 := by
    simpa only [Tr] using
      htr g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound
        (Equiv.refl _) R hR hP
  have hFixEq : Fix = -Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase := by
    dsimp only [Fix]
    rw [Analysis.Parabolic.DeTurckRicci.RHS.metricLoweredConnectionDifferenceCoefficient_self_eq_zero (I := I) g₀, zero_sub]
  have hFix : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i Fix‖ ^ 2) ≤ F ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hFixEq, iteratedCovGrad_neg, norm_neg]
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
      TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g₀ g₁ gBase g₀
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
  have hAAform :
      AA = Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 OD) := by
    dsimp only [AA, OD]
    unfold deTurckVectorFieldCovariantDerivativeLoweredBase
    rw [covGrad_sub,
      DifferentialGeometry.Analysis.Sobolev.domDomCongrSection_sub]
  have hAA : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AA‖ ^ 2) ≤ (BO R) ^ 2 := by
    rw [hAAform, dom_h1_eq]
    calc
      _ ≤ ∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 i OD‖ ^ 2 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ]
        nlinarith [sq_nonneg ‖OD‖]
      _ ≤ (BO R) ^ 2 := hOD
  have hAB : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AB‖ ^ 2) ≤ (BAB R) ^ 2 := by
    dsimp only [AB, OD]
    rw [wAlphaB_sub_eq_ccOperatorFieldComp (I := I) (M := M)]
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
    simpa only [BAB, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ, Nat.zero_add] using hsquare
  have hADform : AD = AA + AB := by
    dsimp only [AD, AA, AB]
    unfold deTurckVectorFieldCovariantDerivativeLowered
    abel
  have hAD : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AD‖ ^ 2) ≤
        2 * ((BO R) ^ 2 + (BAB R) ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 2,
          (2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AA‖ ^ 2 +
            2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AB‖ ^ 2) := by
        rw [hADform]
        apply Finset.sum_le_sum
        intro i _
        rw [iteratedCovGrad_add]
        exact Analysis.norm_sq_add_le _ _
      _ = 2 * (∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AA‖ ^ 2) +
          2 * (∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AB‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (BO R) ^ 2 + 2 * (BAB R) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hAA (by norm_num))
          (mul_le_mul_of_nonneg_left hAB (by norm_num))
      _ = 2 * ((BO R) ^ 2 + (BAB R) ^ 2) := by ring
  have hWDform :
      WD = cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 AD := by
    dsimp only [WD, AD]
    rw [deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered,
      deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered, ← raise_sub]
  have hWD : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2) ≤
        2 * ((BO R) ^ 2 + (BAB R) ^ 2) := by
    rw [hWDform]
    calc
      _ = ∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AD‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [EndomorphismInsertion.norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
          (I := I) (M := M) g₀ 0 AD i]
      _ ≤ 2 * ((BO R) ^ 2 + (BAB R) ^ 2) := hAD
  have hraw :
      (∑ i ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ gBase -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
        4 * (Module.finrank ℝ E : ℝ) *
          (∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 2,
          4 * (Module.finrank ℝ E : ℝ) *
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [WD] using
          normSq_iteratedCovGrad_deTurckLieCovariantDerivativeInsertion_backgroundDifference_le (I := I) (M := M) g₀ g₁ gBase g₀ i
      _ = 4 * (Module.finrank ℝ E : ℝ) *
          (∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2) := by
        rw [Finset.mul_sum]
  calc
    _ ≤ 4 * (Module.finrank ℝ E : ℝ) *
        (∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2) := hraw
    _ ≤ 4 * (Module.finrank ℝ E : ℝ) *
        (2 * ((BO R) ^ 2 + (BAB R) ^ 2)) :=
      mul_le_mul_of_nonneg_left hWD
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    _ = (B R) ^ 2 := by
      symm
      simp only [B, Real.sq_sqrt (hQ R), Q]

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.DeTurckLie

end

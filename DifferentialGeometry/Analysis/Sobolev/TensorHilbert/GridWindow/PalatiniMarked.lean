module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.Marked
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.TermJets
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LinearizedCoreIdentity
import all DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LinearizedCoreIdentity

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_zero)

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower in
omit [I.Boundaryless] in
theorem slotInsertEndo_metricComparisonDifference_antidiagonalTupleGridWindow_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (s : ℕ) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (q : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + q) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) q
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
                (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) ≤
          C q * Sobolev.antidiagonalTupleGridWindow
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (q + 1) := by
  classical
  obtain ⟨cid, hcid_nn, hcid⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 1 1
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  set d0 : ℝ := max δ₀ 0 with hd0_def
  have hd0_nn : (0 : ℝ) ≤ d0 := le_max_right _ _
  refine ⟨fun q => fr ^ s * (2 * cid + 2 * (fr * d0) ^ 2 + 2), fun q => by positivity, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ q x
  have hbnn := covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  have hone : (1 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow
      (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (q + 1) :=
    Sobolev.one_le_antidiagonalTupleGridWindow _ hbnn (by omega)
  have hWnn : (0 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow
      (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (q + 1) := le_trans zero_le_one hone
  have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ s
    (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀) q x
  have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) ≤
      2 * cid + 2 * ((fr * d0) ^ 2 + Sobolev.antidiagonalTupleGridWindow
        (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (q + 1)) := by
    rw [fullRev0_eq (I := I) (M := M) g₀ g₁,
      omRecover_add (I := I) (M := M) g₀ g₁ P htie, iteratedCovGrad_add]
    rw [show ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) +
        CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))).toSection x) =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x +
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
            (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))).toSection x
        from by rw [SmoothCcTensor.toSection_add]; rfl]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (1 + q) x _ _) ?_
    have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) ≤ cid := by
      match q with
      | 0 => rw [CovariantGradient.iteratedCovGrad_zero]; exact hcid x
      | (m + 1) =>
          have hz : (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x = 0 := by
            rw [iteratedCovGrad_slotInsert_fullRaised_id_succ_eq_zero (I := I) (M := M) g₀ m]
            simp
          rw [hz, riemannianFiberNormSq_zero]
          exact hcid_nn
    have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))).toSection x) ≤
        (fr * d0) ^ 2 + Sobolev.antidiagonalTupleGridWindow
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (q + 1) := by
      rw [Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 0
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) q x]
      match q with
      | 0 =>
          have hz := FunctionalAnalysis.TensorField.riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall (I := I) (M := M) g₀ hd0_nn P
            (le_trans hδ_le (le_max_left _ _)) hδ0 hδ x
          have hred : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (0 + 2 + 0) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (0 + 2) 0
                  (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x) =
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
                ((Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P).toSection x) := rfl
          rw [hred]
          exact hz.trans (le_add_of_nonneg_right hWnn)
      | (m + 1) =>
          refine le_trans
            (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le
                (I := I) (M := M) g₀ P (m + 1) x) ?_
          have hgb : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + 1) P).toSection x) =
              covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (m + 1) := rfl
          have hsg := Combinatorics.single_factor_mul_compositionGrid_le
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) hbnn 0 (m + 1) (by omega)
          rw [Combinatorics.compositionGrid_zero, mul_one, zero_add] at hsg
          have hle : covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (m + 1) ≤
              Sobolev.antidiagonalTupleGridWindow
                (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (m + 1 + 1) :=
            le_trans hsg
              (Sobolev.antidiagonalTupleGrid_le_window _ hbnn (by omega))
          have hnn : (0 : ℝ) ≤ (fr * d0) ^ 2 := by positivity
          rw [hgb]
          exact hle.trans (le_add_of_nonneg_left hnn)
    exact add_le_add
      (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))
  have hstep : fr ^ s * (2 * cid + 2 * ((fr * d0) ^ 2 +
      Sobolev.antidiagonalTupleGridWindow
        (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (q + 1))) ≤
      fr ^ s * (2 * cid + 2 * (fr * d0) ^ 2 + 2) *
        Sobolev.antidiagonalTupleGridWindow
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (q + 1) := by
    have hfs : (0 : ℝ) ≤ fr ^ s := pow_nonneg hfr_nn s
    have hd : (0 : ℝ) ≤ (fr * d0) ^ 2 := by positivity
    set W : ℝ := Sobolev.antidiagonalTupleGridWindow
      (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (q + 1) with hW_def
    have hinner : 2 * cid + 2 * ((fr * d0) ^ 2 + W) ≤
        (2 * cid + 2 * (fr * d0) ^ 2 + 2) * W := by
      have hC : 0 ≤ 2 * cid + 2 * (fr * d0) ^ 2 :=
        add_nonneg (mul_nonneg (by norm_num) hcid_nn) (mul_nonneg (by norm_num) hd)
      calc
        2 * cid + 2 * ((fr * d0) ^ 2 + W) = (2 * cid + 2 * (fr * d0) ^ 2) + 2 * W := by ring
        _ ≤ (2 * cid + 2 * (fr * d0) ^ 2) * W + 2 * W :=
          add_le_add (le_mul_of_one_le_right hC hone) (le_refl (2 * W))
        _ = (2 * cid + 2 * (fr * d0) ^ 2 + 2) * W := by ring
    calc fr ^ s * (2 * cid + 2 * ((fr * d0) ^ 2 + W))
        ≤ fr ^ s * ((2 * cid + 2 * (fr * d0) ^ 2 + 2) * W) :=
          mul_le_mul_of_nonneg_left hinner hfs
      _ = fr ^ s * (2 * cid + 2 * (fr * d0) ^ 2 + 2) * W := by ring
  refine le_trans h1 (le_trans ?_ hstep)
  exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hfr_nn s)

omit [I.Boundaryless] in
theorem omegaMark (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        HasMarkedGridWindow (I := I) (M := M) g₀ P (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ g₁) 1 K := by
  classical
  obtain ⟨Ce, hCe_nn, hce⟩ :=
    slotInsertEndo_metricComparisonDifference_antidiagonalTupleGridWindow_le (I := I) (M := M) g₀ 2
  obtain ⟨Kcd, hKcd_nn, hcd⟩ := connectionDifferenceMark (I := I) (M := M) g₀ hδ₀
  refine ⟨operatorFieldCompositionGridConstant (E := E) 0 0 Ce Kcd,
    fun i => operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hCe_nn hKcd_nn i, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ
  have hEndo : HasMarkedGridWindow (I := I) (M := M) g₀ P
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 2
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) 0 Ce :=
    hasMarkedGridWindow_of_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ P _ (fun i y => hce g₁ P htie hδ_le hδ0 hδ i y)
  have hCL : HasMarkedGridWindow (I := I) (M := M) g₀ P
      (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) 1 Kcd := by
    intro i y
    rw [Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i y]
    exact hcd g₁ P htie hδ_le hδ0 hδ i y
  have homega : connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ g₁ =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 3
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 2
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) (M := M) g₀ (finRotate 3)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) := by
    unfold connectionDifferenceMetricLoweredTensor Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor
    rfl
  refine hasMarkedGridWindow_congr (I := I) (M := M) g₀ P homega ?_
  exact hasMarkedGridWindow_operatorFieldComp (I := I) (M := M) g₀ P _ _
    hCe_nn hKcd_nn hEndo
    (hasMarkedGridWindow_covariantDomainReindex (I := I) (M := M) g₀ P (finRotate 3) hCL)

omit [I.Boundaryless] in
theorem lrQuadMark (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        HasMarkedGridWindow (I := I) (M := M) g₀ P (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀ g₁) 2 K := by
  classical
  obtain ⟨Kom, hKom_nn, wom⟩ := omegaMark (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kcd, hKcd_nn, hcd⟩ := connectionDifferenceMark (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  set KA : ℕ → ℝ := fun i => fr ^ 2 * Kcd i with hKA_def
  have hKA_nn : ∀ i, 0 ≤ KA i := fun i =>
    mul_nonneg (pow_nonneg hfr_nn 2) (hKcd_nn i)
  set KJ : ℕ → ℝ := operatorFieldCompositionGridConstant (E := E) 0 0 KA Kom with hKJ_def
  have hKJ_nn : ∀ i, 0 ≤ KJ i := fun i =>
    operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKA_nn hKom_nn i
  refine ⟨fun i => 94 * KJ i, fun i => by have := hKJ_nn i; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ
  have hTerm : HasMarkedGridWindow (I := I) (M := M) g₀ P
      (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁) 1 KA := by
    intro i y
    refine le_trans (deTurckLieCovariantDerivativeSecondOrderCoefficient_l2 (I := I) (M := M) g₀ g₁ i y) ?_
    rw [hKA_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcd g₁ P htie hδ_le hδ0 hδ i y) (pow_nonneg hfr_nn 2)
  have hOm := wom g₁ P htie hδ_le hδ0 hδ
  have hQB : HasMarkedGridWindow (I := I) (M := M) g₀ P (connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g₀ g₁) 2 KJ := by
    have hpaired : connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g₀ g₁ =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁)
          (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ g₁) := by
      unfold connectionDifferenceQuadraticPairedTensor
        deTurckLieCovariantDerivativeSecondOrderCoefficient
      rfl
    refine hasMarkedGridWindow_congr (I := I) (M := M) g₀ P hpaired ?_
    rw [hKJ_def]
    exact hasMarkedGridWindow_operatorFieldComp (I := I) (M := M) g₀ P _ _
      hKA_nn hKom_nn hTerm hOm
  have hQA : HasMarkedGridWindow (I := I) (M := M) g₀ P (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ g₁) 2 KJ := by
    have hcomposed : connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ g₁ =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 3) 1)
            (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ g₁)) := by
      unfold connectionDifferenceQuadraticComposedTensor
        deTurckLieCovariantDerivativeSecondOrderCoefficient
      rfl
    refine hasMarkedGridWindow_congr (I := I) (M := M) g₀ P hcomposed ?_
    rw [hKJ_def]
    exact hasMarkedGridWindow_operatorFieldComp (I := I) (M := M) g₀ P _ _ hKA_nn hKom_nn hTerm
      (hasMarkedGridWindow_covariantDomainReindex (I := I) (M := M) g₀ P (Equiv.swap (0 : Fin 3) 1) hOm)
  have hsum := hasMarkedGridWindow_add (I := I) (M := M) g₀ P
    (hasMarkedGridWindow_add (I := I) (M := M) g₀ P
      (hasMarkedGridWindow_add (I := I) (M := M) g₀ P
        (hasMarkedGridWindow_add (I := I) (M := M) g₀ P
          (hasMarkedGridWindow_add (I := I) (M := M) g₀ P
            (hasMarkedGridWindow_covariantDomainReindex (I := I) (M := M) g₀ P (Equiv.swap (0 : Fin 4) 1) hQB) hQB)
          (hasMarkedGridWindow_covariantDomainReindex (I := I) (M := M) g₀ P bilinearSlotInsertionCoefficientReindexPermFour hQA))
        (hasMarkedGridWindow_covariantDomainReindex (I := I) (M := M) g₀ P (Equiv.swap (0 : Fin 4) 2) hQA))
      (hasMarkedGridWindow_covariantDomainReindex (I := I) (M := M) g₀ P lrPermB hQA))
    (hasMarkedGridWindow_covariantDomainReindex (I := I) (M := M) g₀ P lrPermC hQA)
  refine hasMarkedGridWindow_congr (I := I) (M := M) g₀ P (rfl : connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀ g₁ = _) ?_
  refine hasMarkedGridWindow_mono (I := I) (M := M) g₀ P (fun i => ?_) hsum
  exact le_of_eq (by ring)

end DifferentialGeometry.Analysis.Sobolev

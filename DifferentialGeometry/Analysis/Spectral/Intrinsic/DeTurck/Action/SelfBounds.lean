module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.TermJets
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.PalatiniMarked
public import DifferentialGeometry.Geometry.Comparison.MetricPerturbationBounds
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LinearizedCoreIdentity
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Decomposition
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.TopOrderBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.AtZero

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Bundle Manifold ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le riemannianFiberNormSq_zero)
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private lemma norm_sub_sq_le_two_sq
    {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ≤ a + b) :
    x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]


omit [I.Boundaryless] in
private theorem pairCap (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) {Λ : ℝ} (hΛ1 : 1 ≤ Λ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hP0 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ Λ)
        (_hP1 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 ≤ Λ),
        HasCapWin (I := I) (M := M) g₀ P (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁) K := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  obtain ⟨C2, hC2_nn, h2⟩ := DifferentialGeometry.Analysis.Sobolev.pureTrace_antidiagonalTupleGridWindow_le (I := I) (M := M) g₀ hδ₀ 2
  obtain ⟨C4, hC4_nn, h4⟩ := DifferentialGeometry.Analysis.Sobolev.pureTrace_antidiagonalTupleGridWindow_le (I := I) (M := M) g₀ hδ₀ 4
  set K2 : ℕ → ℝ := fun i => C2 i * CovariantJet.antidiagonalTupleGridWindowShiftConstant Λ (i + 1) with hK2_def
  set K4 : ℕ → ℝ := fun i => C4 i * CovariantJet.antidiagonalTupleGridWindowShiftConstant Λ (i + 1) with hK4_def
  have hK2_nn : ∀ i, 0 ≤ K2 i := fun i => mul_nonneg (hC2_nn i) (CovariantJet.antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  have hK4_nn : ∀ i, 0 ≤ K4 i := fun i => mul_nonneg (hC4_nn i) (CovariantJet.antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  refine ⟨operatorFieldCompositionGridConstant (E := E) 0 0 K2 K4,
    fun i => operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hK2_nn hK4_nn i, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hP0 hP1
  have hpt : ∀ (s : ℕ) (C : ℕ → ℝ), (∀ i, 0 ≤ C i) →
      (∀ (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) s i
              (pureTrace (I := I) (M := M) g₀ g₁ s)).toSection x) ≤
          C i * Sobolev.antidiagonalTupleGridWindow
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1)) →
      HasCapWin (I := I) (M := M) g₀ P (pureTrace (I := I) (M := M) g₀ g₁ s)
        (fun i => C i * CovariantJet.antidiagonalTupleGridWindowShiftConstant Λ (i + 1)) := by
    intro s C hC hbd
    refine capOfTerm (I := I) (M := M) g₀ P hΛ1 hP0 hP1 _ hC (fun i y => ?_)
    refine le_trans (hbd i y) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hC i)
    exact Sobolev.antidiagonalTupleGridWindow_mono _
      (covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) (by omega)
  have hP2 := hpt 2 C2 hC2_nn (fun i x => h2 g₁ P htie hδ_le hδ0 hδ i x)
  have hP4 := hpt 4 C4 hC4_nn (fun i x => h4 g₁ P htie hδ_le hδ0 hδ i x)
  have hpair : cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁ =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 6 4 2
        (pureTrace (I := I) (M := M) g₀ g₁ 2) (pureTrace (I := I) (M := M) g₀ g₁ 4) := rfl
  exact capCongr (I := I) (M := M) g₀ P hpair
    (capApp (I := I) (M := M) g₀ P _ _ hK2_nn hK4_nn hP2 hP4)


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma curvSmul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (t : ℝ) :
    riemannCurvatureCoefficientField (I := I) (M := M) g₀ (t • T) = t • riemannCurvatureCoefficientField (I := I) (M := M) g₀ T := by
  change
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4
          (riemannLoweredContractionA (I := I) (M := M) g₀) (t • T) +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4
          (riemannLoweredContractionB (I := I) (M := M) g₀) (t • T) =
      t •
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4
            (riemannLoweredContractionA (I := I) (M := M) g₀) T +
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4
            (riemannLoweredContractionB (I := I) (M := M) g₀) T)
  rw [OperatorField.operatorFieldComposition_smul_right, OperatorField.operatorFieldComposition_smul_right, smul_add]


omit [I.Boundaryless] in
private theorem curvCap (g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ1 : 1 ≤ Λ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2)
        (_hP0 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ Λ)
        (_hP1 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 ≤ Λ),
        HasCapWin (I := I) (M := M) g₀ P (riemannCurvatureCoefficientField (I := I) (M := M) g₀ P) K := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  choose S1 hS1_nn hS1 using
    (fun i : ℕ => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (4 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 i (riemannLoweredContractionA (I := I) (M := M) g₀)))
  choose S2 hS2_nn hS2 using
    (fun i : ℕ => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (4 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 i (riemannLoweredContractionB (I := I) (M := M) g₀)))
  set F1 : ℕ → ℝ := operatorFieldCompositionGridConstant (E := E) 0 0 S1 (fun _ => Λ) with hF1_def
  set F2 : ℕ → ℝ := operatorFieldCompositionGridConstant (E := E) 0 0 S2 (fun _ => Λ) with hF2_def
  have hF1_nn : ∀ i, 0 ≤ F1 i := fun i =>
    operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hS1_nn (fun _ => hΛ0) i
  have hF2_nn : ∀ i, 0 ≤ F2 i := fun i =>
    operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hS2_nn (fun _ => hΛ0) i
  refine ⟨fun i => 2 * F1 i + 2 * F2 i, fun i => by
    have := hF1_nn i; have := hF2_nn i; linarith, ?_⟩
  intro P hP0 hP1
  have hPcap : HasCapWin (I := I) (M := M) g₀ P P (fun _ => Λ) :=
    capOfP (I := I) (M := M) g₀ P hΛ1 hP0 hP1
  have hW1 : HasCapWin (I := I) (M := M) g₀ P (riemannLoweredContractionA (I := I) (M := M) g₀) S1 :=
    capOfBnd (I := I) (M := M) g₀ P _ hS1_nn (fun i x => hS1 i x)
  have hW2 : HasCapWin (I := I) (M := M) g₀ P (riemannLoweredContractionB (I := I) (M := M) g₀) S2 :=
    capOfBnd (I := I) (M := M) g₀ P _ hS2_nn (fun i x => hS2 i x)
  have h1 := capApp (I := I) (M := M) g₀ P
    (riemannLoweredContractionA (I := I) (M := M) g₀) P hS1_nn (fun _ => hΛ0) hW1 hPcap
  have h2 := capApp (I := I) (M := M) g₀ P
    (riemannLoweredContractionB (I := I) (M := M) g₀) P hS2_nn (fun _ => hΛ0) hW2 hPcap
  exact capCongr (I := I) (M := M) g₀ P (rfl : riemannCurvatureCoefficientField (I := I) (M := M) g₀ P = _)
    (capAdd (I := I) (M := M) g₀ P h1 h2)


omit [I.Boundaryless] in
private theorem omegaCap (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) {Λ : ℝ} (hΛ1 : 1 ≤ Λ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hP0 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ Λ)
        (_hP1 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 ≤ Λ),
        HasCapWin (I := I) (M := M) g₀ P (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ g₁) K := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  obtain ⟨Ce, hCe_nn, hce⟩ := DifferentialGeometry.Analysis.Sobolev.slotInsertEndo_metricComparisonDifference_antidiagonalTupleGridWindow_le (I := I) (M := M) g₀ 2
  obtain ⟨Ccd, hCcd_nn, hcd⟩ := DeTurckVectorField.riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_antidiagonalTupleGridWindow_rf (I := I) (M := M) g₀ hδ₀
  set KE : ℕ → ℝ := fun i => Ce i * CovariantJet.antidiagonalTupleGridWindowShiftConstant Λ (i + 1) with hKE_def
  set KC : ℕ → ℝ := fun i => Ccd i * CovariantJet.antidiagonalTupleGridWindowShiftConstant Λ (i + 1) with hKC_def
  have hKE_nn : ∀ i, 0 ≤ KE i := fun i => mul_nonneg (hCe_nn i) (CovariantJet.antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  have hKC_nn : ∀ i, 0 ≤ KC i := fun i => mul_nonneg (hCcd_nn i) (CovariantJet.antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  refine ⟨operatorFieldCompositionGridConstant (E := E) 0 0 KE KC,
    fun i => operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKE_nn hKC_nn i, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hP0 hP1
  have hEndo : HasCapWin (I := I) (M := M) g₀ P
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 2
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) KE := by
    refine capOfTerm (I := I) (M := M) g₀ P hΛ1 hP0 hP1 _ hCe_nn (fun i y => ?_)
    refine le_trans (hce g₁ P htie hδ_le hδ0 hδ i y) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCe_nn i)
    exact Sobolev.antidiagonalTupleGridWindow_mono _
      (covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) (by omega)
  have hCL : HasCapWin (I := I) (M := M) g₀ P
      (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) KC := by
    refine capOfTerm (I := I) (M := M) g₀ P hΛ1 hP0 hP1 _ hCcd_nn (fun i y => ?_)
    rw [Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i y]
    exact hcd g₁ P htie hδ_le hδ0 hδ i y
  exact capCongr (I := I) (M := M) g₀ P
    (rfl : connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ g₁ = _)
    (capApp (I := I) (M := M) g₀ P _ _ hKE_nn hKC_nn hEndo
      (capDdc0 (I := I) (M := M) g₀ P (finRotate 3) hCL))


omit [I.Boundaryless] in
private theorem lrQuadCap (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) {Λ : ℝ} (hΛ1 : 1 ≤ Λ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hP0 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ Λ)
        (_hP1 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 ≤ Λ),
        HasCapWin (I := I) (M := M) g₀ P (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀ g₁) K := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  obtain ⟨Kom, hKom_nn, wom⟩ := omegaCap (I := I) (M := M) g₀ hδ₀ hΛ1
  obtain ⟨Ccd, hCcd_nn, hcd⟩ := DeTurckVectorField.riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_antidiagonalTupleGridWindow_rf (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  set KA : ℕ → ℝ := fun i => (fr ^ 2 * Ccd i) * CovariantJet.antidiagonalTupleGridWindowShiftConstant Λ (i + 1) with hKA_def
  have hKA_nn : ∀ i, 0 ≤ KA i := fun i =>
    mul_nonneg (mul_nonneg (pow_nonneg hfr_nn 2) (hCcd_nn i)) (CovariantJet.antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  set KJ : ℕ → ℝ := operatorFieldCompositionGridConstant (E := E) 0 0 KA Kom with hKJ_def
  have hKJ_nn : ∀ i, 0 ≤ KJ i := fun i =>
    operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKA_nn hKom_nn i
  refine ⟨fun i => 94 * KJ i, fun i => by have := hKJ_nn i; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hP0 hP1
  have hTerm : HasCapWin (I := I) (M := M) g₀ P
      (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁) KA := by
    refine capOfTerm (I := I) (M := M) g₀ P hΛ1 hP0 hP1 _
      (fun i => mul_nonneg (pow_nonneg hfr_nn 2) (hCcd_nn i)) (fun i y => ?_)
    refine le_trans (deTurckLieCovariantDerivativeSecondOrderCoefficient_l2 (I := I) (M := M) g₀ g₁ i y) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcd g₁ P htie hδ_le hδ0 hδ i y) (pow_nonneg hfr_nn 2)
  have hOm := wom g₁ P htie hδ_le hδ0 hδ hP0 hP1
  have hQB : HasCapWin (I := I) (M := M) g₀ P (connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g₀ g₁) KJ :=
    capCongr (I := I) (M := M) g₀ P (rfl : connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g₀ g₁ = _)
      (capApp (I := I) (M := M) g₀ P _ _ hKA_nn hKom_nn hTerm hOm)
  have hQA : HasCapWin (I := I) (M := M) g₀ P (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ g₁) KJ :=
    capCongr (I := I) (M := M) g₀ P (rfl : connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ g₁ = _)
      (capApp (I := I) (M := M) g₀ P _ _ hKA_nn hKom_nn hTerm
        (capDdc0 (I := I) (M := M) g₀ P (Equiv.swap (0 : Fin 3) 1) hOm))
  have hsum := capAdd (I := I) (M := M) g₀ P
    (capAdd (I := I) (M := M) g₀ P
      (capAdd (I := I) (M := M) g₀ P
        (capAdd (I := I) (M := M) g₀ P
          (capAdd (I := I) (M := M) g₀ P
            (capDdc0 (I := I) (M := M) g₀ P (Equiv.swap (0 : Fin 4) 1) hQB) hQB)
          (capDdc0 (I := I) (M := M) g₀ P RicciLinearization.PalatiniDecomposition.bilinearSlotInsertionCoefficientReindexPermFour hQA))
        (capDdc0 (I := I) (M := M) g₀ P (Equiv.swap (0 : Fin 4) 2) hQA))
      (capDdc0 (I := I) (M := M) g₀ P lrPermB hQA))
    (capDdc0 (I := I) (M := M) g₀ P lrPermC hQA)
  refine capCongr (I := I) (M := M) g₀ P (rfl : connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀ g₁ = _) ?_
  refine capMono (I := I) (M := M) g₀ P (fun i => ?_) hsum
  exact le_of_eq (by ring)


theorem exists_deTurckLieAction_h2_capacity_bound (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) {Λ : ℝ} (hΛ1 : 1 ≤ Λ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          ccTensorBilin (I := I) g₀ T x v w = ccTensorBilin (I := I) g₀ T x w v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδg : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
        {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1)
        (_hP0 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀
          (convexPerturbation (I := I) g₀ T 0 s) x 0 ≤ Λ)
        (_hP1 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀
          (convexPerturbation (I := I) g₀ T 0 s) x 1 ≤ Λ),
        HasCapWin (I := I) (M := M) g₀ (convexPerturbation (I := I) g₀ T 0 s)
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s) g₀ -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g₀ T hδg hδZ
              lieDecompositionQ lieDecompositionEps s) K := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  obtain ⟨KP, hKP_nn, wP⟩ := pairCap (I := I) (M := M) g₀ hδ₀ hΛ1
  obtain ⟨KC, hKC_nn, wC⟩ := curvCap (I := I) (M := M) g₀ hΛ1
  obtain ⟨KQ, hKQ_nn, wQ⟩ := lrQuadCap (I := I) (M := M) g₀ hδ₀ hΛ1
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  set KR : ℕ → ℝ := fun i => 2 * ((1 / 2 : ℝ) ^ 2 * KC i) + 2 * KQ i with hKR_def
  have hKR_nn : ∀ i, 0 ≤ KR i := fun i => by
    have h1 := hKC_nn i; have h2 := hKQ_nn i
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 := by positivity
    simp only [hKR_def]; nlinarith [h1, h2, h3]
  set KE : ℕ → ℝ := fun i => fr ^ 2 * KR i with hKE_def
  have hKE_nn : ∀ i, 0 ≤ KE i := fun i => mul_nonneg (pow_nonneg hfr_nn 2) (hKR_nn i)
  refine ⟨fun i => (-1 : ℝ) ^ 2 * operatorFieldCompositionGridConstant (E := E) 0 0 KP KE i,
    fun i => by
      have := operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKP_nn hKE_nn i
      nlinarith [this], ?_⟩
  intro T hTsymm δ hδ_le hδ0 hδg hδZ s hs hP0 hP1
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  set P : SmoothCcTensor g₀ 0 2 := convexPerturbation (I := I) g₀ T 0 s with hP_def
  have hPeq : P = s • T := by
    rw [hP_def, convexPerturbation, smul_zero, zero_add]
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s).inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδg hδZ hsmem y v w
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδg hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith only [hs1] : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
      ring
    rwa [heq] at hraw
  have hcurv : ((-(s / 2) : ℝ)) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ T =
      ((-(1 / 2) : ℝ)) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ P := by
    rw [hPeq, curvSmul (I := I) (M := M) g₀ T s, smul_smul]
    congr 1
    ring
  have hCw : HasCapWin (I := I) (M := M) g₀ P
      (((-(s / 2) : ℝ)) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ T)
      (fun i => (1 / 2 : ℝ) ^ 2 * KC i) := by
    refine capCongr (I := I) (M := M) g₀ P hcurv ?_
    refine capMono (I := I) (M := M) g₀ P (fun i => ?_)
      (capSmul (I := I) (M := M) g₀ P ((-(1 / 2) : ℝ)) (wC P hP0 hP1))
    have := hKC_nn i
    nlinarith [this]
  have hQw : HasCapWin (I := I) (M := M) g₀ P
      (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s)) KQ :=
    wQ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s) P htie hδ_le hδ0 hδP hP0 hP1
  have hR4 : HasCapWin (I := I) (M := M) g₀ P
      (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g₀ T hδg hδZ s) KR := by
    refine capCongr (I := I) (M := M) g₀ P
      (deTurckLieCovariantDerivativeRemainderTensor_eq (I := I) (M := M) g₀ T hδg hδZ s) ?_
    exact capSub (I := I) (M := M) g₀ P hCw hQw
  have hExt : HasCapWin (I := I) (M := M) g₀ P
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieCovariantDerivativePairTracePermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g₀ T hδg hδZ s))) KE :=
    capDdc (I := I) (M := M) g₀ P deTurckLieCovariantDerivativePairTracePermutation
      (capIter (I := I) (M := M) g₀ P 2 hR4)
  have hPw : HasCapWin (I := I) (M := M) g₀ P
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s)) KP :=
    wP (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s) P htie hδ_le hδ0 hδP hP0 hP1
  refine capCongr (I := I) (M := M) g₀ P
    (lieCov_residual (I := I) (M := M) g₀ T hδ_lt hδg hδZ hTsymm hs) ?_
  exact capSmul (I := I) (M := M) g₀ P (-1 : ℝ)
    (capApp (I := I) (M := M) g₀ P _ _ hKP_nn hKE_nn hPw hExt)


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma extSub (g₀ : SmoothRiemannianMetric I M) (X Y : SmoothCcTensor g₀ 0 4) :
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 (X - Y) =
      Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X -
        Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 Y := by
  have hrec : ∀ Z : SmoothCcTensor g₀ 0 4,
      Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 Z =
        OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 5 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 4 Z) :=
    fun _ => rfl
  rw [hrec, hrec, hrec,
    DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.slotExtend_sub,
    DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.slotExtend_sub]


private lemma lieCovJet_norm_sub_bound
    {V : Type*} [SeminormedAddCommGroup V]
    (A B : V) {KA KB c H J L : ℝ}
    (hA : ‖A‖ ^ 2 ≤ KA * J)
    (hB : ‖B‖ ^ 2 ≤ KB * (1 + L ^ 2) * J)
    (hL : L ^ 2 = c * H) :
    ‖B - A‖ ^ 2 ≤ (2 * KB + 2 * KA + 2 * KB * c * H) * J := by
  have hsq := norm_sub_sq_le_two_sq
    (norm_nonneg (B - A)) (norm_nonneg B) (norm_nonneg A) (norm_sub_le B A)
  refine hsq.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2))).trans (le_of_eq ?_))
  rw [hL]
  ring


theorem exists_deTurckLieAction_jet_bound (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K0 K2 : ℕ → ℝ, (∀ i, 0 ≤ K0 i) ∧ (∀ i, 0 ≤ K2 i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          ccTensorBilin (I := I) g₀ T x v w =
            ccTensorBilin (I := I) g₀ T x w v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδg : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
        {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1)
        (_hP0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          ((convexPerturbation (I := I) g₀ T 0 s).toSection x) ≤ 1)
        (i : ℕ),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s) g₀ -
              deTurckLieTopOrderPairingFamily (I := I) (M := M) g₀ T hδg hδZ
                lieDecompositionQ lieDecompositionEps s)‖ ^ 2 ≤
          (K0 i + K2 i * ∑ j ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (1 + j)
                (convexPerturbation (I := I) g₀ T 0 s)‖ ^ 2) *
            (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
                (convexPerturbation (I := I) g₀ T 0 s)‖ ^ 2) := by
  classical
  obtain ⟨KP, hKP_nn, wP⟩ := DifferentialGeometry.Analysis.Sobolev.pairMark (I := I) (M := M) g₀ hδ₀
  obtain ⟨KC, hKC_nn, wC⟩ := DifferentialGeometry.Analysis.Sobolev.curvMark (I := I) (M := M) g₀
  obtain ⟨KQ, hKQ_nn, wQ⟩ := DifferentialGeometry.Analysis.Sobolev.lrQuadMark (I := I) (M := M) g₀ hδ₀
  obtain ⟨K0A, hK0A_nn, hjet0⟩ := markedGridWindow_zeroOrder_jet_bound (I := I) (M := M) g₀
  obtain ⟨K0B, hK0B_nn, hjet⟩ := markedGridWindow_jet_bound (I := I) (M := M) g₀
  obtain ⟨cg, hcg_nn, hcg⟩ := gradCapLin (I := I) (M := M) hDim g₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  set KEA : ℕ → ℝ := fun i => fr ^ 2 * ((-(1 / 2 : ℝ)) ^ 2 * KC i) with hKEA_def
  have hKEA_nn : ∀ i, 0 ≤ KEA i := fun i =>
    mul_nonneg (pow_nonneg hfr_nn 2) (mul_nonneg (sq_nonneg _) (hKC_nn i))
  set KEB : ℕ → ℝ := fun i => fr ^ 2 * KQ i with hKEB_def
  have hKEB_nn : ∀ i, 0 ≤ KEB i := fun i =>
    mul_nonneg (pow_nonneg hfr_nn 2) (hKQ_nn i)
  set KAr : ℕ → ℝ := operatorFieldCompositionGridConstant (E := E) 0 0 KP KEA with hKAr_def
  have hKAr_nn : ∀ i, 0 ≤ KAr i := fun i =>
    operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKP_nn hKEA_nn i
  set KBr : ℕ → ℝ := operatorFieldCompositionGridConstant (E := E) 0 0 KP KEB with hKBr_def
  have hKBr_nn : ∀ i, 0 ≤ KBr i := fun i =>
    operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKP_nn hKEB_nn i
  refine ⟨fun i => 2 * (KBr i * K0B i) + 2 * (KAr i * K0A i),
    fun i => 2 * (KBr i * K0B i) * cg,
    fun i => by
      have h1 : (0 : ℝ) ≤ KBr i * K0B i := mul_nonneg (hKBr_nn i) (hK0B_nn i)
      have h2 : (0 : ℝ) ≤ KAr i * K0A i := mul_nonneg (hKAr_nn i) (hK0A_nn i)
      exact add_nonneg (mul_nonneg (by norm_num) h1) (mul_nonneg (by norm_num) h2),
    fun i => by
      have h1 : (0 : ℝ) ≤ KBr i * K0B i := mul_nonneg (hKBr_nn i) (hK0B_nn i)
      exact mul_nonneg (mul_nonneg (by norm_num) h1) hcg_nn, ?_⟩
  intro T hTsymm δ hδ_le hδ0 hδg hδZ s hs hP0 i
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  set P : SmoothCcTensor g₀ 0 2 := convexPerturbation (I := I) g₀ T 0 s with hP_def
  have hPeq : P = s • T := by
    rw [hP_def, convexPerturbation, smul_zero, zero_add]
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s).inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδg hδZ hsmem y v w
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδg hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith only [hs1] : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
      ring
    rwa [heq] at hraw
  have hcurv : ((-(s / 2) : ℝ)) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ T =
      ((-(1 / 2) : ℝ)) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ P := by
    rw [hPeq, curvSmul (I := I) (M := M) g₀ T s, smul_smul]
    congr 1
    ring
  have hAw : HasMarkedGridWindow (I := I) (M := M) g₀ P
      (((-(1 / 2) : ℝ)) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ P) 0
      (fun i => (-(1 / 2 : ℝ)) ^ 2 * KC i) :=
    hasMarkedGridWindow_smul (I := I) (M := M) g₀ P ((-(1 / 2) : ℝ)) (wC P (fun x => hP0 x))
  have hBw : HasMarkedGridWindow (I := I) (M := M) g₀ P
      (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s)) 2 KQ :=
    wQ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s) P htie hδ_le hδ0 hδP
  have hPw : HasMarkedGridWindow (I := I) (M := M) g₀ P
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s)) 0 KP :=
    wP (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s) P htie hδ_le hδ0 hδP
  have hTermA : HasMarkedGridWindow (I := I) (M := M) g₀ P
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s))
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (((-(1 / 2) : ℝ)) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ P)))) 0 KAr := by
    exact hasMarkedGridWindow_operatorFieldComp (I := I) (M := M) g₀ P _ _ hKP_nn hKEA_nn hPw
      (hasMarkedGridWindow_domainReindex (I := I) (M := M) g₀ P deTurckLieCovariantDerivativePairTracePermutation
        (hasMarkedGridWindow_slotExtendIter (I := I) (M := M) g₀ P 2 hAw))
  have hTermB : HasMarkedGridWindow (I := I) (M := M) g₀ P
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s))
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s))))) 2 KBr := by
    exact hasMarkedGridWindow_operatorFieldComp (I := I) (M := M) g₀ P _ _ hKP_nn hKEB_nn hPw
      (hasMarkedGridWindow_domainReindex (I := I) (M := M) g₀ P deTurckLieCovariantDerivativePairTracePermutation
        (hasMarkedGridWindow_slotExtendIter (I := I) (M := M) g₀ P 2 hBw))
  have hres :
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s) g₀ -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g₀ T hδg hδZ
          lieDecompositionQ lieDecompositionEps s =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s))
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s)))) -
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s))
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (((-(1 / 2) : ℝ)) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ P))) := by
    have hres0 :
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s) g₀ -
          deTurckLieTopOrderPairingFamily (I := I) (M := M) g₀ T hδg hδZ
            lieDecompositionQ lieDecompositionEps s =
          (-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδg hδZ s))
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieCovariantDerivativePairTracePermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g₀ T hδg hδZ s))) :=
      lieCov_residual (I := I) (M := M) g₀ T hδ_lt hδg hδZ hTsymm hs
    rw [hres0, deTurckLieCovariantDerivativeRemainderTensor_eq (I := I) (M := M) g₀ T hδg hδZ s, hcurv,
      extSub (I := I) (M := M) g₀,
      DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongr_sub,
      OperatorField.ccOperatorFieldComp_sub_right, neg_smul, one_smul, neg_sub]
  set H3 : ℝ := ∑ j ∈ Finset.range 3,
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (1 + j) P‖ ^ 2 with hH3_def
  have hH3_nn : 0 ≤ H3 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  set Λ₁ : ℝ := Real.sqrt (cg * H3) with hΛ₁_def
  have hΛ₁0 : 0 ≤ Λ₁ := Real.sqrt_nonneg _
  have hΛ₁sq : Λ₁ ^ 2 = cg * H3 := Real.sq_sqrt (mul_nonneg hcg_nn hH3_nn)
  have hcap : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Λ₁ ^ 2 := by
    intro x
    rw [hΛ₁sq]
    exact hcg P x
  have hsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
      (P.toSection x) ≤ (1 : ℝ) ^ 2 := by
    intro x; rw [one_pow]; exact hP0 x
  have hbA := hjet0 P hP0 _ hKAr_nn hTermA i
  have hbB := hjet P (Λ₀ := 1) zero_le_one (le_refl _) hΛ₁0 hsup hcap _ hKBr_nn hTermB i
  rw [hres, iteratedCovGrad_sub]
  exact lieCovJet_norm_sub_bound _ _ hbA
    (by simpa only [one_pow, one_mul, mul_one, mul_assoc] using hbB) hΛ₁sq


end DifferentialGeometry.Analysis.Spectral

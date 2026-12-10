module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.TermJets
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.PalatiniMarked
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.TopOrderH3Bounds
public import DifferentialGeometry.Geometry.Comparison.MetricPerturbationBounds
import all DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LinearizedCoreIdentity

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le riemannianFiberNormSq_zero)
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients
open DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private lemma half_sq_three_term_le
    {x y q : ℝ} (hq : 0 ≤ q)
    (hx : x ≤ 2 * y + 2 * q) (hy : y ≤ 2 * q + 2 * q) :
    (1 / 2 : ℝ) ^ 2 * x ≤ 3 * q := by
  nlinarith

private lemma lieCovJet_two_term_window_bound
    {a b A B W : ℝ} (ha : a ≤ A * W) (hb : b ≤ B * W) :
    2 * a + 2 * b ≤ (2 * A + 2 * B) * W := by
  refine (add_le_add
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))).trans (le_of_eq ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma sieSplit (g₀ g₁ : SmoothRiemannianMetric I M) (s : ℕ) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
  have h := Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.metricComparisonEndomorphismField_diff_split
    (I := I) (M := M) g₀ g₁
  have hsub : metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ =
      metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ -
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ := by
    rw [h]; abel
  rw [hsub, DeTurckVectorField.EndomorphismInsertion.slotInsertEndoCc_sub]
  abel

omit [I.Boundaryless] in
private theorem endoAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (s : ℕ) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x
            ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
          C i * Analysis.Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  choose Sid hSid_nn hSid using
    (fun i : ℕ => Analysis.Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀
      (s + 1) ((s + 1) + i)
      (iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))))
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => 2 * (fr ^ s * Cb i) + 2 * Sid i, fun i => by
    have h1 : (0 : ℝ) ≤ fr ^ s * Cb i := mul_nonneg (pow_nonneg hfr_nn s) (hCb_nn i)
    have h2 := hSid_nn i
    linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ i x
  have hbnn := GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  have hone : (1 : ℝ) ≤ Analysis.Sobolev.antidiagonalTupleGridWindow
      (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) :=
    Analysis.Sobolev.one_le_antidiagonalTupleGridWindow _ hbnn (by omega)
  rw [sieSplit (I := I) (M := M) g₀ g₁ s, iteratedCovGrad_add]
  rw [show ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) +
      iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) =
      (iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x +
        (iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x
      from by rw [SmoothCcTensor.toSection_add]; rfl]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x _ _) ?_
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x
      ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
      (fr ^ s * Cb i) * Analysis.Sobolev.antidiagonalTupleGridWindow
        (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ s
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) i x
    have h2 := hCb g₁ P htie hδ_le hδ0 hδ i x
    have hgrideq : (∑ n ∈ Finset.range (i + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
        Combinatorics.compositionGrid (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) i := rfl
    rw [hgrideq] at h2
    have hgw : Combinatorics.compositionGrid (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) i ≤
        Analysis.Sobolev.antidiagonalTupleGridWindow (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) :=
      Analysis.Sobolev.antidiagonalTupleGrid_le_window _ hbnn (by omega)
    calc riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x
            ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        ≤ fr ^ s * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := h1
      _ ≤ fr ^ s * (Cb i * Combinatorics.compositionGrid
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) i) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hfr_nn s)
      _ ≤ fr ^ s * (Cb i * Analysis.Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgw (hCb_nn i))
            (pow_nonneg hfr_nn s)
      _ = (fr ^ s * Cb i) * Analysis.Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by ring
  have hB : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x
      ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) ≤
      Sid i * Analysis.Sobolev.antidiagonalTupleGridWindow
        (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) :=
    le_trans (hSid i x) (le_mul_of_one_le_right (hSid_nn i) hone)
  exact lieCovJet_two_term_window_bound hA hB

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma clSplit (g₀ : SmoothRiemannianMetric I M) :
    ∃ Z : SmoothCcTensor g₀ 3 3, ∀ g₁ : SmoothRiemannianMetric I M,
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁ =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3 (permCoeff (I := I) (M := M) g₀ RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation)
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 2
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) Z) :=
  ⟨_, fun _ => rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma connectionDifferenceLowOrderOperator_eq_comparison
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁ =
      DifferentialGeometry.Geometry.Comparison.connectionDifferenceLowOrderOperator
        (I := I) (M := M) g₀ g₁ := by
  rw [DifferentialGeometry.Geometry.Comparison.connectionDifferenceLowOrderOperator]
  rw [connectionDifferenceLowOrderOperator_eq_permCoeff_comp_slotInsertEndoCc]

omit [I.Boundaryless] in
private theorem clAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + i) x
            ((iteratedCovGrad (I := I) g₀ 3 3 i
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C i * Analysis.Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
  obtain ⟨C, hC_nn, hC⟩ :=
    DifferentialGeometry.Geometry.Comparison.connectionDifferenceLowOrderOperator_covariantJet_bound
      (I := I) (M := M) g₀ hδ₀
  refine ⟨C, hC_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ i x
  rw [connectionDifferenceLowOrderOperator_eq_comparison (I := I) (M := M) g₀ g₁]
  exact hC g₁ P htie hδ0 hδ_le hδ i x

omit [I.Boundaryless] in
theorem exists_ricciCovariantDerivativeConnectionDifferenceLowOrder_capWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) {Λ : ℝ} (hΛ1 : 1 ≤ Λ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hP0 : ∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ Λ)
        (_hP1 : ∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 ≤ Λ),
        GridWindow.HasCapWin (I := I) (M := M) g₀ P
          (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g₀ g₁ P) K := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  obtain ⟨Ccl, hCcl_nn, hcl⟩ := clAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀
  obtain ⟨Ce1, hCe1_nn, hce1⟩ := endoAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀ 1
  choose SA hSA_nn hSA using
    (fun i : ℕ => Analysis.Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (4 + i)
      (iteratedCovGrad (I := I) g₀ 4 4 i (permCoeff (I := I) (M := M) g₀ Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation)))
  choose SM hSM_nn hSM using
    (fun i : ℕ => Analysis.Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 6 (2 + i)
      (iteratedCovGrad (I := I) g₀ 6 2 i (Tensor.CovGrad.Metric.MovingPairTrace.movingMetricPairTraceOperator (I := I) (M := M) g₀ g₀)))
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  set KCov : ℕ → ℝ := fun i => Ccl (i + 1) * CovariantJet.antidiagonalTupleGridWindowShiftConstant Λ (i + 1) with hKCov_def
  have hKCov_nn : ∀ i, 0 ≤ KCov i := fun i =>
    mul_nonneg (hCcl_nn (i + 1)) (CovariantJet.antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  set KDag : ℕ → ℝ := GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 SA KCov with hKDag_def
  have hKDag_nn : ∀ i, 0 ≤ KDag i := fun i =>
    GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hSA_nn hKCov_nn i
  set KG : ℕ → ℝ := GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 KDag (fun _ => Λ) with hKG_def
  have hKG_nn : ∀ i, 0 ≤ KG i := fun i =>
    GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKDag_nn (fun _ => hΛ0) i
  set KX : ℕ → ℝ := fun i => fr ^ 2 * KG i with hKX_def
  have hKX_nn : ∀ i, 0 ≤ KX i := fun i => mul_nonneg (pow_nonneg hfr_nn 2) (hKG_nn i)
  set KRK : ℕ → ℝ := GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 SM KX with hKRK_def
  have hKRK_nn : ∀ i, 0 ≤ KRK i := fun i =>
    GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hSM_nn hKX_nn i
  set KE1 : ℕ → ℝ := fun i => Ce1 i * CovariantJet.antidiagonalTupleGridWindowShiftConstant Λ (i + 1) with hKE1_def
  have hKE1_nn : ∀ i, 0 ≤ KE1 i := fun i =>
    mul_nonneg (hCe1_nn i) (CovariantJet.antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  set KMo : ℕ → ℝ := GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 KRK KE1 with hKMo_def
  have hKMo_nn : ∀ i, 0 ≤ KMo i := fun i =>
    GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKRK_nn hKE1_nn i
  refine ⟨fun i => 2 * KMo i + 2 * KMo i, fun i => by have := hKMo_nn i; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hP0 hP1
  have hA : GridWindow.HasCapWin (I := I) (M := M) g₀ P
      (permCoeff (I := I) (M := M) g₀ Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) SA :=
    GridWindow.capOfBnd (I := I) (M := M) g₀ P _ hSA_nn (fun i x => hSA i x)
  have hM : GridWindow.HasCapWin (I := I) (M := M) g₀ P
      (Tensor.CovGrad.Metric.MovingPairTrace.movingMetricPairTraceOperator (I := I) (M := M) g₀ g₀) SM :=
    GridWindow.capOfBnd (I := I) (M := M) g₀ P _ hSM_nn (fun i x => hSM i x)
  have hCov : GridWindow.HasCapWin (I := I) (M := M) g₀ P
      (covGrad (I := I) (M := M) g₀ 3 3 (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁)) KCov := by
    refine GridWindow.capOfTerm (I := I) (M := M) g₀ P hΛ1 hP0 hP1 _
      (fun i => hCcl_nn (i + 1)) (fun i y => ?_)
    rw [Analysis.Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 3 3 i
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁) y]
    refine le_trans (hcl g₁ P htie hδ_le hδ0 hδ (i + 1) y) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCcl_nn (i + 1))
    exact Analysis.Sobolev.antidiagonalTupleGridWindow_mono _
      (GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) (by omega)
  have hDag : GridWindow.HasCapWin (I := I) (M := M) g₀ P
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁) KDag :=
    GridWindow.capApp (I := I) (M := M) g₀ P _ _ hSA_nn hKCov_nn hA hCov
  have hDP : GridWindow.HasCapWin (I := I) (M := M) g₀ P
      (covGrad (I := I) (M := M) g₀ 0 2 P) (fun _ => Λ) :=
    GridWindow.capOfDP (I := I) (M := M) g₀ P hΛ1 hP1
  have hG : GridWindow.HasCapWin (I := I) (M := M) g₀ P
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁)
        (covGrad (I := I) (M := M) g₀ 0 2 P)) KG :=
    GridWindow.capApp (I := I) (M := M) g₀ P _ _ hKDag_nn (fun _ => hΛ0) hDag hDP
  have hE1 : GridWindow.HasCapWin (I := I) (M := M) g₀ P
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) KE1 := by
    refine GridWindow.capOfTerm (I := I) (M := M) g₀ P hΛ1 hP0 hP1 _ hCe1_nn (fun i y => ?_)
    refine le_trans (hce1 g₁ P htie hδ_le hδ0 hδ i y) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCe1_nn i)
    exact Analysis.Sobolev.antidiagonalTupleGridWindow_mono _
      (GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) (by omega)
  have hMono : ∀ σ : Equiv.Perm (Fin 4),
      GridWindow.HasCapWin (I := I) (M := M) g₀ P
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g₀ g₁
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁)
            (covGrad (I := I) (M := M) g₀ 0 2 P)) σ) KMo := by
    intro σ
    have hRK : GridWindow.HasCapWin (I := I) (M := M) g₀ P
        (RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₀
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁)
            (covGrad (I := I) (M := M) g₀ 0 2 P)) σ) KRK := by
      refine GridWindow.capCongr (I := I) (M := M) g₀ P
        (RicciDeTurck.Remainder.ResidualField.GridWindow.decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp (I := I) (M := M) g₀ g₀
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁)
            (covGrad (I := I) (M := M) g₀ 0 2 P)) σ) ?_
      exact GridWindow.capApp (I := I) (M := M) g₀ P _ _ hSM_nn hKX_nn hM
        (GridWindow.capDdc (I := I) (M := M) g₀ P DeTurckLie.Kernel.pairTraceSlotPermutation
          (GridWindow.capIter (I := I) (M := M) g₀ P 2
            (GridWindow.capDdc0 (I := I) (M := M) g₀ P _ hG)))
    exact GridWindow.capApp (I := I) (M := M) g₀ P _ _ hKRK_nn hKE1_nn hRK hE1
  exact GridWindow.capSub (I := I) (M := M) g₀ P (hMono Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) (hMono DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma sieZero (g₀ : SmoothRiemannianMetric I M) (s : ℕ) :
    covGrad (I := I) (M := M) g₀ (s + 1) (s + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [covGrad_toSection_apply_eval (I := I) (M := M) g₀ (s + 1) (s + 1)
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ s
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) x D m]
  rw [Tensor.CovGrad.OperatorField.Calculus.tensorCovDerivAt_slotInsertEndoCc_eq (I := I) (M := M) g₀ s
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x (m 0)]
  rw [show ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))) =
      (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from by
    apply ContinuousLinearMap.ext
    intro w
    rw [zero_apply]
    obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I)
      (F := E) (V := fun y : M => TangentSpace I y) (n := (⊤ : ℕ∞)) x w
    rw [← hY]
    exact endoCovariantDerivative_fullRaised_self_eq_zero (I := I) (M := M) g₀ Y x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))]
  rw [show SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x
        (0 : TangentSpace I x →L[ℝ] TangentSpace I x) = 0 from by
    rw [show (0 : TangentSpace I x →L[ℝ] TangentSpace I x) =
        (0 : ℝ) • (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from (zero_smul ℝ _).symm,
      slotInsertEndoFib_smul_left, zero_smul]]
  simp [SmoothCcTensor.toSection_zero]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma iteratedCovGradSm (g₀ : SmoothRiemannianMetric I M) (r c j : ℕ) (k : ℝ)
    (X : SmoothCcTensor g₀ r c) :
    iteratedCovGrad (I := I) g₀ r c j (k • X) =
      k • iteratedCovGrad (I := I) g₀ r c j X := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih => rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_smul]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem clExact (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C i * Combinatorics.compositionGrid
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
  obtain ⟨C, hC_nn, hC⟩ :=
    DifferentialGeometry.Geometry.Comparison.connectionDifferenceLowOrderOperator_covariantJetGrid_bound
      (I := I) (M := M) g₀ hδ₀
  refine ⟨C, hC_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ i x
  rw [connectionDifferenceLowOrderOperator_eq_comparison (I := I) (M := M) g₀ g₁]
  exact hC g₁ P htie hδ_le hδ0 hδ i x

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem clCovMk (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hP0 : ∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ 1),
        GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
          (covGrad (I := I) (M := M) g₀ 3 3 (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁)) 1 K := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := clExact (I := I) (M := M) g₀ hδ₀
  refine ⟨fun i => C i * Combinatorics.compositionGridCount (i + 1), fun i =>
    mul_nonneg (hC_nn i) (Combinatorics.compositionGridCount_nonneg _), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hP0
  refine GridWindow.hasMarkedGridWindow_of_antidiagonalTupleGrid_bound (I := I) (M := M) g₀ P hP0 _ hC_nn (fun i x => ?_)
  rw [Analysis.Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 3 3 i
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁) x]
  exact hC g₁ P htie hδ_le hδ0 hδ i x

omit [I.Boundaryless] in
theorem exists_ricciCovariantDerivativeConnectionDifferenceLowOrder_markWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hP0 : ∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ 1),
        GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
          (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g₀ g₁ P) 2 K := by
  classical
  obtain ⟨KCov, hKCov_nn, hcov⟩ := clCovMk (I := I) (M := M) g₀ hδ₀
  obtain ⟨Ce1, hCe1_nn, hce1⟩ := endoAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀ 1
  choose SA hSA_nn hSA using
    (fun i : ℕ => Analysis.Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (4 + i)
      (iteratedCovGrad (I := I) g₀ 4 4 i (permCoeff (I := I) (M := M) g₀ Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation)))
  choose SM hSM_nn hSM using
    (fun i : ℕ => Analysis.Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 6 (2 + i)
      (iteratedCovGrad (I := I) g₀ 6 2 i (Tensor.CovGrad.Metric.MovingPairTrace.movingMetricPairTraceOperator (I := I) (M := M) g₀ g₀)))
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  set KDag : ℕ → ℝ := GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 SA KCov with hKDag_def
  have hKDag_nn : ∀ i, 0 ≤ KDag i := fun i =>
    GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hSA_nn hKCov_nn i
  set KG : ℕ → ℝ := GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 KDag (fun _ => 1) with hKG_def
  have hKG_nn : ∀ i, 0 ≤ KG i := fun i =>
    GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKDag_nn (fun _ => zero_le_one) i
  set KX : ℕ → ℝ := fun i => fr ^ 2 * KG i with hKX_def
  have hKX_nn : ∀ i, 0 ≤ KX i := fun i => mul_nonneg (pow_nonneg hfr_nn 2) (hKG_nn i)
  set KRK : ℕ → ℝ := GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 SM KX with hKRK_def
  have hKRK_nn : ∀ i, 0 ≤ KRK i := fun i =>
    GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hSM_nn hKX_nn i
  set KMo : ℕ → ℝ := GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 KRK Ce1 with hKMo_def
  have hKMo_nn : ∀ i, 0 ≤ KMo i := fun i =>
    GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hKRK_nn hCe1_nn i
  refine ⟨fun i => 2 * KMo i + 2 * KMo i, fun i => by have := hKMo_nn i; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hP0
  have hA : GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
      (permCoeff (I := I) (M := M) g₀ Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) 0 SA :=
    GridWindow.hasMarkedGridWindow_of_pointwise_bound (I := I) (M := M) g₀ P _ hSA_nn (fun i x => hSA i x)
  have hM : GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
      (Tensor.CovGrad.Metric.MovingPairTrace.movingMetricPairTraceOperator (I := I) (M := M) g₀ g₀) 0 SM :=
    GridWindow.hasMarkedGridWindow_of_pointwise_bound (I := I) (M := M) g₀ P _ hSM_nn (fun i x => hSM i x)
  have hCov : GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
      (covGrad (I := I) (M := M) g₀ 3 3 (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁)) 1 KCov :=
    hcov g₁ P htie hδ_le hδ0 hδ hP0
  have hDag : GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁) 1 KDag :=
    GridWindow.hasMarkedGridWindow_operatorFieldComp (I := I) (M := M) g₀ P _ _ hSA_nn hKCov_nn hA hCov
  have hDP : GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
      (covGrad (I := I) (M := M) g₀ 0 2 P) 1 (fun _ => 1) :=
    GridWindow.hasMarkedGridWindow_covariantDerivative_base (I := I) (M := M) g₀ P
  have hG : GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁)
        (covGrad (I := I) (M := M) g₀ 0 2 P)) 2 KG :=
    GridWindow.hasMarkedGridWindow_operatorFieldComp (I := I) (M := M) g₀ P _ _ hKDag_nn (fun _ => zero_le_one) hDag hDP
  have hE1 : GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) 0 Ce1 :=
    GridWindow.hasMarkedGridWindow_of_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ P _ (fun i y => hce1 g₁ P htie hδ_le hδ0 hδ i y)
  have hMono : ∀ σ : Equiv.Perm (Fin 4),
      GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g₀ g₁
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁)
            (covGrad (I := I) (M := M) g₀ 0 2 P)) σ) 2 KMo := by
    intro σ
    have hRK : GridWindow.HasMarkedGridWindow (I := I) (M := M) g₀ P
        (RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₀
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁)
            (covGrad (I := I) (M := M) g₀ 0 2 P)) σ) 2 KRK := by
      refine GridWindow.hasMarkedGridWindow_congr (I := I) (M := M) g₀ P
        (RicciDeTurck.Remainder.ResidualField.GridWindow.decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp (I := I) (M := M) g₀ g₀
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g₀ g₁)
            (covGrad (I := I) (M := M) g₀ 0 2 P)) σ) ?_
      exact GridWindow.hasMarkedGridWindow_operatorFieldComp (I := I) (M := M) g₀ P _ _ hSM_nn hKX_nn hM
        (GridWindow.hasMarkedGridWindow_domainReindex (I := I) (M := M) g₀ P DeTurckLie.Kernel.pairTraceSlotPermutation
          (GridWindow.hasMarkedGridWindow_slotExtendIter (I := I) (M := M) g₀ P 2
            (GridWindow.hasMarkedGridWindow_covariantDomainReindex (I := I) (M := M) g₀ P _ hG)))
    exact GridWindow.hasMarkedGridWindow_operatorFieldComp (I := I) (M := M) g₀ P _ _ hKRK_nn hCe1_nn hRK hE1
  exact GridWindow.hasMarkedGridWindow_sub (I := I) (M := M) g₀ P (hMono Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) (hMono DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)

theorem exists_ricciCovariantDerivativeConnectionDifferenceLowOrder_covariantJetNormSq_bound (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K0 K2 : ℕ → ℝ, (∀ i, 0 ≤ K0 i) ∧ (∀ i, 0 ≤ K2 i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hP0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          (P.toSection x) ≤ 1)
        (i : ℕ),
        ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g₀ g₁ P)‖ ^ 2 ≤
          (K0 i + K2 i * ∑ j ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g₀ 0 2 (1 + j) P‖ ^ 2) *
            (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨KA, hKA_nn, hDA⟩ := exists_ricciCovariantDerivativeConnectionDifferenceLowOrder_markWindow (I := I) (M := M) g₀ hδ₀
  obtain ⟨K0', hK0'_nn, hjet⟩ := GridWindow.markedGridWindow_jet_bound (I := I) (M := M) g₀
  obtain ⟨cg, hcg_nn, hcg⟩ := GridWindow.gradCapLin (I := I) (M := M) hDim g₀
  refine ⟨fun i => KA i * K0' i, fun i => KA i * K0' i * cg,
    fun i => mul_nonneg (hKA_nn i) (hK0'_nn i),
    fun i => mul_nonneg (mul_nonneg (hKA_nn i) (hK0'_nn i)) hcg_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hP0 i
  set H3 : ℝ := ∑ j ∈ Finset.range 3,
    ‖iteratedCovGrad (I := I) g₀ 0 2 (1 + j) P‖ ^ 2 with hH3_def
  have hH3_nn : 0 ≤ H3 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  set Λ₁ : ℝ := Real.sqrt (cg * H3) with hΛ₁_def
  have hΛ₁0 : 0 ≤ Λ₁ := Real.sqrt_nonneg _
  have hΛ₁sq : Λ₁ ^ 2 = cg * H3 := Real.sq_sqrt (mul_nonneg hcg_nn hH3_nn)
  have hcap : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
      ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Λ₁ ^ 2 := by
    intro x
    rw [hΛ₁sq]
    exact hcg P x
  have hsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
      (P.toSection x) ≤ (1 : ℝ) ^ 2 := by
    intro x; rw [one_pow]; exact hP0 x
  have hgb : ∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ 1 := by
    intro x
    simpa [GridWindow.covariantJetFiberNormSqGrid] using hP0 x
  have hres := hjet P (Λ₀ := 1) zero_le_one (le_refl _) hΛ₁0 hsup hcap
    (ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g₀ g₁ P) hKA_nn
    (hDA g₁ P htie hδ_le hδ0 hδ hgb) i
  refine hres.trans (le_of_eq ?_)
  rw [hΛ₁sq]
  ring

end DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action

end

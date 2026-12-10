module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.RadiusFreeDifference
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.RadiusFree
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma l1IteratedCovGradSmul (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    CovariantGradient.iteratedCovGrad (I := I) g r s j (c • w) = c • CovariantGradient.iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [CovariantGradient.iteratedCovGrad_zero]
  | succ j ih => rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_succ, ih, CovariantGradient.covGrad_smul]

omit [I.Boundaryless] in
theorem pureAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Kp : ℕ → ℝ, (∀ l, 0 ≤ Kp l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
          Kp l * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (l + 1) := by
  classical
  set Φ : SmoothCcTensor g₀ 4 2 := cometricDoubleTraceField (I := I) g₀ 2 with hΦ_def
  obtain ⟨C_base, hC_base_nn, hC_base⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  have hSΦ_ex : ∀ i : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i Φ).toSection x) ≤ K :=
    fun i => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i Φ)
  choose SΦ hSΦ_nn hSΦ using hSΦ_ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  set KW : ℕ → ℝ := fun q => fr ^ 3 * C_base q with hKW_def
  have hKW_nn : ∀ q, 0 ≤ KW q := fun q => mul_nonneg (pow_nonneg hfr_nn 3) (hC_base_nn q)
  refine ⟨fun l => 2 * SΦ l + 2 * GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 SΦ KW l,
    fun l => by
      have h1 := hSΦ_nn l
      have h2 := GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hSΦ_nn hKW_nn l
      linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ l x
  set bP : ℕ → ℝ := GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x with hbP_def
  have hbP_nn : ∀ j, 0 ≤ bP j := GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  have hone : (1 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow bP (l + 1) :=
    Sobolev.one_le_antidiagonalTupleGridWindow bP hbP_nn (by omega)
  set W : SmoothCcTensor g₀ 4 4 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) with hW_def
  have hΦw : ∀ (i' : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i' Φ).toSection y) ≤
        SΦ i' * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (i' + 0 + 1) := by
    intro i' y
    have hy : (1 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow
        (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (i' + 0 + 1) :=
      Sobolev.one_le_antidiagonalTupleGridWindow _
        (GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) (by omega)
    exact le_trans (hSΦ i' y) (le_mul_of_one_le_right (hSΦ_nn i') hy)
  have hWw : ∀ (q : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W).toSection y) ≤
        KW q * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (q + 0 + 1) := by
    intro q y
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 3
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) q y
    have h2 := hC_base g₁ P htie hδ_le hδ0 hδ q y
    have hgrideq : (∑ m ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple m q,
          ∏ k : Fin m, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e k) y
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e k) P).toSection y)) =
        Combinatorics.compositionGrid (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) q := rfl
    rw [hgrideq] at h2
    have hgw : Combinatorics.compositionGrid
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) q ≤
        Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (q + 0 + 1) :=
      Sobolev.antidiagonalTupleGrid_le_window _
        (GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) (by omega)
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) y
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W).toSection y)
        ≤ fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) y
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection y) := h1
      _ ≤ fr ^ 3 * (C_base q * Combinatorics.compositionGrid
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) q) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hfr_nn 3)
      _ ≤ fr ^ 3 * (C_base q * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (q + 0 + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgw (hC_base_nn q)) (pow_nonneg hfr_nn 3)
      _ = KW q * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (q + 0 + 1) := by rw [hKW_def]; ring
  have hB := GridWindow.operatorFieldComposition_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ (p := 4) (a := 4) (b := 2) 0 0 Φ W P
    hSΦ_nn hKW_nn hΦw hWw l x
  have hid : Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁ =
      Φ + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W := by
    have h := cometricDoubleTraceCoefficient_eq_doubleTrace_add_ccOperatorFieldComp (I := I) g₀ g₁
    simpa only [Φ, W] using h
  rw [hid, iteratedCovGrad_add]
  rw [show ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l Φ +
        CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)).toSection x) =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l Φ).toSection x +
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)).toSection x
      from by rw [SmoothCcTensor.toSection_add]; rfl]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 (2 + l) x _ _) ?_
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l Φ).toSection x) ≤ SΦ l := hSΦ l x
  have hAw : SΦ l ≤ SΦ l * Sobolev.antidiagonalTupleGridWindow bP (l + 1) :=
    le_mul_of_one_le_right (hSΦ_nn l) hone
  have hBw : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)).toSection x) ≤
      GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 SΦ KW l *
        Sobolev.antidiagonalTupleGridWindow bP (l + 1) := by
    have hidx : l + 0 + 0 + 1 = l + 1 := by omega
    rw [hbP_def]
    rw [hidx] at hB
    exact hB
  nlinarith only [hA, hAw, hBw]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem fourTrAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Kft : ℕ → ℝ, (∀ n, 0 ≤ Kft n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)).toSection x) ≤
          Kft n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 1) := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    OrderZero.ricciCometricFourTraceCoefficient_fiberNormSq_jet_le_antidiagonalTupleGridSum
      (I := I) (M := M) g₀ hδ₀
  refine ⟨C, hC_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ n x
  have h := hC g₁ P htie hδ_le hδ0 hδ n x
  have hwin : (∑ k ∈ Finset.range (n + 1),
        Combinatorics.compositionGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k) =
      Sobolev.antidiagonalTupleGridWindow
        (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 1) := rfl
  rwa [hwin] at h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem dltcEqPure (g₀ g₁ : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 4)) :
    deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) σ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection, DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply]
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem dltcAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Kp : ℕ → ℝ, (∀ l, 0 ≤ Kp l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (σ : Equiv.Perm (Fin 4)) (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l
              (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ)).toSection x) ≤
          Kp l * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (l + 1) := by
  classical
  obtain ⟨Kp, hKp_nn, hp⟩ := pureAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀
  refine ⟨Kp, hKp_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ σ l x
  rw [dltcEqPure (I := I) (M := M) g₀ g₁ σ,
    DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) σ l x]
  exact hp g₁ P htie hδ_le hδ0 hδ l x

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_antidiagonalTupleGridWindow_bound (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Kr : ℕ → ℝ, (∀ n, 0 ≤ Kr n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n
              (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁)).toSection x) ≤
          Kr n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) := by
  classical
  obtain ⟨Kft, hKft_nn, hft⟩ := fourTrAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kker, hKker_nn, hker⟩ := ricciKerAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀
  refine ⟨fun n => GridWindow.operatorFieldCompositionGridConstant (E := E) 0 1 Kft Kker n,
    fun n => GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) hKft_nn hKker_nn n, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ n x
  have hΦw : ∀ (i' : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i'
            (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)).toSection y) ≤
        Kft i' * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (i' + 0 + 1) := by
    intro i' y
    have h := hft g₁ P htie hδ_le hδ0 hδ i' y
    have hidx : i' + 0 + 1 = i' + 1 := by omega
    rw [hidx]
    exact h
  have hWw : ∀ (l : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)).toSection y) ≤
        Kker l * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 1 + 1) := by
    intro l y
    have h := hker g₁ P htie hδ_le hδ0 hδ l y
    have hidx : l + 1 + 1 = l + 2 := by omega
    rw [hidx]
    exact h
  have hfold := GridWindow.operatorFieldComposition_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ (p := 3) (a := 4) (b := 2) 0 1
    (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
    (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁) P
    hKft_nn hKker_nn hΦw hWw n x
  rw [linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp (I := I) (M := M) g₀ g₁]
  have hidx : n + 0 + 1 + 1 = n + 2 := by omega
  rw [hidx] at hfold
  exact hfold

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem sfEndoAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ksf : ℕ → ℝ, (∀ l, 0 ≤ Ksf l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
              (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
          Ksf l * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (l + 1) := by
  classical
  obtain ⟨S, hS_nn, hS⟩ :=
    Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.exists_riemannianFiberNormSq_iteratedCovGrad_sharpFlatEndoCc_tgrid
      (I := I) (M := M) g₀ hδ₀
  refine ⟨S, hS_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ l x
  refine le_trans (hS g₁ P htie hδ_le hδ0 hδ l x) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hS_nn l)
  exact Sobolev.antidiagonalTupleGrid_le_window _
    (GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x) (by omega)

omit [I.Boundaryless] in
theorem kappaAntidiagonalTupleGridWindow (g₀ g_bg : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    {Λ₀ : ℝ} :
    ∃ Kκ : ℕ → ℝ, (∀ l, 0 ≤ Kκ l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hsup : ∀ y : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 y
          (P.toSection y) ≤ Λ₀ ^ 2)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
                (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
                  (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))).toSection x) ≤
          Kκ l * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (l + 2) := by
  classical
  obtain ⟨Kmcd, hKmcd_nn, hmcd⟩ := LieCorrection.ZeroOrder.Coefficient.metricConnectionDifferenceLoweredCoefficient_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨Kmcd, hKmcd_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hsup l x
  have hraise : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
    rw [Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 1
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)) l x]
    exact Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) l x
  have hsign : deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg =
      -metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg := by
    rw [metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa (I := I) (M := M) g₀ g₁ g_bg, neg_neg]
  rw [hraise, hsign,
    riemannianFiberNormSq_iteratedCovGrad_neg (I := I) (M := M) g₀ l x (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg)]
  have h := hmcd g₁ P htie hδ_le hδ0 hδ hsup l x
  have hbase : (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) =
      GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x := rfl
  rwa [hbase] at h

omit [I.Boundaryless] in
theorem psiBAntidiagonalTupleGridWindow (g₀ g_bg : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    {Λ₀ : ℝ} :
    ∃ Kψ : ℕ → ℝ, (∀ n, 0 ≤ Kψ n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hsup : ∀ y : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 y
          (P.toSection y) ≤ Λ₀ ^ 2)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          Kψ n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) := by
  classical
  obtain ⟨Kκ, hKκ_nn, hκ⟩ := kappaAntidiagonalTupleGridWindow (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨Ksf, hKsf_nn, hsf⟩ := sfEndoAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀
  refine ⟨fun n => GridWindow.operatorFieldCompositionGridConstant (E := E) 1 0 Kκ Ksf n,
    fun n => GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) hKκ_nn hKsf_nn n, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hsup n x
  have hΦw : ∀ (i' : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i'
            (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
                (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))).toSection y) ≤
        Kκ i' * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (i' + 1 + 1) := by
    intro i' y
    have h := hκ g₁ P htie hδ_le hδ0 hδ hsup i' y
    have hidx : i' + 1 + 1 = i' + 2 := by omega
    rw [hidx]
    exact h
  have hWw : ∀ (l : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
            (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁)).toSection y) ≤
        Ksf l * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 0 + 1) := by
    intro l y
    have h := hsf g₁ P htie hδ_le hδ0 hδ l y
    have hidx : l + 0 + 1 = l + 1 := by omega
    rw [hidx]
    exact h
  have hfold := GridWindow.operatorFieldComposition_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ (p := 1) (a := 1) (b := 2) 1 0
    (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
    (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁) P hKκ_nn hKsf_nn hΦw hWw n x
  have hidx : n + 1 + 0 + 1 = n + 2 := by omega
  rw [hidx] at hfold
  have hdef : deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
        (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁) := rfl
  rw [hdef]
  exact hfold

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem fixCdAntidiagonalTupleGridWindow (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ Kfx : ℕ → ℝ, (∀ n, 0 ≤ Kfx n) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
              (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)).toSection x) ≤
          Kfx n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) := by
  classical
  choose Kfx hKfx_nn hKfx using fun n =>
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
      (I := I) (M := M) g₀ 1 (2 + n)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
          (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg))
  refine ⟨Kfx, hKfx_nn, ?_⟩
  intro P n x
  have hb : ∀ j, 0 ≤ GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x j :=
    GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  have hW1 : (1 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow
      (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) :=
    Sobolev.one_le_antidiagonalTupleGridWindow _ hb (by omega)
  exact (hKfx n x).trans (by
    have := hKfx_nn n
    nlinarith)

omit [I.Boundaryless] in
theorem bgCcAntidiagonalTupleGridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Kbg : ℕ → ℝ, (∀ n, 0 ≤ Kbg n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
              (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          Kbg n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) := by
  classical
  obtain ⟨Kcd, hKcd_nn, hcd⟩ :=
    DeTurckVectorField.riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_antidiagonalTupleGridWindow_rf (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kfx, hKfx_nn, hfx⟩ := fixCdAntidiagonalTupleGridWindow (I := I) (M := M) g₀ g_bg
  refine ⟨fun n => 2 * Kcd n + 2 * Kfx n,
    fun n => by have := hKcd_nn n; have := hKfx_nn n; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ n x
  set W : ℝ := Sobolev.antidiagonalTupleGridWindow
    (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) with hW_def
  have hcd' : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤ Kcd n * W := by
    have h := hcd g₁ P htie hδ_le hδ0 hδ n x
    rw [hW_def]
    change riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      Kcd n * Sobolev.antidiagonalTupleGridWindow
        (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) (n + 2)
    exact h
  have hfx' : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
        (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)).toSection x) ≤ Kfx n * W := by
    simpa only [W] using hfx P n x
  rw [lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g₀ g₁ g_bg,
    iteratedCovGrad_add, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add,
    Pi.add_apply]
  refine le_trans
    (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (2 + n) x _ _) ?_
  calc
    2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
            (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)).toSection x)
        ≤ 2 * (Kcd n * W) + 2 * (Kfx n * W) := by linarith
    _ = (2 * Kcd n + 2 * Kfx n) * W := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem bgCcEqConn (g₀ g₁ : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g₀ = ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem pieceAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    (Kψ : ℕ → ℝ) (hKψ_nn : ∀ l, 0 ≤ Kψ l) :
    ∃ Kpc : ℕ → ℝ, (∀ n, 0 ≤ Kpc n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (Ψ : SmoothCcTensor g₀ 1 2),
        (∀ (l : ℕ) (y : M), riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) y
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l Ψ).toSection y) ≤
          Kψ l * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 2)) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n
              (lieFirstOrderPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ)).toSection x) ≤
          Kpc n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) := by
  classical
  obtain ⟨Kp, hKp_nn, hp⟩ := dltcAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  refine ⟨fun n => GridWindow.operatorFieldCompositionGridConstant (E := E) 0 1 Kp (fun l => fr * (fr * Kψ l)) n,
    fun n => GridWindow.operatorFieldCompositionGridConstant_nonneg (E := E) hKp_nn
      (fun l => mul_nonneg hfr_nn (mul_nonneg hfr_nn (hKψ_nn l))) n, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ Ψ hΨ σ' ρ n x
  have hΦw : ∀ (i' : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i'
            (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')).toSection y) ≤
        Kp i' * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (i' + 0 + 1) := by
    intro i' y
    have h := hp g₁ P htie hδ_le hδ0 hδ σ' i' y
    have hidx : i' + 0 + 1 = i' + 1 := by omega
    rw [hidx]
    exact h
  have hWw : ∀ (l : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection y) ≤
        fr * (fr * Kψ l) * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 1 + 1) := by
    intro l y
    have hidx : l + 1 + 1 = l + 2 := by omega
    rw [hidx]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 3
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ) l y) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2 Ψ l y) hfr_nn) ?_
    calc fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) y
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l Ψ).toSection y))
        ≤ fr * (fr * (Kψ l * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hΨ l y) hfr_nn) hfr_nn
      _ = fr * (fr * Kψ l) * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 2) := by ring
  have hfold := GridWindow.operatorFieldComposition_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ (p := 3) (a := 4) (b := 2) 0 1
    (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)) P
    hKp_nn (fun l => mul_nonneg hfr_nn (mul_nonneg hfr_nn (hKψ_nn l))) hΦw hWw n x
  have hidx : n + 0 + 1 + 1 = n + 2 := by omega
  rw [hidx] at hfold
  have hdef : lieFirstOrderPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2 (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)))
        ρ := rfl
  rw [hdef, DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 2 _ ρ n x]
  exact hfold

private lemma l1SixTermBound {α : Type*} [Add α] [Sub α]
    (F : α → ℝ)
    (hadd : ∀ X Y, F (X + Y) ≤ 2 * F X + 2 * F Y)
    (hsub : ∀ X Y, F (X - Y) ≤ 2 * F X + 2 * F Y)
    (b : ℝ) (X1 X2 X3 X4 X5 X6 : α)
    (h1 : F X1 ≤ b) (h2 : F X2 ≤ b) (h3 : F X3 ≤ b)
    (h4 : F X4 ≤ b) (h5 : F X5 ≤ b) (h6 : F X6 ≤ b) :
    F (X1 + X2 - X3 - X4 - X5 - X6) ≤ 94 * b := by
  have h12 : F (X1 + X2) ≤ 4 * b := by
    have h := hadd X1 X2
    linarith only [h, h1, h2]
  have h123 : F (X1 + X2 - X3) ≤ 10 * b := by
    have h := hsub (X1 + X2) X3
    linarith only [h, h12, h3]
  have h1234 : F (X1 + X2 - X3 - X4) ≤ 22 * b := by
    have h := hsub (X1 + X2 - X3) X4
    linarith only [h, h123, h4]
  have h12345 : F (X1 + X2 - X3 - X4 - X5) ≤ 46 * b := by
    have h := hsub (X1 + X2 - X3 - X4) X5
    linarith only [h, h1234, h5]
  have h := hsub (X1 + X2 - X3 - X4 - X5) X6
  linarith only [h, h12345, h6]

private lemma l1FourGroupBound {α : Type*} [Add α]
    (F : α → ℝ)
    (hadd : ∀ X Y, F (X + Y) ≤ 2 * F X + 2 * F Y)
    (b : ℝ) (A B C D : α)
    (hA : F A ≤ b) (hB : F B ≤ 94 * b) (hC : F C ≤ 94 * b)
    (hD : F D ≤ b) : F (A + B + C + D) ≤ 1138 * b := by
  have hAB : F (A + B) ≤ 190 * b := by
    have h := hadd A B
    linarith only [h, hA, hB]
  have hABC : F (A + B + C) ≤ 568 * b := by
    have h := hadd (A + B) C
    linarith only [h, hAB, hC]
  have h := hadd (A + B + C) D
  linarith only [h, hABC, hD]

omit [I.Boundaryless] in
theorem deTurckLieFirstOrderCoeff_fiberNormSq_jet_le_gridWindow_of_backgroundMetric (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    {Λ₀ : ℝ} :
    ∃ Kl : ℕ → ℝ, (∀ n, 0 ≤ Kl n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hsup : ∀ y : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 y
          (P.toSection y) ≤ Λ₀ ^ 2)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n
              (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          Kl n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) := by
  classical
  obtain ⟨Kcd, hKcd_nn, hcd⟩ := DeTurckVectorField.riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_antidiagonalTupleGridWindow_rf (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kbg, hKbg_nn, hbg⟩ := bgCcAntidiagonalTupleGridWindow (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨Kψ, hKψ_nn, hψ⟩ := psiBAntidiagonalTupleGridWindow (I := I) (M := M) g₀ g_bg hδ₀
  set KΨ : ℕ → ℝ := fun l => Kcd l + Kbg l + Kψ l with hKΨ_def
  have hKΨ_nn : ∀ l, 0 ≤ KΨ l := fun l => by
    have := hKcd_nn l
    have := hKbg_nn l
    have := hKψ_nn l
    simp only [hKΨ_def]
    linarith
  obtain ⟨Kpc, hKpc_nn, hpc⟩ := pieceAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀ KΨ hKΨ_nn
  refine ⟨fun n => 1138 * Kpc n, fun n => by have := hKpc_nn n; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hsup n x
  set bW : ℝ := Sobolev.antidiagonalTupleGridWindow
    (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) with hbW_def
  have hbW_nn : 0 ≤ bW :=
    Sobolev.antidiagonalTupleGridWindow_nonneg _
      (GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x) _
  have hΨcd : ∀ (l : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection y) ≤
        KΨ l * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 2) := by
    intro l y
    have h := hcd g₁ P htie hδ_le hδ0 hδ l y
    have hbase : (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y)) =
        GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y := rfl
    rw [hbase] at h
    refine le_trans h ?_
    refine mul_le_mul_of_nonneg_right ?_
      (Sobolev.antidiagonalTupleGridWindow_nonneg _
        (GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) _)
    have := hKbg_nn l
    have := hKψ_nn l
    simp only [hKΨ_def]
    linarith
  have hΨpsi : ∀ (l : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)).toSection y) ≤
        KΨ l * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 2) := by
    intro l y
    refine le_trans (hψ g₁ P htie hδ_le hδ0 hδ hsup l y) ?_
    refine mul_le_mul_of_nonneg_right ?_
      (Sobolev.antidiagonalTupleGridWindow_nonneg _
        (GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) _)
    have := hKcd_nn l
    have := hKbg_nn l
    simp only [hKΨ_def]
    linarith
  have hΨbg : ∀ (l : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
            (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)).toSection y) ≤
        KΨ l * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 2) := by
    intro l y
    refine le_trans (hbg g₁ P htie hδ_le hδ0 hδ l y) ?_
    refine mul_le_mul_of_nonneg_right ?_
      (Sobolev.antidiagonalTupleGridWindow_nonneg _
        (GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) _)
    have := hKcd_nn l
    have := hKψ_nn l
    simp only [hKΨ_def]
    linarith
  set F : SmoothCcTensor g₀ 3 2 → ℝ := fun X =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n X).toSection x) with hF_def
  have hFnn : ∀ X, 0 ≤ F X := fun X => riemannianFiberNormSq_nonneg _ _ _ _ _
  have hFadd : ∀ X Y : SmoothCcTensor g₀ 3 2, F (X + Y) ≤ 2 * F X + 2 * F Y := by
    intro X Y
    simp only [hF_def]
    rw [iteratedCovGrad_add (I := I) g₀ 3 2 n X Y, SmoothCcTensor.toSection_add,
      ContMDiffSection.coe_add, Pi.add_apply]
    exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 (2 + n) x _ _
  have hFneg : ∀ X : SmoothCcTensor g₀ 3 2, F (-X) = F X := by
    intro X
    simp only [hF_def]
    exact riemannianFiberNormSq_iteratedCovGrad_neg (I := I) (M := M) g₀ n x X
  have hFsub : ∀ X Y : SmoothCcTensor g₀ 3 2, F (X - Y) ≤ 2 * F X + 2 * F Y := by
    intro X Y
    have h := hFadd X (-Y)
    rw [hFneg Y] at h
    rwa [sub_eq_add_neg]
  have hpiece : ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
      (Ψ : SmoothCcTensor g₀ 1 2),
      (∀ (l : ℕ) (y : M), riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l Ψ).toSection y) ≤
        KΨ l * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 2)) →
      F (lieFirstOrderPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ) ≤ Kpc n * bW := by
    intro σ' ρ Ψ hΨ
    exact hpc g₁ P htie hδ_le hδ0 hδ Ψ hΨ σ' ρ n x
  set A : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) with hA_def
  set B1 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hB1_def
  set B2 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg) with hB2_def
  set B3 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hB3_def
  set B4 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hB4_def
  set B5 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hB5_def
  set B6 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm (Equiv.refl (Fin 3))
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hB6_def
  set C1 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hC1_def
  set C2 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg) with hC2_def
  set C3 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ Analysis.Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hC3_def
  set C4 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hC4_def
  set C5 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hC5_def
  set C6 : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hC6_def
  set D : SmoothCcTensor g₀ 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hD_def
  have hAb : F A ≤ Kpc n * bW := hpiece _ _ _ hΨbg
  have hB1b : F B1 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hB2b : F B2 ≤ Kpc n * bW := hpiece _ _ _ hΨpsi
  have hB3b : F B3 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hB4b : F B4 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hB5b : F B5 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hB6b : F B6 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hC1b : F C1 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hC2b : F C2 ≤ Kpc n * bW := hpiece _ _ _ hΨpsi
  have hC3b : F C3 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hC4b : F C4 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hC5b : F C5 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hC6b : F C6 ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hDb : F D ≤ Kpc n * bW := hpiece _ _ _ hΨcd
  have hBsum : F (B1 + B2 - B3 - B4 - B5 - B6) ≤ 94 * (Kpc n * bW) :=
    l1SixTermBound F hFadd hFsub (Kpc n * bW) B1 B2 B3 B4 B5 B6
      hB1b hB2b hB3b hB4b hB5b hB6b
  have hCsum : F (C1 + C2 - C3 - C4 - C5 - C6) ≤ 94 * (Kpc n * bW) :=
    l1SixTermBound F hFadd hFsub (Kpc n * bW) C1 C2 C3 C4 C5 C6
      hC1b hC2b hC3b hC4b hC5b hC6b
  have hsum : F (A + (B1 + B2 - B3 - B4 - B5 - B6) +
      (C1 + C2 - C3 - C4 - C5 - C6) + D) ≤ 1138 * (Kpc n * bW) :=
    l1FourGroupBound F hFadd (Kpc n * bW) A
      (B1 + B2 - B3 - B4 - B5 - B6) (C1 + C2 - C3 - C4 - C5 - C6) D
      hAb hBsum hCsum hDb
  have hexp : deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg =
      A + (B1 + B2 - B3 - B4 - B5 - B6) + (C1 + C2 - C3 - C4 - C5 - C6) + D :=
    deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum (I := I) (M := M) g₀ g₁ g_bg
  change F (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg) ≤ _
  rw [hexp]
  refine hsum.trans ?_
  rw [hbW_def]
  exact le_of_eq (by ring)

omit [I.Boundaryless] in
theorem deTurckLieFirstOrderCoeff_fiberNormSq_jet_le_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) {Λ₀ : ℝ} :
    ∃ Kl : ℕ → ℝ, (∀ n, 0 ≤ Kl n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hsup : ∀ y : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 y
          (P.toSection y) ≤ Λ₀ ^ 2)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n
              (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g₀)).toSection x) ≤
          Kl n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) :=
  deTurckLieFirstOrderCoeff_fiberNormSq_jet_le_gridWindow_of_backgroundMetric (I := I) (M := M) g₀ g₀ hδ₀

omit [I.Boundaryless] in
theorem low1AntidiagonalTupleGridWindowBackground (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    {Λ₀ : ℝ} :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hsup : ∀ y : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 y
          (P.toSection y) ≤ Λ₀ ^ 2)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n
              ((-2 : ℝ) • Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁ +
                deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          K n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) := by
  classical
  obtain ⟨Kr, hKr_nn, hr⟩ := exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kl, hKl_nn, hl⟩ := deTurckLieFirstOrderCoeff_fiberNormSq_jet_le_gridWindow_of_backgroundMetric (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨fun n => 8 * Kr n + 2 * Kl n,
    fun n => by have := hKr_nn n; have := hKl_nn n; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hsup n x
  set R : SmoothCcTensor g₀ 3 2 :=
    Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁ with hR_def
  set L : SmoothCcTensor g₀ 3 2 :=
    deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg with hL_def
  set W : ℝ := Sobolev.antidiagonalTupleGridWindow
    (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) with hW_def
  have hRb : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n R).toSection x) ≤ Kr n * W :=
    hr g₁ P htie hδ_le hδ0 hδ n x
  have hLb : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n L).toSection x) ≤ Kl n * W :=
    hl g₁ P htie hδ_le hδ0 hδ hsup n x
  have hsm : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n ((-2 : ℝ) • R)).toSection x) =
      4 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n R).toSection x) := by
    rw [l1IteratedCovGradSmul, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul,
      Pi.smul_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul]
    norm_num
  rw [iteratedCovGrad_add (I := I) g₀ 3 2 n ((-2 : ℝ) • R) L,
    SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 (2 + n) x _ _) ?_
  rw [hsm]
  calc 2 * (4 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n R).toSection x)) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n L).toSection x)
      ≤ 2 * (4 * (Kr n * W)) + 2 * (Kl n * W) := by linarith [hRb, hLb]
    _ = (8 * Kr n + 2 * Kl n) * W := by ring

omit [I.Boundaryless] in
theorem low1AntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) {Λ₀ : ℝ} :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_hsup : ∀ y : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 y
          (P.toSection y) ≤ Λ₀ ^ 2)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 n
              ((-2 : ℝ) • Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁ +
                deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g₀)).toSection x) ≤
          K n * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (n + 2) :=
  low1AntidiagonalTupleGridWindowBackground (I := I) (M := M) g₀ g₀ hδ₀

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne

end

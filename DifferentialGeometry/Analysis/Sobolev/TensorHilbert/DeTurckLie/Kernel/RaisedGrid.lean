module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.LoweredRepresentation
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Palatini

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
  (connectionDifferenceCovDerivBiContrFib deTurckLieConnectionDifferenceDerivativeBiContrFib_contMDiff deTurckLieCovariantDerivativeInsertionFib deTurckLieCovariantDerivativeInsertionFib_contMDiff
    deTurckLieFib deTurckLieCoeffField deTurckLieCoeffField_toSection
    deTurckConnectionDifferenceCovDeriv connectionDifference_pairing_mdiffAt connectionDifferenceCovDerivOp deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (metricPerturbationPath convexPerturbation metricPerturbationPath_inner_of_mem convexPerturbation_gFibreOpBound_abs
    abs_convex_smallConstant_lt_one metricPerturbationPathDomain)
open DifferentialGeometry.SmoothRiemannianMetric
  (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (covGrad)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference (connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference (exists_covDerivConnectionDifference_gQuadratic_le_of_jetEnvelope)
open DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField (abs_tensor_one_three_flat_eval_le_fibreNorm_mul_sqrt)
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM)
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM g0FlatCLM_apply)

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference

section DeTurckLieConnectionDifferenceDerivativeGridBrick


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma connectionDifferenceSection_eq_termSlotEndoCc_zero_deTurckLieConnectionDifferenceDerivative (g₀ gc : SmoothRiemannianMetric I M) :
    ConnectionDifference.connectionDifferenceSection (I := I) gc g₀ =
      bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gc) := by
  exact DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.connectionDifferenceSection_eq_termSlotEndoCc_zero
    (I := I) (M := M) g₀ gc

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma deTurckLieConnectionDifferenceDerivativeConnTermPt_covariant_insertion_bound
    (g₀ gc : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 j
          (DifferentialGeometry.Geometry.Operator.Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gc))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) gc g₀)).toSection x) := by
  rw [DifferentialGeometry.Geometry.Operator.Tensor.riemannianFiberNormSq_iteratedCovGrad_termSlotEndoPassZeroCc_eq (I := I) (M := M) g₀
    (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gc) j x]
  rw [Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.termSlotEndoCc_one_eq_reindex_slotExtend (I := I) (M := M) g₀
    (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gc)]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 2 3
    (Equiv.swap (0 : Fin 2) 1) (finRotate 3).symm
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gc))) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gc)) j x) ?_
  rw [← connectionDifferenceSection_eq_termSlotEndoCc_zero_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ gc]

omit [SigmaCompactSpace M] [I.Boundaryless] in
lemma deTurckLieConnectionDifferenceDerivativeQuad_tower_of_factors (g₀ ga gb : SmoothRiemannianMetric I M)
    (j : ℕ) (x : M) (b : ℕ → ℝ) (hb : ∀ l, 0 ≤ b l)
    (Ba Bb : ℕ → ℝ) (hBa_nn : ∀ i, 0 ≤ Ba i) (hBb_nn : ∀ l, 0 ≤ Bb l)
    (harm : ∀ i, i ≤ j →
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (ConnectionDifference.connectionDifferenceSection (I := I) ga g₀)).toSection x) ≤
      Ba i * antidiagonalTupleGridPartialSum b (i + 2))
    (hin : ∀ l, l ≤ j →
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l (ConnectionDifference.connectionDifferenceSection (I := I) gb g₀)).toSection x) ≤
      Bb l * antidiagonalTupleGridPartialSum b (l + 2)) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 j
          (deTurckLieConnectionDifferenceDerivativeQuadCc (I := I) (M := M) g₀ ga gb)).toSection x) ≤
      (diagonalGridGrowthFactor (E := E) j * ∑ i ∈ Finset.range (j + 1),
        (Module.finrank ℝ E : ℝ) * Ba i *
          ∑ l ∈ Finset.range (j + 1 - i), Bb l * antidiagonalTuplePairCount (i + 2) (l + 2)) *
        antidiagonalTupleGridPartialSum b (j + 3) := by
  have hWnn : 0 ≤ antidiagonalTupleGridPartialSum b (j + 3) := antidiagonalTupleGridPartialSum_nonneg b hb (j + 3)
  have hfr_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ j 1 2 3
    (DifferentialGeometry.Geometry.Operator.Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀ (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ ga))
    (ConnectionDifference.connectionDifferenceSection (I := I) gb g₀) x) ?_
  have hcell : ∀ i ∈ Finset.range (j + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i
            (DifferentialGeometry.Geometry.Operator.Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
              (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ ga))).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - i),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (ConnectionDifference.connectionDifferenceSection (I := I) gb g₀)).toSection x) ≤
      ((Module.finrank ℝ E : ℝ) * Ba i *
        ∑ l ∈ Finset.range (j + 1 - i), Bb l * antidiagonalTuplePairCount (i + 2) (l + 2)) *
        antidiagonalTupleGridPartialSum b (j + 3) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ j := by omega
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i
          (DifferentialGeometry.Geometry.Operator.Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ ga))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) * (Ba i * antidiagonalTupleGridPartialSum b (i + 2)) := by
      refine le_trans (deTurckLieConnectionDifferenceDerivativeConnTermPt_covariant_insertion_bound
        (I := I) (M := M) g₀ ga i x) ?_
      exact mul_le_mul_of_nonneg_left (harm i hi_le) hfr_nn
    have hA2 : (∑ l ∈ Finset.range (j + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
            (ConnectionDifference.connectionDifferenceSection (I := I) gb g₀)).toSection x)) ≤
        ∑ l ∈ Finset.range (j + 1 - i), Bb l * antidiagonalTupleGridPartialSum b (l + 2) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_range] at hl
      exact hin l (by omega)
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (j + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
            (ConnectionDifference.connectionDifferenceSection (I := I) gb g₀)).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (2 + l) x _
    have hA1_rhs_nn : 0 ≤ (Module.finrank ℝ E : ℝ) *
      (Ba i * antidiagonalTupleGridPartialSum b (i + 2)) :=
      mul_nonneg hfr_nn (mul_nonneg (hBa_nn i) (antidiagonalTupleGridPartialSum_nonneg b hb (i + 2)))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    rw [Finset.mul_sum]
    rw [show ((Module.finrank ℝ E : ℝ) * Ba i *
        ∑ l ∈ Finset.range (j + 1 - i), Bb l * antidiagonalTuplePairCount (i + 2) (l + 2)) *
        antidiagonalTupleGridPartialSum b (j + 3) =
        ∑ l ∈ Finset.range (j + 1 - i),
          ((Module.finrank ℝ E : ℝ) * Ba i * (Bb l * antidiagonalTuplePairCount (i + 2) (l + 2))) *
            antidiagonalTupleGridPartialSum b (j + 3) from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : antidiagonalTupleGridPartialSum b (i + 2) * antidiagonalTupleGridPartialSum b
      (l + 2) ≤
        antidiagonalTuplePairCount (i + 2) (l + 2) * antidiagonalTupleGridPartialSum b (j + 3) :=
      antidiagonalTupleGridPartialSum_mul_le b hb (i + 2) (l + 2) (j + 3) (by omega)
    calc (Module.finrank ℝ E : ℝ) * (Ba i * antidiagonalTupleGridPartialSum b (i + 2)) *
          (Bb l * antidiagonalTupleGridPartialSum b (l + 2))
        = ((Module.finrank ℝ E : ℝ) * Ba i * Bb l) *
            (antidiagonalTupleGridPartialSum b (i + 2) * antidiagonalTupleGridPartialSum b (l + 2))
              := by ring
      _ ≤ ((Module.finrank ℝ E : ℝ) * Ba i * Bb l) *
            (antidiagonalTuplePairCount (i + 2) (l + 2) * antidiagonalTupleGridPartialSum b
              (j + 3)) := by
          refine mul_le_mul_of_nonneg_left hpair ?_
          exact mul_nonneg (mul_nonneg hfr_nn (hBa_nn i)) (hBb_nn l)
      _ = (Module.finrank ℝ E : ℝ) * Ba i * (Bb l * antidiagonalTuplePairCount (i + 2) (l + 2)) *
            antidiagonalTupleGridPartialSum b (j + 3) := by ring
  calc diagonalGridGrowthFactor (E := E) j *
        ∑ i ∈ Finset.range (j + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i
                (DifferentialGeometry.Geometry.Operator.Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
                  (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ ga))).toSection x) *
            ∑ l ∈ Finset.range (j + 1 - i),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                  (ConnectionDifference.connectionDifferenceSection (I := I) gb g₀)).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) j *
          ∑ i ∈ Finset.range (j + 1),
            ((Module.finrank ℝ E : ℝ) * Ba i *
              ∑ l ∈ Finset.range (j + 1 - i), Bb l * antidiagonalTuplePairCount (i + 2) (l + 2)) *
              antidiagonalTupleGridPartialSum b (j + 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (operatorFieldApplicationGdiag_nonneg (E := E) j)
    _ = (diagonalGridGrowthFactor (E := E) j * ∑ i ∈ Finset.range (j + 1),
          (Module.finrank ℝ E : ℝ) * Ba i *
            ∑ l ∈ Finset.range (j + 1 - i), Bb l * antidiagonalTuplePairCount (i + 2) (l + 2)) *
          antidiagonalTupleGridPartialSum b (j + 3) := by
        rw [← Finset.sum_mul, ← mul_assoc]

omit [I.Boundaryless] in
private theorem exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeKernelRaised_tgrid (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
              (deTurckLieConnectionDifferenceDerivativeKernelRaisedCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C i * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ := connectionDifferenceSection_covariant_antidiagonal_sum_bound
    (I := I) (M := M) g₀ hδ₀
  obtain ⟨cbg, hcbg_nn, hcbg⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 1 3
    (covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀))
  obtain ⟨cc, hcc_nn, hcc⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 1 2
    (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)
  set CQ1 : ℕ → ℝ := fun j => diagonalGridGrowthFactor (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * CA i' *
      ∑ l ∈ Finset.range (j + 1 - i'), CA l * antidiagonalTuplePairCount (i' + 2) (l + 2) with
        hCQ1_def
  set CQ2 : ℕ → ℝ := fun j => diagonalGridGrowthFactor (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * cc i' *
      ∑ l ∈ Finset.range (j + 1 - i'), CA l * antidiagonalTuplePairCount (i' + 2) (l + 2) with
        hCQ2_def
  set CQ3 : ℕ → ℝ := fun j => diagonalGridGrowthFactor (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * CA i' *
      ∑ l ∈ Finset.range (j + 1 - i'), cc l * antidiagonalTuplePairCount (i' + 2) (l + 2) with
        hCQ3_def
  have hCQ1_nn : ∀ j, 0 ≤ CQ1 j := by
    intro j
    refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j) (Finset.sum_nonneg fun i' _ => ?_)
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCA_nn i'))
      (Finset.sum_nonneg fun l _ => mul_nonneg (hCA_nn l) (DifferentialGeometry.Analysis.Sobolev.antidiagonalTuplePairCount_nonneg _ _))
  have hCQ2_nn : ∀ j, 0 ≤ CQ2 j := by
    intro j
    refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j) (Finset.sum_nonneg fun i' _ => ?_)
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hcc_nn i'))
      (Finset.sum_nonneg fun l _ => mul_nonneg (hCA_nn l) (DifferentialGeometry.Analysis.Sobolev.antidiagonalTuplePairCount_nonneg _ _))
  have hCQ3_nn : ∀ j, 0 ≤ CQ3 j := by
    intro j
    refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j) (Finset.sum_nonneg fun i' _ => ?_)
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCA_nn i'))
      (Finset.sum_nonneg fun l _ => mul_nonneg (hcc_nn l) (DifferentialGeometry.Analysis.Sobolev.antidiagonalTuplePairCount_nonneg _ _))
  refine ⟨fun i => 2 * (2 * (2 * (2 * (2 * (2 * (2 * CA (i + 1) + 2 * cbg i) + 2 * CQ1 i)
      + 2 * CQ2 i) + 2 * CQ1 i) + 2 * CQ3 i) + 2 * CQ1 i) + 2 * CQ3 i,
    fun i => by
      have h1 := hCA_nn (i + 1)
      have h2 := hcbg_nn i
      have h3 := hCQ1_nn i
      have h4 := hCQ2_nn i
      have h5 := hCQ3_nn i
      positivity, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W : ℝ := antidiagonalTupleGridPartialSum b (i + 3) with hW_def
  have hW_nn : 0 ≤ W := antidiagonalTupleGridPartialSum_nonneg b hb (i + 3)
  have hW_ge1 : 1 ≤ W := one_le_antidiagonalTupleGridPartialSum b hb (by omega)
  have harm : ∀ i', i' ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i' (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      CA i' * antidiagonalTupleGridPartialSum b (i' + 2) :=
    fun i' _ => hCA g₁ T htie hδ_le hδ0 hbound i' x
  have hfix : ∀ i', i' ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i' (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤
      cc i' * antidiagonalTupleGridPartialSum b (i' + 2) := by
    intro i' _
    refine le_trans (hcc i' x) ?_
    have h1 : (1 : ℝ) ≤ antidiagonalTupleGridPartialSum b (i' + 2) := one_le_antidiagonalTupleGridPartialSum b hb
      (by omega)
    exact le_mul_of_one_le_right (hcc_nn i') h1
  have hQ1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (deTurckLieConnectionDifferenceDerivativeQuadCc (I := I) (M := M) g₀ g₁ g₁)).toSection x) ≤ CQ1 i * W :=
    deTurckLieConnectionDifferenceDerivativeQuad_tower_of_factors (I := I) (M := M) g₀ g₁ g₁ i x b hb CA CA hCA_nn hCA_nn harm harm
  have hQ2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (deTurckLieConnectionDifferenceDerivativeQuadCc (I := I) (M := M) g₀ g_bg g₁)).toSection x) ≤ CQ2 i * W :=
    deTurckLieConnectionDifferenceDerivativeQuad_tower_of_factors (I := I) (M := M) g₀ g_bg g₁ i x b hb cc CA hcc_nn hCA_nn hfix harm
  have hQ3 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (deTurckLieConnectionDifferenceDerivativeQuadCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ CQ3 i * W :=
    deTurckLieConnectionDifferenceDerivativeQuad_tower_of_factors (I := I) (M := M) g₀ g₁ g_bg i x b hb CA cc hCA_nn hcc_nn harm hfix
  have hrs_eq : ∀ (σ : Equiv.Perm (Fin 3)) (F : SmoothCcTensor g₀ 1 3),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ F)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i F).toSection x) := by
    intro σ F
    exact riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 1
      3 σ F
      (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ F)
      (fun y d => by
        rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x
  have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x) ≤
      CA (i + 1) * W := by
    rw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 1 2 i
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) x]
    exact hCA g₁ T htie hδ_le hδ0 hbound (i + 1) x
  have hA2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀))).toSection x) ≤
      cbg i * W := by
    refine le_trans (hcbg i x) ?_
    exact le_mul_of_one_le_right (hcbg_nn i) hW_ge1
  set A1 := covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hA1_def
  set A2 := covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀) with hA2_def
  set Q11 := deTurckLieConnectionDifferenceDerivativeQuadCc (I := I) (M := M) g₀ g₁ g₁ with hQ11_def
  set Qbg1 := deTurckLieConnectionDifferenceDerivativeQuadCc (I := I) (M := M) g₀ g_bg g₁ with hQbg1_def
  set Q1bg := deTurckLieConnectionDifferenceDerivativeQuadCc (I := I) (M := M) g₀ g₁ g_bg with hQ1bg_def
  set P1 := DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (0 : Fin 3) 2) Q11
    with hP1_def
  set P2 := DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (0 : Fin 3) 2) Q1bg
    with hP2_def
  set P3 := DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) Q11 with hP3_def
  set P4 := DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) Q1bg with hP4_def
  have hP1_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i P1).toSection x) ≤ CQ1 i * W :=
    le_of_eq_of_le (hrs_eq (Equiv.swap (0 : Fin 3) 2) Q11) hQ1
  have hP2_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i P2).toSection x) ≤ CQ3 i * W :=
    le_of_eq_of_le (hrs_eq (Equiv.swap (0 : Fin 3) 2) Q1bg) hQ3
  have hP3_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i P3).toSection x) ≤ CQ1 i * W :=
    le_of_eq_of_le (hrs_eq (finRotate 3) Q11) hQ1
  have hP4_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i P4).toSection x) ≤ CQ3 i * W :=
    le_of_eq_of_le (hrs_eq (finRotate 3) Q1bg) hQ3
  have t1 := DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 1 3 i A1 A2 x
  have t2 := DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 1 3 i (A1 - A2) Q11 x
  have t3 := DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 1 3 i (A1 - A2 + Q11) Qbg1 x
  have t4 := DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 1 3 i (A1 - A2 + Q11 - Qbg1) P1 x
  have t5 := DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 1 3 i (A1 - A2 + Q11 - Qbg1 - P1) P2 x
  have t6 := DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 1 3 i
    (A1 - A2 + Q11 - Qbg1 - P1 + P2) P3 x
  have t7 := DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 1 3 i
    (A1 - A2 + Q11 - Qbg1 - P1 + P2 - P3) P4 x
  have hKK : deTurckLieConnectionDifferenceDerivativeKernelRaisedCc (I := I) (M := M) g₀ g₁ g_bg =
      A1 - A2 + Q11 - Qbg1 - P1 + P2 - P3 + P4 := rfl
  rw [hKK]
  have hcombine {a b ca cb : ℝ} (ha : a ≤ ca * W) (hb' : b ≤ cb * W) :
      2 * a + 2 * b ≤ (2 * ca + 2 * cb) * W := by
    rw [add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
      (mul_le_mul_of_nonneg_left hb' (by norm_num))
  have h1 := le_trans t1 (hcombine hA1 hA2)
  have h2 := le_trans t2 (hcombine h1 hQ1)
  have h3 := le_trans t3 (hcombine h2 hQ2)
  have h4 := le_trans t4 (hcombine h3 hP1_le)
  have h5 := le_trans t5 (hcombine h4 hP2_le)
  have h6 := le_trans t6 (hcombine h5 hP3_le)
  exact le_trans t7 (hcombine h6 hP4_le)

omit [I.Boundaryless] in
theorem exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeLowered_tgrid (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
              (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C i * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeKernelRaised_tgrid (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨C, hC_nn, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  have hbridge : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (deTurckLieConnectionDifferenceDerivativeKernelRaisedCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
    have h := Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀
      2
      (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg) i x
    rw [deTurckLieConnectionDifferenceDerivativeLoweredCc_raise_repr (I := I) (M := M) g₀ g₁ g_bg] at h
    exact h.symm
  rw [hbridge]
  exact hC g₁ T htie hδ_le hδ0 hbound i x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * δ ^ 2 := by
  by_cases h0 : Module.finrank ℝ E = 0
  · have htang : Module.finrank ℝ (TangentSpace I x) = 0 := by
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl, h0]
    have hnorm0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) = 0 := by
      unfold riemannianFiberNormSq
      simp [htang]
    rw [hnorm0]
    positivity
  · exact @DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.riemannianFiberNormSq_ccTensor02Symm_zero_le_of_ball
      E _ _ _ (NeZero.mk h0) _ _ _ _ _ _ _ _ g₀ T δ hδ0 hbound x

omit [SigmaCompactSpace M] [I.Boundaryless] in
lemma riemannianFiberNormSq_iteratedCovGrad_slotInsert3_deTurckLieConnectionDifferenceDerivativePerturb_le (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 j
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection
            x) := by
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ 3
    (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T) j x) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [deTurckLieConnectionDifferenceDerivativeSlotInsert_perturbSharp_eq_raise_ccTensor02Symm (I := I) (M := M) g₀ T]
  rw [Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 0
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
      (ccTensor02Symm (I := I) (M := M) g₀ T)) j x]
  rw [Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 2) 1) (ccTensor02Symm (I := I) (M := M) g₀ T) j x]

omit [I.Boundaryless] in
theorem exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeSym_tgrid (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
                  (deTurckLieConnectionDifferenceDerivativeLoweredLinearizedCc (I := I) (M := M) g₀ T g₁ g_bg) +
                deTurckLieConnectionDifferenceDerivativeLoweredLinearizedCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
          C i * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  classical
  obtain ⟨CL, hCL_nn, hCL⟩ := exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeLowered_tgrid (I := I) (M := M) g₀ g_bg hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set CP : ℕ → ℝ := fun i' => fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) with hCP_def
  have hCP_nn : ∀ i', 0 ≤ CP i' := fun i' => by rw [hCP_def]; positivity
  set CLT : ℕ → ℝ := fun i => diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
    CP i' * ∑ l ∈ Finset.range (i + 1 - i'), CL l * antidiagonalTuplePairCount (i' + 1) (l + 3) with
      hCLT_def
  have hCLT_nn : ∀ i, 0 ≤ CLT i := by
    intro i
    refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i) (Finset.sum_nonneg fun i' _ => ?_)
    exact mul_nonneg (hCP_nn i') (Finset.sum_nonneg fun l _ =>
      mul_nonneg (hCL_nn l) (DifferentialGeometry.Analysis.Sobolev.antidiagonalTuplePairCount_nonneg _ _))
  refine ⟨fun i => 4 * (2 * CL i + 2 * CLT i),
    fun i => by have := hCL_nn i; have := hCLT_nn i; positivity, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W : ℝ := antidiagonalTupleGridPartialSum b (i + 3) with hW_def
  have hW_nn : 0 ≤ W := antidiagonalTupleGridPartialSum_nonneg b hb (i + 3)
  have hδ₀_nn : 0 ≤ δ₀ := le_trans hδ0 hδ_le
  have hPfac : ∀ i', i' ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 i'
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))).toSection x) ≤
      CP i' * antidiagonalTupleGridPartialSum b (i' + 1) := by
    intro i' _
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsert3_deTurckLieConnectionDifferenceDerivativePerturb_le (I := I) (M := M) g₀ T i' x) ?_
    have hfr3_nn : (0 : ℝ) ≤ fr ^ 3 := by positivity
    match i' with
    | 0 =>
        have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ fr ^ 2 * δ ^ 2 := by
          rw [CovariantGradient.iteratedCovGrad_zero]
          exact riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ T hδ0 hbound x
        have hδsq : δ ^ 2 ≤ δ₀ ^ 2 := by nlinarith [hδ0, hδ_le]
        have hwin1 : (1 : ℝ) ≤ antidiagonalTupleGridPartialSum b (0 + 1) := one_le_antidiagonalTupleGridPartialSum b hb
          (by omega)
        have hle1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ fr ^ 2 * δ₀ ^ 2 := by
          refine le_trans h0 (mul_le_mul_of_nonneg_left hδsq (by positivity))
        calc fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
                (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
            ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2) := mul_le_mul_of_nonneg_left hle1 hfr3_nn
          _ ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ hfr3_nn
              linarith
          _ ≤ (fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1)) * antidiagonalTupleGridPartialSum b (0 + 1) := by
              refine le_mul_of_one_le_right ?_ hwin1
              positivity
          _ = CP 0 * antidiagonalTupleGridPartialSum b (0 + 1) := by rw [hCP_def]
    | (m + 1) =>
        have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + 1)
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ b (m + 1) :=
          DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T (m + 1) x
        have h2 : b (m + 1) ≤ Combinatorics.compositionGrid b (m + 1) :=
          single_le_antidiagonalTupleGridPartialSum b hb (m + 1) (by omega)
        have h3 : Combinatorics.compositionGrid b (m + 1) ≤
            antidiagonalTupleGridPartialSum b ((m + 1) + 1) := antidiagonalTupleGrid_le_partialSum b hb (by omega)
        have hfac1 : (1 : ℝ) ≤ fr ^ 2 * δ₀ ^ 2 + 1 :=
          le_add_of_nonneg_left (by positivity)
        have hwin_nn : 0 ≤ antidiagonalTupleGridPartialSum b ((m + 1) + 1) := antidiagonalTupleGridPartialSum_nonneg b hb
          _
        calc fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + 1)
                (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
            ≤ fr ^ 3 * antidiagonalTupleGridPartialSum b ((m + 1) + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ hfr3_nn
              exact le_trans h1 (le_trans h2 h3)
          _ ≤ CP (m + 1) * antidiagonalTupleGridPartialSum b ((m + 1) + 1) := by
              rw [hCP_def]
              refine mul_le_mul_of_nonneg_right ?_ hwin_nn
              calc fr ^ 3 = fr ^ 3 * 1 := by ring
                _ ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) :=
                    mul_le_mul_of_nonneg_left hfac1 hfr3_nn
  have hLT : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredPerturbCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
      CLT i * W := by
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ i 0 4 4
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
        (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))
      (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg) x) ?_
    have hcell : ∀ i' ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 i'
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))).toSection x) *
          ∑ l ∈ Finset.range (i + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
                (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        (CP i' * ∑ l ∈ Finset.range (i + 1 - i'), CL l * antidiagonalTuplePairCount (i' + 1)
          (l + 3)) * W := by
      intro i' hi'
      rw [Finset.mem_range] at hi'
      have hi'_le : i' ≤ i := by omega
      have hA1 := hPfac i' hi'_le
      have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x)) ≤
          ∑ l ∈ Finset.range (i + 1 - i'), CL l * antidiagonalTupleGridPartialSum b (l + 3) :=
        Finset.sum_le_sum fun l _ => hCL g₁ T htie hδ_le hδ0 hbound l x
      have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
        Finset.sum_nonneg fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x _
      have hA1_rhs_nn : 0 ≤ CP i' * antidiagonalTupleGridPartialSum b (i' + 1) :=
        mul_nonneg (hCP_nn i') (antidiagonalTupleGridPartialSum_nonneg b hb (i' + 1))
      refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
      rw [Finset.mul_sum]
      rw [show (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
          CL l * antidiagonalTuplePairCount (i' + 1) (l + 3)) * W =
          ∑ l ∈ Finset.range (i + 1 - i'),
            (CP i' * (CL l * antidiagonalTuplePairCount (i' + 1) (l + 3))) * W from by
        rw [Finset.mul_sum, Finset.sum_mul]]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_range] at hl
      have hpair : antidiagonalTupleGridPartialSum b (i' + 1) * antidiagonalTupleGridPartialSum b
        (l + 3) ≤
          antidiagonalTuplePairCount (i' + 1) (l + 3) * antidiagonalTupleGridPartialSum b (i + 3) :=
        antidiagonalTupleGridPartialSum_mul_le b hb (i' + 1) (l + 3) (i + 3) (by omega)
      calc CP i' * antidiagonalTupleGridPartialSum b (i' + 1) *
             (CL l * antidiagonalTupleGridPartialSum b (l + 3))
          = (CP i' * CL l) * (antidiagonalTupleGridPartialSum b (i' + 1) *
            antidiagonalTupleGridPartialSum b (l + 3)) := by ring
        _ ≤ (CP i' * CL l) * (antidiagonalTuplePairCount (i' + 1) (l + 3) *
          antidiagonalTupleGridPartialSum b (i + 3)) := by
            refine mul_le_mul_of_nonneg_left hpair ?_
            exact mul_nonneg (hCP_nn i') (hCL_nn l)
        _ = (CP i' * (CL l * antidiagonalTuplePairCount (i' + 1) (l + 3))) * W := by
            rw [hW_def]
            ring
    calc diagonalGridGrowthFactor (E := E) i *
          ∑ i' ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 i'
                  (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                    (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))).toSection x) *
              ∑ l ∈ Finset.range (i + 1 - i'),
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
                    (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
        ≤ diagonalGridGrowthFactor (E := E) i *
            ∑ i' ∈ Finset.range (i + 1),
              (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
                CL l * antidiagonalTuplePairCount (i' + 1) (l + 3)) * W :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (operatorFieldApplicationGdiag_nonneg (E := E) i)
      _ = CLT i * W := by
          rw [hCLT_def, ← Finset.sum_mul, ← mul_assoc]
  have hL0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ CL i * W :=
    hCL g₁ T htie hδ_le hδ0 hbound i x
  have hLG1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredLinearizedCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
      2 * (CL i * W) + 2 * (CLT i * W) := by
    refine le_trans (DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 i
      (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)
      (deTurckLieConnectionDifferenceDerivativeLoweredPerturbCc (I := I) (M := M) g₀ T g₁ g_bg) x) ?_
    linarith only [hL0, hLT]
  have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (deTurckLieConnectionDifferenceDerivativeLoweredLinearizedCc (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
          (deTurckLieConnectionDifferenceDerivativeLoweredLinearizedCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) :=
    Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 4) 1) (deTurckLieConnectionDifferenceDerivativeLoweredLinearizedCc (I := I) (M := M) g₀ T g₁ g_bg) i x
  refine le_trans (DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 i
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
      (deTurckLieConnectionDifferenceDerivativeLoweredLinearizedCc (I := I) (M := M) g₀ T g₁ g_bg))
    (deTurckLieConnectionDifferenceDerivativeLoweredLinearizedCc (I := I) (M := M) g₀ T g₁ g_bg) x) ?_
  rw [hperm]
  linarith only [hLG1]

end DeTurckLieConnectionDifferenceDerivativeGridBrick

end DifferentialGeometry.Analysis.Sobolev

end

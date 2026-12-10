module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.PairTrace
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.RaisedGrid

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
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
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (metricPerturbationPath convexPerturbation metricPerturbationPath_inner_of_mem convexPerturbation_gFibreOpBound_abs
    abs_convex_smallConstant_lt_one metricPerturbationPathDomain)
open DifferentialGeometry.SmoothRiemannianMetric
  (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference (exists_covDerivConnectionDifference_gQuadratic_le_of_jetEnvelope)
open DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField (abs_tensor_one_three_flat_eval_le_fibreNorm_mul_sqrt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

section DeTurckLieConnectionDifferenceDerivativeGridBrick

private lemma engineRem_le_deTurckLieConnectionDifferenceDerivativeGridWin (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (j : ℕ) :
    ∑ k ∈ Finset.range j,
        b (j - k) * Combinatorics.compositionGrid b (k + 1) ≤
      (∑ k ∈ Finset.range j,
        Combinatorics.compositionGridCount
        (j - k) * Combinatorics.compositionGridCount (k + 1)) *
        antidiagonalTupleGridPartialSum b (j + 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  have hg_nn : 0 ≤ Combinatorics.compositionGrid b (k + 1) :=
    Combinatorics.compositionGrid_nonneg b hb (k + 1)
  have h1 : b (j - k) ≤ Combinatorics.compositionGrid b (j - k) :=
    single_le_antidiagonalTupleGridPartialSum b hb (j - k) (by omega)
  have h2 : Combinatorics.compositionGrid b (j - k) *
      Combinatorics.compositionGrid b (k + 1) ≤
      (Combinatorics.compositionGridCount
        (j - k) * Combinatorics.compositionGridCount (k + 1)) *
        Combinatorics.compositionGrid b ((j - k) + (k + 1)) :=
    Combinatorics.compositionGrid_mul_le b hb (j - k) (k + 1)
  have h3 : Combinatorics.compositionGrid b ((j - k) +
    (k + 1)) ≤ antidiagonalTupleGridPartialSum b (j + 2) :=
    antidiagonalTupleGrid_le_partialSum b hb (by omega)
  calc b (j - k) * Combinatorics.compositionGrid b (k + 1)
      ≤ Combinatorics.compositionGrid b (j - k) *
          Combinatorics.compositionGrid b (k + 1) :=
        mul_le_mul_of_nonneg_right h1 hg_nn
    _ ≤ (Combinatorics.compositionGridCount
      (j - k) * Combinatorics.compositionGridCount (k + 1)) *
          Combinatorics.compositionGrid b ((j - k) + (k + 1)) := h2
    _ ≤ (Combinatorics.compositionGridCount
      (j - k) * Combinatorics.compositionGridCount
      (k + 1)) * antidiagonalTupleGridPartialSum b (j + 2) :=
        mul_le_mul_of_nonneg_left h3
          (mul_nonneg (Combinatorics.compositionGridCount_nonneg _)
            (Combinatorics.compositionGridCount_nonneg _))

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem connectionDifferenceSection_covariant_pointwise_tame_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ j, 0 ≤ Kc j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm
          (I := I) g₀ T) δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
          Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (j + 1) T).toSection x) +
          Kc j * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (j + 2) := by
  classical
  obtain ⟨Kt0, hKt0_nn, Kc0, hKc0_nn, hbot⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_topOrderSeparated_le (I := I) (M := M) g₀ hδ₀
  refine ⟨2 * Kt0, mul_nonneg (by norm_num) hKt0_nn,
    fun j => 2 * Kc0 j * (∑ k ∈ Finset.range j,
      Combinatorics.compositionGridCount
      (j - k) * Combinatorics.compositionGridCount (k + 1)),
    fun j => mul_nonneg (mul_nonneg (by norm_num) (hKc0_nn j))
      (Finset.sum_nonneg fun k _ =>
        mul_nonneg (Combinatorics.compositionGridCount_nonneg _)
          (Combinatorics.compositionGridCount_nonneg _)), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have heng := hbot g₁ T htie hδ_le hδ0 hbound j x
  set Hd : SmoothCcTensor g₀ 1 (2 + j) :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (Tensor.CovGrad.ConnectionDifference.raisedKoszul (I := I) g₀ g₁))
      (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁) with hHd_def
  have hhead : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x (Hd.toSection x) ≤
      Kt0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (j + 1) T).toSection x) := heng.1
  have hrem := heng.2
  have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x (Hd.toSection x) +
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
          Hd).toSection x) := by
    have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (2 + j) x
      (Hd.toSection x)
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) - Hd).toSection x)
    have key :
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x =
          Hd.toSection x +
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
              Hd).toSection x := by
      simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
      abel
    rw [key]
    exact hadd
  have hrem2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) - Hd).toSection x) ≤
      Kc0 j * ((∑ k ∈ Finset.range j,
        Combinatorics.compositionGridCount
        (j - k) * Combinatorics.compositionGridCount (k + 1)) *
        antidiagonalTupleGridPartialSum b (j + 2)) :=
    le_trans hrem (mul_le_mul_of_nonneg_left (engineRem_le_deTurckLieConnectionDifferenceDerivativeGridWin b hb j) (hKc0_nn j))
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
      ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x (Hd.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
            Hd).toSection x) := hsplit
    _ ≤ 2 * (Kt0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (j + 1) T).toSection x)) +
        2 * (Kc0 j * ((∑ k ∈ Finset.range j,
          Combinatorics.compositionGridCount
            (j - k) * Combinatorics.compositionGridCount
            (k + 1)) * antidiagonalTupleGridPartialSum b (j + 2))) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hhead (by norm_num))
            (mul_le_mul_of_nonneg_left hrem2 (by norm_num))
    _ = (2 * Kt0) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (j + 1) T).toSection x) +
        (2 * Kc0 j * (∑ k ∈ Finset.range j,
          Combinatorics.compositionGridCount
            (j - k) * Combinatorics.compositionGridCount
            (k + 1))) * antidiagonalTupleGridPartialSum b (j + 2) := by ring

omit [I.Boundaryless] in
private theorem exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeKernelRaised_topsep (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm
          (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
              (deTurckLieConnectionDifferenceDerivativeKernelRaisedCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          Kc i * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ := connectionDifferenceSection_covariant_antidiagonal_sum_bound
    (I := I) (M := M) g₀ hδ₀
  obtain ⟨KtopA, hKtopA_nn, KcA, hKcA_nn, hCAts⟩ :=
    connectionDifferenceSection_covariant_pointwise_tame_bound (I := I) (M := M) g₀ hδ₀
  obtain ⟨cbg, hcbg_nn, hcbg⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 1 3
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀))
  obtain ⟨cc, hcc_nn, hcc⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 1 2
    (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)
  set CQ1 : ℕ → ℝ := fun j => diagonalGridGrowthFactor (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * CA i' *
      ∑ l ∈ Finset.range (j + 1 - i'),
        CA l * antidiagonalTuplePairCount (i' + 2) (l + 2) with hCQ1_def
  set CQ2 : ℕ → ℝ := fun j => diagonalGridGrowthFactor (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * cc i' *
      ∑ l ∈ Finset.range (j + 1 - i'),
        CA l * antidiagonalTuplePairCount (i' + 2) (l + 2) with hCQ2_def
  set CQ3 : ℕ → ℝ := fun j => diagonalGridGrowthFactor (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * CA i' *
      ∑ l ∈ Finset.range (j + 1 - i'),
        cc l * antidiagonalTuplePairCount (i' + 2) (l + 2) with hCQ3_def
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
  refine ⟨128 * KtopA, by positivity,
    fun i => 2 * (2 * (2 * (2 * (2 * (2 * (2 * KcA (i + 1) + 2 * cbg i) + 2 * CQ1 i)
      + 2 * CQ2 i) + 2 * CQ1 i) + 2 * CQ3 i) + 2 * CQ1 i) + 2 * CQ3 i,
    fun i => by
      have h1 := hKcA_nn (i + 1)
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
    exact riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I)
      (M := M) g₀ 1 3 σ F
      (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ F)
      (fun y d => by
        rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x
  have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x) ≤
      KtopA * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
      KcA (i + 1) * W := by
    rw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 1 2 i
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) x]
    exact hCAts g₁ T htie hδ_le hδ0 hbound (i + 1) x
  have hA2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀))).toSection x) ≤
      cbg i * W := by
    refine le_trans (hcbg i x) ?_
    exact le_mul_of_one_le_right (hcbg_nn i) hW_ge1
  set A1 := CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) with hA1_def
  set A2 := CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀) with hA2_def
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
  linarith only [t1, t2, t3, t4, t5, t6, t7, hA1, hA2, hQ1, hQ2, hQ3,
    hP1_le, hP2_le, hP3_le, hP4_le,
    mul_assoc (128 : ℝ) KtopA (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))]

private lemma gridSplit_deTurckLieConnectionDifferenceDerivative (G cΦ0 τ Wtop Wrem gridB : ℝ) (i : ℕ) (pΦ qW : ℕ → ℝ)
    (hG_nn : 0 ≤ G) (hcΦ0 : 0 ≤ cΦ0) (hpΦ_nn : ∀ i', 0 ≤ pΦ i') (hqW_nn : ∀ l, 0 ≤ qW l)
    (hΦ0 : pΦ 0 ≤ cΦ0) (hWi : qW i ≤ Wtop * τ + Wrem)
    (hfull : G * ∑ i' ∈ Finset.range (i + 1),
        pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l ≤ gridB) :
    G * ∑ i' ∈ Finset.range (i + 1),
        pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l ≤
      G * cΦ0 * Wtop * τ + (G * cΦ0 * Wrem + gridB) := by
  classical
  have hqi_le_S0 : qW i ≤ ∑ l ∈ Finset.range (i + 1 - 0), qW l :=
    Finset.single_le_sum (f := qW) (fun l _ => hqW_nn l) (by rw [Finset.mem_range]; omega)
  have hpq_le : pΦ 0 * qW i ≤
      ∑ i' ∈ Finset.range (i + 1), pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l := by
    calc pΦ 0 * qW i
        ≤ pΦ 0 * ∑ l ∈ Finset.range (i + 1 - 0), qW l :=
          mul_le_mul_of_nonneg_left hqi_le_S0 (hpΦ_nn 0)
      _ ≤ ∑ i' ∈ Finset.range (i + 1), pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l :=
          Finset.single_le_sum
            (f := fun i' => pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l)
            (fun i' _ => mul_nonneg (hpΦ_nn i') (Finset.sum_nonneg fun l _ => hqW_nn l))
            (by rw [Finset.mem_range]; omega)
  have hcell : G * (pΦ 0 * qW i) ≤ G * (cΦ0 * (Wtop * τ + Wrem)) := by
    refine mul_le_mul_of_nonneg_left ?_ hG_nn
    calc pΦ 0 * qW i
        ≤ cΦ0 * qW i := mul_le_mul_of_nonneg_right hΦ0 (hqW_nn i)
      _ ≤ cΦ0 * (Wtop * τ + Wrem) := mul_le_mul_of_nonneg_left hWi hcΦ0
  have hrest : G * ((∑ i' ∈ Finset.range (i + 1),
      pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l) - pΦ 0 * qW i) ≤ gridB :=
    le_trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (hpΦ_nn 0) (hqW_nn i))) hG_nn) hfull
  calc G * ∑ i' ∈ Finset.range (i + 1), pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l
      = G * (pΦ 0 * qW i) +
          G * ((∑ i' ∈ Finset.range (i + 1),
            pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l) - pΦ 0 * qW i) := by ring
    _ ≤ G * (cΦ0 * (Wtop * τ + Wrem)) + gridB := add_le_add hcell hrest
    _ = G * cΦ0 * Wtop * τ + (G * cΦ0 * Wrem + gridB) := by ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma operatorFieldApplicationGrid_le_deTurckLieConnectionDifferenceDerivative (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ℕ)
    (pΦ cΦ qW cW : ℕ → ℝ)
    (hqW_nn : ∀ l, 0 ≤ qW l) (hcΦ_nn : ∀ i', 0 ≤ cΦ i') (hcW_nn : ∀ l, 0 ≤ cW l)
    (hΦ : ∀ i', i' ≤ i → pΦ i' ≤ cΦ i' * antidiagonalTupleGridPartialSum b (i' + 1))
    (hW : ∀ l, l ≤ i → qW l ≤ cW l * antidiagonalTupleGridPartialSum b (l + 3)) :
    diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
        pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l ≤
      (diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
        cΦ i' * ∑ l ∈ Finset.range (i + 1 - i'),
          cW l * antidiagonalTuplePairCount (i' + 1) (l + 3)) *
        antidiagonalTupleGridPartialSum b (i + 3) := by
  classical
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l ≤
      (cΦ i' * ∑ l ∈ Finset.range (i + 1 - i'),
        cW l * antidiagonalTuplePairCount (i' + 1) (l + 3)) *
        antidiagonalTupleGridPartialSum b (i + 3) := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hi'_le : i' ≤ i := by omega
    have hA1 : pΦ i' ≤ cΦ i' * antidiagonalTupleGridPartialSum b (i' + 1) := hΦ i' hi'_le
    have hA2 : (∑ l ∈ Finset.range (i + 1 - i'), qW l) ≤
        ∑ l ∈ Finset.range (i + 1 - i'), cW l * antidiagonalTupleGridPartialSum b (l + 3) :=
      Finset.sum_le_sum fun l hl => hW l (by rw [Finset.mem_range] at hl; omega)
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'), qW l :=
      Finset.sum_nonneg fun l _ => hqW_nn l
    have hA1_rhs_nn : 0 ≤ cΦ i' * antidiagonalTupleGridPartialSum b (i' + 1) :=
      mul_nonneg (hcΦ_nn i') (antidiagonalTupleGridPartialSum_nonneg b hb (i' + 1))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    rw [Finset.mul_sum]
    rw [show (cΦ i' * ∑ l ∈ Finset.range (i + 1 - i'),
        cW l * antidiagonalTuplePairCount (i' + 1) (l + 3)) * antidiagonalTupleGridPartialSum b
          (i + 3) =
        ∑ l ∈ Finset.range (i + 1 - i'),
          (cΦ i' * (cW l * antidiagonalTuplePairCount (i' + 1)
            (l + 3))) * antidiagonalTupleGridPartialSum b (i + 3) from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : antidiagonalTupleGridPartialSum b (i' + 1) * antidiagonalTupleGridPartialSum b
      (l + 3) ≤
        antidiagonalTuplePairCount (i' + 1) (l + 3) * antidiagonalTupleGridPartialSum b (i + 3) :=
      antidiagonalTupleGridPartialSum_mul_le b hb (i' + 1) (l + 3) (i + 3) (by omega)
    calc cΦ i' * antidiagonalTupleGridPartialSum b (i' + 1) *
      (cW l * antidiagonalTupleGridPartialSum b (l + 3))
        = (cΦ i' * cW l) * (antidiagonalTupleGridPartialSum b
          (i' + 1) * antidiagonalTupleGridPartialSum b (l + 3)) := by ring
      _ ≤ (cΦ i' * cW l) * (antidiagonalTuplePairCount (i' + 1)
        (l + 3) * antidiagonalTupleGridPartialSum b (i + 3)) :=
          mul_le_mul_of_nonneg_left hpair (mul_nonneg (hcΦ_nn i') (hcW_nn l))
      _ = (cΦ i' * (cW l * antidiagonalTuplePairCount (i' + 1)
        (l + 3))) * antidiagonalTupleGridPartialSum b (i + 3) := by ring
  calc diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
        pΦ i' * ∑ l ∈ Finset.range (i + 1 - i'), qW l
      ≤ diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
          (cΦ i' * ∑ l ∈ Finset.range (i + 1 - i'),
            cW l * antidiagonalTuplePairCount (i' + 1) (l + 3)) *
            antidiagonalTupleGridPartialSum b (i + 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (operatorFieldApplicationGdiag_nonneg (E := E) i)
    _ = (diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
          cΦ i' * ∑ l ∈ Finset.range (i + 1 - i'),
            cW l * antidiagonalTuplePairCount (i' + 1) (l + 3)) *
          antidiagonalTupleGridPartialSum b (i + 3) := by
        rw [← Finset.sum_mul, ← mul_assoc]

omit [I.Boundaryless] in
private theorem exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeLowered_topsep (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm
          (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
              (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          Kc i * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  obtain ⟨Ktop, hKtop_nn, Kc, hKc_nn, hker⟩ :=
    exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeKernelRaised_topsep (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨Ktop, hKtop_nn, Kc, hKc_nn, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  have hbridge : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (deTurckLieConnectionDifferenceDerivativeKernelRaisedCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
    have h := Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I)
      (M := M) g₀ 2
      (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg) i x
    rw [deTurckLieConnectionDifferenceDerivativeLoweredCc_raise_repr (I := I) (M := M) g₀ g₁ g_bg] at h
    exact h.symm
  rw [hbridge]
  exact hker g₁ T htie hδ_le hδ0 hbound i x

private lemma deTurckLieConnectionDifferenceDerivativeSym_add_bound
    (qL qPer Ktop Kc cPer CLT G τ W : ℝ)
    (hL : qL ≤ Ktop * τ + Kc * W)
    (hPer : qPer ≤ G * cPer * Ktop * τ + (G * cPer * (Kc * W) + CLT * W))
    (hKtop : 0 ≤ Ktop) (hτ : 0 ≤ τ) (hG : 1 ≤ G) :
    2 * qL + 2 * qPer ≤ (2 * Ktop * (1 + cPer)) * G * τ +
      (2 * Kc + 2 * G * cPer * Kc + 2 * CLT) * W := by
  have htop : 2 * Ktop + 2 * G * cPer * Ktop ≤
      (2 * Ktop * (1 + cPer)) * G := by
    have hkey : 0 ≤ Ktop * (G - 1) := mul_nonneg hKtop (sub_nonneg.mpr hG)
    nlinarith only [hkey]
  calc
    2 * qL + 2 * qPer ≤ 2 * (Ktop * τ + Kc * W) +
        2 * (G * cPer * Ktop * τ + (G * cPer * (Kc * W) + CLT * W)) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hPer (by norm_num))
    _ = (2 * Ktop + 2 * G * cPer * Ktop) * τ +
        (2 * Kc + 2 * G * cPer * Kc + 2 * CLT) * W := by ring
    _ ≤ (2 * Ktop * (1 + cPer)) * G * τ +
        (2 * Kc + 2 * G * cPer * Kc + 2 * CLT) * W :=
      add_le_add (mul_le_mul_of_nonneg_right htop hτ) (le_refl _)

private lemma deTurckLieConnectionDifferenceDerivativeSym_symm_bound
    (q Ktop Kc cPer CLT G τ W : ℝ)
    (hq : q ≤ (2 * Ktop * (1 + cPer)) * G * τ +
      (2 * Kc + 2 * G * cPer * Kc + 2 * CLT) * W) :
    2 * q + 2 * q ≤ (8 * Ktop * (1 + cPer)) * G * τ +
      (8 * Kc + 8 * G * cPer * Kc + 8 * CLT) * W := by
  calc
    2 * q + 2 * q ≤
        2 * ((2 * Ktop * (1 + cPer)) * G * τ +
          (2 * Kc + 2 * G * cPer * Kc + 2 * CLT) * W) +
        2 * ((2 * Ktop * (1 + cPer)) * G * τ +
          (2 * Kc + 2 * G * cPer * Kc + 2 * CLT) * W) :=
      add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num))
        (mul_le_mul_of_nonneg_left hq (by norm_num))
    _ = (8 * Ktop * (1 + cPer)) * G * τ +
        (8 * Kc + 8 * G * cPer * Kc + 8 * CLT) * W := by ring

omit [I.Boundaryless] in
private theorem exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeSym_topsep (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm
          (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
              (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
          Ktop * diagonalGridGrowthFactor (E := E) i *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          Kc i * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  classical
  obtain ⟨KtopL, hKtopL_nn, KcL, hKcL_nn, hL⟩ :=
    exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeLowered_topsep (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨CL, hCL_nn, hCL⟩ := exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeLowered_tgrid (I := I) (M := M) g₀ g_bg hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set cPer : ℝ := fr ^ 5 * δ₀ ^ 2 with hcPer_def
  have hcPer_nn : 0 ≤ cPer := by rw [hcPer_def]; positivity
  set CP : ℕ → ℝ := fun _ => fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) with hCP_def
  have hCP_nn : ∀ i', 0 ≤ CP i' := fun i' => by rw [hCP_def]; positivity
  set CLT : ℕ → ℝ := fun i => diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
    CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
      CL l * antidiagonalTuplePairCount (i' + 1) (l + 3) with hCLT_def
  have hCLT_nn : ∀ i, 0 ≤ CLT i := by
    intro i
    refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i) (Finset.sum_nonneg fun i' _ => ?_)
    exact mul_nonneg (hCP_nn i') (Finset.sum_nonneg fun l _ =>
      mul_nonneg (hCL_nn l) (DifferentialGeometry.Analysis.Sobolev.antidiagonalTuplePairCount_nonneg _ _))
  refine ⟨8 * KtopL * (1 + cPer),
      mul_nonneg (mul_nonneg (by norm_num) hKtopL_nn) (by positivity),
    fun i => 8 * KcL i + 8 * diagonalGridGrowthFactor (E := E) i * cPer * KcL i + 8 * CLT i,
    fun i => by
      have h1 := hKcL_nn i; have h2 := hCLT_nn i; have h3 := operatorFieldApplicationGdiag_nonneg (E := E) i
      positivity, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W : ℝ := antidiagonalTupleGridPartialSum b (i + 3) with hW_def
  have hW_nn : 0 ≤ W := antidiagonalTupleGridPartialSum_nonneg b hb (i + 3)
  have hτ_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 2)) x _
  have happ_nn : 0 ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
  have happ_ge1 : (1 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i := by
    rw [diagonalGridGrowthFactor]
    exact one_le_pow₀ (by
      have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
      linarith)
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
        have hδsq : δ ^ 2 ≤ δ₀ ^ 2 := by nlinarith only [hδ0, hδ_le]
        have hwin1 : (1 : ℝ) ≤ antidiagonalTupleGridPartialSum b
          (0 + 1) := one_le_antidiagonalTupleGridPartialSum b hb (by omega)
        have hle1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ fr ^ 2 * δ₀ ^ 2 :=
          le_trans h0 (mul_le_mul_of_nonneg_left hδsq (by positivity))
        calc fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
                (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
            ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2) := mul_le_mul_of_nonneg_left hle1 hfr3_nn
          _ ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ hfr3_nn; linarith
          _ ≤ (fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1)) * antidiagonalTupleGridPartialSum b (0 + 1) :=
              le_mul_of_one_le_right (by positivity) hwin1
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
        have hfac1 : (1 : ℝ) ≤ fr ^ 2 * δ₀ ^ 2 + 1 := le_add_of_nonneg_left (by positivity)
        have hwin_nn : 0 ≤ antidiagonalTupleGridPartialSum b
          ((m + 1) + 1) := antidiagonalTupleGridPartialSum_nonneg b hb _
        calc fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + 1)
                (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
            ≤ fr ^ 3 * antidiagonalTupleGridPartialSum b ((m + 1) + 1) :=
              mul_le_mul_of_nonneg_left (le_trans h1 (le_trans h2 h3)) hfr3_nn
          _ ≤ CP (m + 1) * antidiagonalTupleGridPartialSum b ((m + 1) + 1) := by
              rw [hCP_def]
              refine mul_le_mul_of_nonneg_right ?_ hwin_nn
              calc fr ^ 3 = fr ^ 3 * 1 := by ring
                _ ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) := mul_le_mul_of_nonneg_left hfac1 hfr3_nn
  have hPer0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + 0) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 0
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
          (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))).toSection x) ≤ cPer := by
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsert3_deTurckLieConnectionDifferenceDerivativePerturb_le (I := I) (M := M) g₀ T 0 x) ?_
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤
        fr ^ 2 * δ ^ 2 := by
      rw [CovariantGradient.iteratedCovGrad_zero]
      exact riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ T hδ0 hbound x
    have hδsq : δ ^ 2 ≤ δ₀ ^ 2 := by nlinarith only [hδ0, hδ_le]
    rw [hcPer_def]
    calc fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
        ≤ fr ^ 3 * (fr ^ 2 * δ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδsq (by positivity))
            (by positivity)
      _ = fr ^ 5 * δ₀ ^ 2 := by ring
  have hPer : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredPerturbCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) i * cPer * KtopL *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
        (diagonalGridGrowthFactor (E := E) i * cPer * (KcL i * W) + CLT i * W) := by
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ i 0 4 4
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3 (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I)
        (M := M) g₀ T))
      (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg) x) ?_
    exact gridSplit_deTurckLieConnectionDifferenceDerivative (diagonalGridGrowthFactor (E := E) i) cPer
      (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))
      KtopL (KcL i * W) (CLT i * W) i
      (fun i' => riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 i'
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))).toSection x))
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
      happ_nn hcPer_nn
      (fun i' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 (4 + i') x _)
      (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x _)
      hPer0 (hL g₁ T htie hδ_le hδ0 hbound i x)
      (le_trans (operatorFieldApplicationGrid_le_deTurckLieConnectionDifferenceDerivative b hb i
        (fun i' => riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 i'
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
              (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))).toSection x))
        CP
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
        CL
        (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x _)
        hCP_nn hCL_nn hPfac (fun l _ => hCL g₁ T htie hδ_le hδ0 hbound l x))
        (le_of_eq (by rw [hCLT_def, hW_def])))
  have hG1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredLinearizedCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
      (2 * KtopL * (1 + cPer)) * diagonalGridGrowthFactor (E := E) i *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
        (2 * KcL i + 2 * diagonalGridGrowthFactor (E := E) i * cPer * KcL i + 2 * CLT i) * W := by
    refine le_trans (DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 i
      (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)
      (deTurckLieConnectionDifferenceDerivativeLoweredPerturbCc (I := I) (M := M) g₀ T g₁ g_bg) x) ?_
    have hL0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
          (deTurckLieConnectionDifferenceDerivativeLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        KtopL * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) + KcL i * W :=
      hL g₁ T htie hδ_le hδ0 hbound i x
    exact deTurckLieConnectionDifferenceDerivativeSym_add_bound
      _ _ KtopL (KcL i) cPer (CLT i) (diagonalGridGrowthFactor (E := E) i) _ W
      hL0 hPer hKtopL_nn hτ_nn happ_ge1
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
  exact deTurckLieConnectionDifferenceDerivativeSym_symm_bound
    _ KtopL (KcL i) cPer (CLT i) (diagonalGridGrowthFactor (E := E) i) _ W hG1

private lemma deTurckLieConnectionDifferenceDerivCoeff_top_mul_bound
    (q fr Ktop Kc G τ W : ℝ)
    (hq : q ≤ Ktop * G * τ + Kc * W) :
    fr ^ 2 * q ≤ (fr ^ 2 * Ktop * G) * τ + fr ^ 2 * Kc * W := by
  calc
    fr ^ 2 * q ≤ fr ^ 2 * (Ktop * G * τ + Kc * W) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg fr)
    _ = (fr ^ 2 * Ktop * G) * τ + fr ^ 2 * Kc * W := by ring

private lemma deTurckLieConnectionDifferenceDerivCoeff_rem_mul_bound
    (q fr C W : ℝ) (hq : q ≤ C * W) :
    fr ^ 2 * q ≤ (fr * (fr * C)) * W := by
  calc
    fr ^ 2 * q ≤ fr ^ 2 * (C * W) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg fr)
    _ = (fr * (fr * C)) * W := by ring

private lemma deTurckLieConnectionDifferenceDerivCoeff_grid_reassoc
    (G C fr Ktop Kc Cf τ W : ℝ) :
    G * C * (fr ^ 2 * Ktop * G) * τ +
        (G * C * (fr ^ 2 * Kc * W) + Cf * W) =
      C * fr ^ 2 * Ktop * G * G * τ + (G * C * fr ^ 2 * Kc + Cf) * W := by
  ring

omit [I.Boundaryless] in
theorem deTurckLieConnectionDifferenceDerivCoeffField_covariant_pointwise_tame_bound (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm
          (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          Ktop * diagonalGridGrowthFactor (E := E) i * diagonalGridGrowthFactor (E := E) i *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
          Kc i * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  classical
  obtain ⟨CPT, hCPT_nn, hCPT⟩ := deTurckLieConnectionDifferenceDerivativePairTraceOperator_covariant_antidiagonal_sum_bound (I := I) (M := M) g₀ hδ₀
  obtain ⟨KtopS, hKtopS_nn, KcS, hKcS_nn, hSym⟩ :=
    exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeSym_topsep (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨CX, hCX_nn, hCX⟩ := exists_riemannianFiberNormSq_deTurckLieConnectionDifferenceDerivativeSym_tgrid (I := I) (M := M) g₀ g_bg hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set Cfield : ℕ → ℝ := fun i => diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
    CPT i' * ∑ l ∈ Finset.range (i + 1 - i'),
      (fr * (fr * CX l)) * antidiagonalTuplePairCount (i' + 1) (l + 3)
    with hCfield_def
  have hCfield_nn : ∀ i, 0 ≤ Cfield i := by
    intro i
    refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i) (Finset.sum_nonneg fun i' _ => ?_)
    exact mul_nonneg (hCPT_nn i') (Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l))) (DifferentialGeometry.Analysis.Sobolev.antidiagonalTuplePairCount_nonneg _ _))
  refine ⟨CPT 0 * fr ^ 2 * KtopS,
      mul_nonneg (mul_nonneg (hCPT_nn 0) (by positivity)) hKtopS_nn,
    fun i => diagonalGridGrowthFactor (E := E) i * CPT 0 * fr ^ 2 * KcS i + Cfield i,
    fun i => by
      have h1 := hKcS_nn i; have h2 := hCfield_nn i; have h3 := operatorFieldApplicationGdiag_nonneg (E := E) i
      have h4 := hCPT_nn 0
      positivity, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W : ℝ := antidiagonalTupleGridPartialSum b (i + 3) with hW_def
  have hW_nn : 0 ≤ W := antidiagonalTupleGridPartialSum_nonneg b hb (i + 3)
  have happ_nn : 0 ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
  have hXfr : ∀ l, riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x) ≤
      fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) := by
    intro l
    have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I)
        (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg))
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)))
        (fun y d => by rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
    rw [hperm]
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 1 (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)) l x
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
      (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg) l x
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg))).toSection x)
        ≤ fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 5 l
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 1
                (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) := h1
      _ ≤ fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x)) :=
          mul_le_mul_of_nonneg_left h2 hfr_nn
      _ = fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) := by
          rw [pow_two, mul_assoc]
  have hPT0 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + 0) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 0 (deTurckLieConnectionDifferenceDerivativePairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
      CPT 0 := by
    have h := hCPT g₁ T htie hδ_le hδ0 hbound 0 x
    rwa [show antidiagonalTupleGridPartialSum b (0 + 1) = 1 from by
          rw [antidiagonalTupleGridPartialSum, Finset.sum_range_one,
            Combinatorics.compositionGrid_zero],
        mul_one] at h
  have hWi : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x) ≤
      (fr ^ 2 * KtopS * diagonalGridGrowthFactor (E := E) i) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) +
        fr ^ 2 * KcS i * W := by
    refine le_trans (hXfr i) ?_
    exact deTurckLieConnectionDifferenceDerivCoeff_top_mul_bound
      _ fr KtopS (KcS i) (diagonalGridGrowthFactor (E := E) i) _ W
      (hSym g₁ T htie hδ_le hδ0 hbound i x)
  have hlift : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (deTurckLieConnectionDifferenceDerivativePairTraceOperator (I := I) (M := M) g₀ g₁)
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg))))).toSection x) := by
    rw [deTurckLieConnectionDifferenceDerivCoeffField_eq_pairTrace (I := I) (M := M) g₀ g_bg g₁ T htie]
    rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
    rw [show (((-1 : ℝ) • CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (deTurckLieConnectionDifferenceDerivativePairTraceOperator (I := I) (M := M) g₀ g₁)
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg))))).toSection x) =
        (-1 : ℝ) • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (deTurckLieConnectionDifferenceDerivativePairTraceOperator (I := I) (M := M) g₀ g₁)
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg))))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.riemannianFiberNormSq_smul_pt (I := I) (M := M) g₀ 2 (2 + i) x]
    simp only [neg_sq, one_pow, one_mul]
  rw [hlift]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ i 2 6 2 (deTurckLieConnectionDifferenceDerivativePairTraceOperator (I := I) (M := M) g₀ g₁)
    (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg))) x) ?_
  refine le_trans (gridSplit_deTurckLieConnectionDifferenceDerivative (diagonalGridGrowthFactor (E := E) i) (CPT 0)
    (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))
    (fr ^ 2 * KtopS * diagonalGridGrowthFactor (E := E) i) (fr ^ 2 * KcS i * W) (Cfield i * W) i
    (fun i' => riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 i' (deTurckLieConnectionDifferenceDerivativePairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x))
    (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x))
    happ_nn (hCPT_nn 0)
    (fun i' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 6 (2 + i') x _)
    (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _)
    hPT0 hWi
    (le_trans (operatorFieldApplicationGrid_le_deTurckLieConnectionDifferenceDerivative b hb i
      (fun i' => riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 i' (deTurckLieConnectionDifferenceDerivativePairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x))
      CPT
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSymCc (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x))
      (fun l => fr * (fr * CX l))
      (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _)
      hCPT_nn (fun l => mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l)))
      (fun i' _ => hCPT g₁ T htie hδ_le hδ0 hbound i' x)
      (fun l _ => le_trans (hXfr l)
        (deTurckLieConnectionDifferenceDerivCoeff_rem_mul_bound _ fr (CX l) _
          (hCX g₁ T htie hδ_le hδ0 hbound l x))))
      (le_of_eq (by rw [hCfield_def, hW_def])))) ?_
  exact le_of_eq (deTurckLieConnectionDifferenceDerivCoeff_grid_reassoc
    (diagonalGridGrowthFactor (E := E) i) (CPT 0) fr KtopS (KcS i) (Cfield i) _ W)

end DeTurckLieConnectionDifferenceDerivativeGridBrick

end DifferentialGeometry.Analysis.Sobolev

end

module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.CovariantOrderTerms.OrderOneKoszulTameEnvelope
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual.Window
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.CoefficientFields
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.KernelJetGrid

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem iteratedCovGrad_smul_real (g : SmoothRiemannianMetric I M) (r s j : ℕ) (c : ℝ)
    (w : SmoothCcTensor g r s) :
    CovariantGradient.iteratedCovGrad (I := I) g r s j (c • w) = c • CovariantGradient.iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [CovariantGradient.iteratedCovGrad_zero]
  | succ j ih => rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_succ, ih,
      DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad_smul]

theorem linearizedRicciConnectionDifferenceOrder1CoeffField_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨ΛΦ, KΦ, hΛΦ, hKΦ_nn, hΦfeed⟩ :=
    TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient_fiberNormSq_sup_and_jetL2_bound_of_uniform_jet_bound
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨ΛW, KW, hΛW, hKW_nn, hWfeed⟩ :=
    TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField_order0sup_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 4 3 2 4 i).choose *
      (ΛW ^ 2 * ∑ n ∈ Finset.range (i + 1), KΦ n
        + ΛΦ ^ 2 * ∑ l ∈ Finset.range (i + 1), KW l),
    fun i => by
      refine mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
          (I := I) (M := M) g₀ 4 3 2 4 i).choose_spec.1) (add_nonneg ?_ ?_)
      · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun n _ => hKΦ_nn n))
      · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun l _ => hKW_nn l)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  obtain ⟨hΦsup, hΦtame⟩ := hΦfeed g₁ P hδ_le hδ htie hPball
  obtain ⟨hWsup, hWtame⟩ := hWfeed g₁ P hδ_le hδ htie hPball
  obtain ⟨hgrid_int, hgrid_bound⟩ :=
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 4 3 2 4 i).choose_spec.2
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)
      ΛΦ ΛW hΛΦ hΛW hΦsup hWsup
  rw [TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp (I := I) (M := M) g₀ g₁]
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (2 + i)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)))
    (fun x => diagonalGridGrowthFactor (E := E) i *
      ∑ n ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)).toSection x)
          * ∑ l ∈ Finset.range (i + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
                  (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)).toSection x))
    (hgrid_int.const_mul (diagonalGridGrowthFactor (E := E) i))
    (fun x =>
      riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀
      i 3 4 2 (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁) x)
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  have hAnn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
  have hCnn : (0 : ℝ) ≤ (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 4 3 2 4 i).choose :=
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 4 3 2 4 i).choose_spec.1
  have hwin2_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSa : ∑ n ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
      (∑ n ∈ Finset.range (i + 1), KΦ n) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun n hn => ?_)
    refine le_trans (hΦtame n) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKΦ_nn n)
    have hsub : ∑ j ∈ Finset.range (n + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
      rw [Finset.mem_range] at hn
      omega
    linarith
  have hSc : ∑ l ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2 ≤
      (∑ l ∈ Finset.range (i + 1), KW l) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun l hl => ?_)
    refine le_trans (hWtame l) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKW_nn l)
    have hsub : ∑ j ∈ Finset.range (l + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
      rw [Finset.mem_range] at hl
      omega
    linarith
  calc diagonalGridGrowthFactor (E := E) i * ∫ x,
          (∑ n ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
                  (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)).toSection x)
              * ∑ l ∈ Finset.range (i + 1 - n),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
                      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)).toSection x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)
      ≤ diagonalGridGrowthFactor (E := E) i *
          ((exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 4 3 2 4 i).choose *
            (ΛW ^ 2 * ∑ n ∈ Finset.range (i + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
                  (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ^ 2
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (i + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
                  (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hgrid_bound hAnn
    _ ≤ diagonalGridGrowthFactor (E := E) i *
          ((exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 4 3 2 4 i).choose *
            ((ΛW ^ 2 * ∑ n ∈ Finset.range (i + 1), KΦ n
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (i + 1), KW l) *
              (1 + ∑ j ∈ Finset.range (i + 2),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCnn) hAnn
        have h1 := mul_le_mul_of_nonneg_left hSa (sq_nonneg ΛW)
        have h2 := mul_le_mul_of_nonneg_left hSc (sq_nonneg ΛΦ)
        nlinarith only [h1, h2]
    _ = diagonalGridGrowthFactor (E := E) i *
          (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
            (I := I) (M := M) g₀ 4 3 2 4 i).choose *
          (ΛW ^ 2 * ∑ n ∈ Finset.range (i + 1), KΦ n
            + ΛΦ ^ 2 * ∑ l ∈ Finset.range (i + 1), KW l) *
          (1 + ∑ j ∈ Finset.range (i + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        ring

private theorem norm_convexCombination_le_of_le {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) {s R : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(1 - s) • x + s • y‖ ≤ R := by
  have hx' : x ∈ Metric.closedBall (0 : V) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx
  have hy' : y ∈ Metric.closedBall (0 : V) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy
  have h1ms : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hconv := convex_closedBall (0 : V) R
  have hmem := hconv (x := x) hx' (y := y) hy' (a := 1 - s) (b := s) h1ms hs0 (by ring)
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

private theorem norm_sq_convexCombination_le {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖(1 - s) • x + s • y‖ ^ 2 ≤ ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · have h := norm_convexCombination_le_of_le x y hs0 hs1 hxy (le_refl ‖y‖)
    exact le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h)
      (le_add_of_nonneg_right (sq_nonneg ‖x‖))
  · have h := norm_convexCombination_le_of_le x y hs0 hs1 (le_refl ‖x‖) hyx
    exact le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h)
      (le_add_of_nonneg_left (sq_nonneg ‖y‖))

private theorem norm_sub_sq_le_of_sq_le {V : Type*} [SeminormedAddCommGroup V]
    (x y : V) {A B W : ℝ} (hx : ‖x‖ ^ 2 ≤ A * W) (hy : ‖y‖ ^ 2 ≤ B * W) :
    ‖x - y‖ ^ 2 ≤ (2 * A + 2 * B) * W := by
  nlinarith only [norm_sub_le x y, hx, hy, norm_nonneg x, norm_nonneg y,
    norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖)]

theorem exists_correctionTerm1Field_metricPerturbationPath_jetL2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s
                - linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨KA, hKA_nn, hKA⟩ :=
    linearizedRicciConnectionDifferenceOrder1CoeffField_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨KB, hKB_nn, hKB⟩ :=
    ricciFirstOrderKoszulCoeff_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * KA i + 2 * KB i,
    fun i => by linarith [hKA_nn i, hKB_nn i], ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := sub_nonneg.mpr hs1
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    calc
      (1 - s) * δ' + s * δ ≤ (1 - s) * δ₀ + s * δ₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hδ'_le h1ms)
          (mul_le_mul_of_nonneg_left hδ_le hs0)
      _ = δ₀ := by rw [sub_mul, one_mul, sub_add_cancel]
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul_real, iteratedCovGrad_smul_real]
    rw [heq]
    exact norm_convexCombination_le_of_le _ _ hs0 hs1 (hT'ball j hj) (hTball j hj)
  have hwin : ∀ j : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
    intro j
    have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul_real, iteratedCovGrad_smul_real]
    rw [heq]
    exact norm_sq_convexCombination_le _ _ hs0 hs1
  have hA : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
      KA i * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) :=
    hKA (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  have hB : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
      KB i * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) :=
    hKB (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i
  have hwinsum : ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    Finset.sum_le_sum (fun j _ => hwin j)
  have hA' : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
      KA i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
    refine le_trans hA (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hwinsum) (hKA_nn i))
  have hB' : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
      KB i * (1 + ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
    refine le_trans hB (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hwinsum) (hKB_nn i))
  rw [iteratedCovGrad_sub]
  exact norm_sub_sq_le_of_sq_le _ _ hA' hB'

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem correctionTerm0Combination_eq_order0_add_halfRiemann
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) :
    ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s
        - linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s
        + (3 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroCurvCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) =
      ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) := by
  rw [show ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s =
      ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) from rfl,
    show linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroCurvCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) from rfl,
    show (3 / 2 : ℝ) = 1 + 1 / 2 from by norm_num, add_smul, one_smul]
  abel

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem exists_riemannianFiberNormSq_iteratedCovGrad_fixedCoeffField_bound
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 2 2) :
    ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i S).toSection x) ≤ c i := by
  have h : ∀ i : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i S).toSection x) ≤ c := fun i =>
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i S)
  choose c hc0 hcb using h
  exact ⟨c, hc0, hcb⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_smul_value (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (x : M) (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

private def pJetGridWindow (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (i + 3), Combinatorics.compositionGrid b k

private lemma pJetGridWindow_nonneg (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ℕ) :
    0 ≤ pJetGridWindow b i :=
  Finset.sum_nonneg (fun k _ => Combinatorics.compositionGrid_nonneg b hb k)

private lemma one_le_pJetGridWindow (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ℕ) :
    1 ≤ pJetGridWindow b i := by
  rw [← Combinatorics.compositionGrid_zero b]
  exact Finset.single_le_sum
    (fun k _ => Combinatorics.compositionGrid_nonneg b hb k)
    (Finset.mem_range.mpr (by omega))

private lemma pJetGridWindow_mono (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {i i' : ℕ} (h : i ≤ i') :
    pJetGridWindow b i ≤ pJetGridWindow b i' := by
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (show i + 3 ≤ i' + 3 by omega)) ?_
  intro k _ _
  exact Combinatorics.compositionGrid_nonneg b hb k

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma pJetGridWindow_eq_tripleSum (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (x : M) (i : ℕ) :
    pJetGridWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) i =
      ∑ k ∈ Finset.range (i + 3),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := rfl

omit [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_linearizedRicciConnectionDifferenceOrder0Coeff_diagGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
  classical
  obtain ⟨CF, hCF_nn, hCF⟩ :=
    TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.ricciCometricFourTraceCoefficient_fiberNormSq_jet_le_antidiagonalTupleGridSum
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CK, hCK_nn, hCK⟩ :=
    TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField_jet_norm_sq_le_antidiagonalTupleGrid
      (I := I) (M := M) g₀ hδ₀
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ n ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (i + 1 - n),
        CF n * CK l * Sobolev.antidiagonalTupleGridWindowMulConst n (l + 2),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun l _ =>
        mul_nonneg (mul_nonneg (hCF_nn n) (hCK_nn l))
          (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg n (l + 2))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x) with hb_def
  have hb : ∀ j', 0 ≤ b j' :=
    fun j' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j') x _
  have hwin_nn : ∀ w : ℕ, 0 ≤ Sobolev.antidiagonalTupleGridWindow b w :=
    fun w => Sobolev.antidiagonalTupleGridWindow_nonneg b hb w
  have hF : ∀ n : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)).toSection x) ≤
      CF n * Sobolev.antidiagonalTupleGridWindow b (n + 1) :=
    fun n => hCF g₁ P htie hδ_le hδ0 hbound n x
  have hK : ∀ l : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 l
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x) ≤
      CK l * Sobolev.antidiagonalTupleGridWindow b (l + 3) :=
    fun l => hCK g₁ P htie hδ_le hδ0 hbound l x
  rw [TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0CoeffField_eq_ricciCometricFourTrace_comp_kernelField (I := I)
    (M := M) g₀ g₁]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ i 2 4 2 (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
    (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁) x) ?_
  have hterm : ∀ n ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 l
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x) ≤
      (∑ l ∈ Finset.range (i + 1 - n),
        CF n * CK l * Sobolev.antidiagonalTupleGridWindowMulConst n (l + 2)) *
        Sobolev.antidiagonalTupleGridWindow b (i + 3) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have h2 : (∑ l ∈ Finset.range (i + 1 - n),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 l
            (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - n),
          CK l * Sobolev.antidiagonalTupleGridWindow b (l + 3) :=
      Finset.sum_le_sum (fun l _ => hK l)
    have hprod : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)).toSection x) *
        (∑ l ∈ Finset.range (i + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 l
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x)) ≤
        (CF n * Sobolev.antidiagonalTupleGridWindow b (n + 1)) *
          ∑ l ∈ Finset.range (i + 1 - n),
            CK l * Sobolev.antidiagonalTupleGridWindow b (l + 3) :=
      mul_le_mul (hF n) h2
        (Finset.sum_nonneg (fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (4 + l) x _))
        (mul_nonneg (hCF_nn n) (hwin_nn (n + 1)))
    refine le_trans hprod ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun l hl => ?_)
    rw [Finset.mem_range] at hl
    have hww : Sobolev.antidiagonalTupleGridWindow b (n + 1) *
        Sobolev.antidiagonalTupleGridWindow b (l + 3) ≤
        Sobolev.antidiagonalTupleGridWindowMulConst n (l + 2) *
          Sobolev.antidiagonalTupleGridWindow b (n + l + 3) :=
      Sobolev.antidiagonalTupleGridWindow_mul_le b hb n (l + 2)
    have hmono : Sobolev.antidiagonalTupleGridWindow b (n + l + 3) ≤
        Sobolev.antidiagonalTupleGridWindow b (i + 3) :=
      Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hc_nn : (0 : ℝ) ≤ CF n * CK l := mul_nonneg (hCF_nn n) (hCK_nn l)
    calc (CF n * Sobolev.antidiagonalTupleGridWindow b (n + 1)) *
            (CK l * Sobolev.antidiagonalTupleGridWindow b (l + 3))
        = (CF n * CK l) * (Sobolev.antidiagonalTupleGridWindow b (n + 1) *
            Sobolev.antidiagonalTupleGridWindow b (l + 3)) := by ring
      _ ≤ (CF n * CK l) * (Sobolev.antidiagonalTupleGridWindowMulConst n (l + 2) *
            Sobolev.antidiagonalTupleGridWindow b (n + l + 3)) :=
          mul_le_mul_of_nonneg_left hww hc_nn
      _ ≤ (CF n * CK l) * (Sobolev.antidiagonalTupleGridWindowMulConst n (l + 2) *
            Sobolev.antidiagonalTupleGridWindow b (i + 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmono
              (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg n (l + 2)))
            hc_nn
      _ = CF n * CK l * Sobolev.antidiagonalTupleGridWindowMulConst n (l + 2) *
            Sobolev.antidiagonalTupleGridWindow b (i + 3) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← Finset.sum_mul]
  rw [show (∑ k ∈ Finset.range (i + 3),
      ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
      Sobolev.antidiagonalTupleGridWindow b (i + 3) from rfl]
  exact le_of_eq (by ring)

omit [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_linRicciConnectionDifferenceOrder0CoeffInputSymm_gridWindow_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
                  g₀ g₁))).toSection x) ≤
          C i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
  classical
  obtain ⟨CL, hCL_nn, hCL⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linearizedRicciConnectionDifferenceOrder0Coeff_diagGrid_le
      (I := I) (M := M) g₀ hδ₀
  have hSW_ex : ∀ q : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 q
          (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) ≤ c := fun q =>
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (2 + q)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 q (ccInputSlotSwapField (I := I) (M := M) g₀))
  choose SW hSW_nn hSW using hSW_ex
  refine ⟨fun i => ((i : ℝ) + 3) * ((1 / 2 : ℝ) * CL i +
      (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), CL i') *
        (∑ l ∈ Finset.range (i + 1), SW l))), ?_, ?_⟩
  · intro i
    have h2 : 0 ≤ ∑ i' ∈ Finset.range (i + 1), CL i' :=
      Finset.sum_nonneg fun i' _ => hCL_nn i'
    have h3 : 0 ≤ ∑ l ∈ Finset.range (i + 1), SW l :=
      Finset.sum_nonneg fun l _ => hSW_nn l
    have h4 : 0 ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
    have h1 : 0 ≤ CL i := hCL_nn i
    positivity
  · intro g₁ P htie δ hδ_le hδ0 hbound i x
    set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
    have hb_nn : ∀ l, 0 ≤ b l :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    have hPJW_nn : 0 ≤ pJetGridWindow b i := pJetGridWindow_nonneg b hb_nn i
    have hL : ∀ n : ℕ, n ≤ i →
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
              g₀ g₁)).toSection x) ≤
        CL n * pJetGridWindow b i := by
      intro n hn
      refine le_trans (hCL g₁ P htie hδ_le hδ0 hbound n x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCL_nn n)
      rw [← pJetGridWindow_eq_tripleSum (I := I) (M := M) g₀ P x n]
      exact pJetGridWindow_mono b hb_nn hn
    have hsubject : ccInputSlotSymm (I := I) (M := M) g₀
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁) =
        (1 / 2 : ℝ) • (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀)) := rfl
    rw [hsubject]
    have hsm : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        ((1 / 2 : ℝ) • (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀)))).toSection x =
        (1 / 2 : ℝ) • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) := by
      rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 i (1 / 2 : ℝ) _,
        SmoothCcTensor.toSection_smul]
      rfl
    rw [hsm, riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (1 / 2 : ℝ) _,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
    have hsplit : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)).toSection x
        + (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x := by
      rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
      rfl
    rw [hsplit]
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)) ?_
    have hLi := hL i (le_refl i)
    have hApp : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) ≤
        diagonalGridGrowthFactor (E := E) i * ((∑ i' ∈ Finset.range (i + 1), CL i') *
          ((∑ l ∈ Finset.range (i + 1), SW l) * pJetGridWindow b i)) := by
      refine le_trans
        (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
        (I := I) (M := M) g₀ i 2 2 2
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
        (ccInputSlotSwapField (I := I) (M := M) g₀) x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i' hi' => ?_
      rw [Finset.mem_range] at hi'
      have hswapsum : (∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)) ≤
          ∑ l ∈ Finset.range (i + 1), SW l := by
        refine le_trans (Finset.sum_le_sum fun l _ => hSW l x) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) ?_
        exact fun l _ _ => hSW_nn l
      have hLi' := hL i' (by omega)
      have hswap_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) :=
        Finset.sum_nonneg fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + l) x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i'
                (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
                  g₀ g₁)).toSection x) *
            ∑ l ∈ Finset.range (i + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
                  (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)
          ≤ (CL i' * pJetGridWindow b i) * (∑ l ∈ Finset.range (i + 1), SW l) :=
            mul_le_mul hLi' hswapsum hswap_nn (mul_nonneg (hCL_nn i') hPJW_nn)
        _ = CL i' * ((∑ l ∈ Finset.range (i + 1), SW l) * pJetGridWindow b i) := by ring
    have hconv : pJetGridWindow b i ≤
        ((i : ℝ) + 3) * Sobolev.boundedFactorGridWindow b (i + 2) (i + 3) := by
      calc pJetGridWindow b i
          = ∑ k ∈ Finset.range (i + 3), Combinatorics.compositionGrid b k := rfl
        _ ≤ ∑ k ∈ Finset.range (i + 3),
              Sobolev.boundedFactorGridWindow b (i + 2) (i + 3) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            rw [Finset.mem_range] at hk
            exact Sobolev.antidiagonalTupleGrid_le_boundedFactorGridWindow b hb_nn
              (by omega) (by omega)
        _ = ((i : ℝ) + 3) * Sobolev.boundedFactorGridWindow b (i + 2) (i + 3) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have hmid : (1 / 4 : ℝ) * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
              g₀ g₁)).toSection x)
        + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x)) ≤
        ((1 / 2 : ℝ) * CL i +
          (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), CL i')
            *
            (∑ l ∈ Finset.range (i + 1), SW l))) * pJetGridWindow b i := by
      nlinarith only [hLi, hApp]
    refine le_trans hmid ?_
    have hC0_nn : 0 ≤ (1 / 2 : ℝ) * CL i +
        (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), CL i') *
          (∑ l ∈ Finset.range (i + 1), SW l)) := by
      have h2 : 0 ≤ ∑ i' ∈ Finset.range (i + 1), CL i' :=
        Finset.sum_nonneg fun i' _ => hCL_nn i'
      have h3 : 0 ≤ ∑ l ∈ Finset.range (i + 1), SW l :=
        Finset.sum_nonneg fun l _ => hSW_nn l
      have h4 : 0 ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
      have h1 : 0 ≤ CL i := hCL_nn i
      positivity
    calc ((1 / 2 : ℝ) * CL i +
          (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), CL i')
            *
            (∑ l ∈ Finset.range (i + 1), SW l))) * pJetGridWindow b i
        ≤ ((1 / 2 : ℝ) * CL i +
            (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
              (∑ i' ∈ Finset.range (i + 1), CL i') *
              (∑ l ∈ Finset.range (i + 1), SW l))) *
            (((i : ℝ) + 3) * Sobolev.boundedFactorGridWindow b (i + 2) (i + 3)) :=
          mul_le_mul_of_nonneg_left hconv hC0_nn
      _ = ((i : ℝ) + 3) * ((1 / 2 : ℝ) * CL i +
            (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
              (∑ i' ∈ Finset.range (i + 1), CL i') *
              (∑ l ∈ Finset.range (i + 1), SW l))) *
            Sobolev.boundedFactorGridWindow b (i + 2) (i + 3) := by ring

theorem riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfBackgroundDiffCombSymm_gridWindow_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                  + (1 / 2 : ℝ) • (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
                      - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)))).toSection
              x) ≤
          C i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
  classical
  obtain ⟨CQ, hCQ_nn, hCQ⟩ :=
    TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.ricciOrderZeroCommutatorCoefficientField_inputSlotSymm_fiberNormSq_jet_le_gridWindow
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CB, hCB_nn, hCB⟩ :=
    TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.backgroundRicciCommutatorDiffDecompositionRemainderField_input_symm_jet_norm_sq_le_gridWindow
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CL, hCL_nn, hCL⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linRicciConnectionDifferenceOrder0CoeffInputSymm_gridWindow_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CK, hCK_nn, hCK⟩ :=
    TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.decompositionKernelContractionField_input_symm_jet_norm_sq_le_gridWindow
      (I := I) (M := M) g₀ hδ₀
  let C : ℕ → ℝ := fun i => 8 * CQ i + 8 * CB i + 4 * CL i + 2 * CK i
  have hC : ∀ i, 0 ≤ C i := by
    intro i
    dsimp [C]
    have := hCQ_nn i
    have := hCB_nn i
    have := hCL_nn i
    have := hCK_nn i
    linarith
  apply Exists.intro C
  apply And.intro hC
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  let b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)
  have hb_nn : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have hPsymm' : ∀ (y : M) (v w : TangentSpace I y),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) y v w =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) y w v := by
    intro y v w
    rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y v w,
      Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y w v,
      ccTensorBilinSymm_apply, ccTensorBilinSymm_apply]
    ring
  have htie' : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) y v w := by
    intro y v w
    rw [show ccTensorBilinSymm (I := I) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) y v w =
        (1 / 2 : ℝ) * (Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) y
          v w
          + Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) y w v)
            from by
      rw [ccTensorBilinSymm_apply]]
    rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y v w,
      Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P y w v,
      ccTensorBilinSymm_apply, ccTensorBilinSymm_apply, htie y v w,
      ccTensorBilinSymm_apply]
    ring
  rw [ResidualCoefficient.linearizedRicciConnectionDifferenceOrder0RiemannHalfBackgroundDiffCombInputSymm_eq_residualFieldSum
    (I := I) (M := M) g₀ g₁ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) htie' hPsymm']
  let Q : TensorRSSpace 2 (2 + i) I x :=
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁))).toSection x
  let B : TensorRSSpace 2 (2 + i) I x :=
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (ResidualCoefficient.backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁))).toSection x
  let L : TensorRSSpace 2 (2 + i) I x :=
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁))).toSection x
  let K : TensorRSSpace 2 (2 + i) I x :=
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (ResidualCoefficient.decompositionKernelContractionField (I := I) (M := M) g₀ g₁
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))
          (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1))).toSection x
  have hsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
          (ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁)
        + ccInputSlotSymm (I := I) (M := M) g₀
            (ResidualCoefficient.backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁)
        + ccInputSlotSymm (I := I) (M := M) g₀
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
        + ccInputSlotSymm (I := I) (M := M) g₀
            (ResidualCoefficient.decompositionKernelContractionField (I := I) (M := M) g₀ g₁
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1))).toSection x =
      (((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (ccInputSlotSymm (I := I) (M := M) g₀
            (ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁))).toSection x
        + (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ccInputSlotSymm (I := I) (M := M) g₀
              (ResidualCoefficient.backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀
                g₁))).toSection x)
        + (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ccInputSlotSymm (I := I) (M := M) g₀
              (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M)
                g₀ g₁))).toSection x)
        + (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ccInputSlotSymm (I := I) (M := M) g₀
              (ResidualCoefficient.decompositionKernelContractionField (I := I) (M := M) g₀ g₁
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))
                (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
                (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1))).toSection x := by
    rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, iteratedCovGrad_add (I := I) g₀ 2 2 i _ _,
      iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_add]
    rfl
  rw [hsec]
  change riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (((Q + B) + L) + K) ≤
    C i *
      Sobolev.boundedFactorGridWindow b (i + 2) (i + 3)
  have p1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
    ((Q + B) + L) K
  have p2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
    (Q + B) L
  have p3 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
    Q B
  have hjets_mono : Sobolev.boundedFactorGridWindow b (i + 1) (i + 3) ≤
      Sobolev.boundedFactorGridWindow b (i + 2) (i + 3) :=
    Sobolev.boundedFactorGridWindow_mono b hb_nn (by omega) (le_refl _)
  have hQ' : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      Q ≤
      CQ i * Sobolev.boundedFactorGridWindow b (i + 2) (i + 3) :=
    le_trans (hCQ g₁ P htie hδ_le hδ0 hbound i x)
      (mul_le_mul_of_nonneg_left hjets_mono (hCQ_nn i))
  have hB' : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      B ≤
      CB i * Sobolev.boundedFactorGridWindow b (i + 2) (i + 3) :=
    le_trans (hCB g₁ P htie hδ_le hδ0 hbound i x)
      (mul_le_mul_of_nonneg_left hjets_mono (hCB_nn i))
  have hL' : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x L ≤
      CL i * Sobolev.boundedFactorGridWindow b (i + 2) (i + 3) :=
    hCL g₁ P htie hδ_le hδ0 hbound i x
  have hK' : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x K ≤
      CK i * Sobolev.boundedFactorGridWindow b (i + 2) (i + 3) :=
    hCK g₁ P htie hδ_le hδ0 hbound i x
  linarith

theorem riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfCombInputSymm_gridWindow_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                  + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))).toSection
              x) ≤
          C i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
  classical
  obtain ⟨C1, hC1_nn, hgrid1⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfBackgroundDiffCombSymm_gridWindow_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cbg, hcbg_nn, hcbg⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_fixedCoeffField_bound (I := I) (M := M) g₀
      (ccInputSlotSymm (I := I) (M := M) g₀
        ((1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))
  refine ⟨fun i => 2 * C1 i + 2 * cbg i,
    fun i => by have := hC1_nn i; have := hcbg_nn i; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  have hb_nn : ∀ l : ℕ, 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have hW_ge1 : 1 ≤ Sobolev.boundedFactorGridWindow
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) :=
    Sobolev.one_le_boundedFactorGridWindow _ hb_nn (by omega)
  have harg : ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
      + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ =
      (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
        + (1 / 2 : ℝ) • (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
            - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))
      + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ := by
    rw [smul_sub]
    abel
  have hsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ccInputSlotSymm (I := I) (M := M) g₀
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))).toSection x =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ccInputSlotSymm (I := I) (M := M) g₀
          (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
                - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)))).toSection x
      + (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (ccInputSlotSymm (I := I) (M := M) g₀
            ((1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))).toSection x := by
    rw [show ccInputSlotSymm (I := I) (M := M) g₀
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁) =
        ccInputSlotSymm (I := I) (M := M) g₀
          (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
                - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))
        + ccInputSlotSymm (I := I) (M := M) g₀
            ((1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) from by
      rw [harg, ccInputSlotSymm_add]]
    rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
    rfl
  rw [hsec]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
  have h1 := hgrid1 g₁ P htie hδ_le hδ0 hbound i x
  have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ccInputSlotSymm (I := I) (M := M) g₀
          ((1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))).toSection x) ≤
      cbg i * Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
    refine le_trans (hcbg i x) ?_
    nth_rewrite 1 [← mul_one (cbg i)]
    exact mul_le_mul_of_nonneg_left hW_ge1 (hcbg_nn i)
  rw [show (2 * C1 i + 2 * cbg i) * Sobolev.boundedFactorGridWindow
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) =
      2 * (C1 i * Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3))
      + 2 * (cbg i * Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3)) from by ring]
  linarith

omit [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfCombInputAsymmRem_diagGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              ((ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                  + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
                - ccInputSlotSymm (I := I) (M := M) g₀
                  (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                    + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))).toSection
              x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
  classical
  obtain ⟨C0, hC0_nn, hC0⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linearizedRicciConnectionDifferenceOrder0Coeff_diagGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    exists_ricciOrderZeroRiemannCoeff_sub_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cbg, hcbg_nn, hcbg⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_fixedCoeffField_bound (I := I) (M := M) g₀
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)
  obtain ⟨csw, hcsw_nn, hcsw⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_fixedCoeffField_bound (I := I) (M := M) g₀
      (ccInputSlotSwapField (I := I) (M := M) g₀)
  refine ⟨fun i => 1 / 2 * (2 * C0 i + CD i + cbg i)
      + 1 / 2 * (diagonalGridGrowthFactor (E := E) i *
        ((∑ n ∈ Finset.range (i + 1), (2 * C0 n + CD n + cbg n)) *
          ∑ l ∈ Finset.range (i + 1), csw l)),
    fun i => ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ 2 * C0 i + CD i + cbg i := by
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hC0_nn i))
        (hCD_nn i)) (hcbg_nn i)
    have h2 : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i *
        ((∑ n ∈ Finset.range (i + 1), (2 * C0 n + CD n + cbg n)) *
          ∑ l ∈ Finset.range (i + 1), csw l) :=
      mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (mul_nonneg
          (Finset.sum_nonneg (fun n _ => by
            exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hC0_nn n))
              (hCD_nn n)) (hcbg_nn n)))
          (Finset.sum_nonneg (fun l _ => hcsw_nn l)))
    exact add_nonneg (mul_nonneg (by norm_num) h1) (mul_nonneg (by norm_num) h2)
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  let L := ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
  let R₁ := Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁
  let R₀ := Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀
  let S := ccInputSlotSwapField (I := I) (M := M) g₀
  let G := L + (1 / 2 : ℝ) • R₁
  let b : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)
  have hsec_add (n : ℕ) (A B : SmoothCcTensor g₀ 2 2) :
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n (A + B)).toSection x =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n A).toSection x
          + (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n B).toSection x := by
    rw [iteratedCovGrad_add (I := I) g₀ 2 2 n A B, SmoothCcTensor.toSection_add]
    rfl
  have hsec_sub (n : ℕ) (A B : SmoothCcTensor g₀ 2 2) :
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n (A - B)).toSection x =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n A).toSection x
          - (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n B).toSection x := by
    rw [iteratedCovGrad_sub (I := I) g₀ 2 2 n A B, SmoothCcTensor.toSection_sub]
    rfl
  have hsec_smul (n : ℕ) (c : ℝ) (A : SmoothCcTensor g₀ 2 2) :
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n (c • A)).toSection x =
        c • (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n A).toSection x := by
    rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 n c A, SmoothCcTensor.toSection_smul]
    rfl
  have hb : ∀ j : ℕ, 0 ≤ b j :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  rw [← pJetGridWindow_eq_tripleSum (I := I) (M := M) g₀ P x i]
  change riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (G - ccInputSlotSymm (I := I) (M := M) g₀ G)).toSection x) ≤ _ * pJetGridWindow b i
  have hW1 : 1 ≤ pJetGridWindow
      b i :=
    one_le_pJetGridWindow _ hb i
  have hW_nn : 0 ≤ pJetGridWindow
      b i :=
    le_trans zero_le_one hW1
  have hG : ∀ n : ℕ, n ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
            G).toSection
            x) ≤
        (2 * C0 n + CD n + cbg n) *
          pJetGridWindow b i := by
    intro n hn
    have hWmono : pJetGridWindow
        b n ≤
        pJetGridWindow b i :=
      pJetGridWindow_mono _ hb hn
    have hO0 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
          L).toSection x) ≤
        C0 n * pJetGridWindow b n := by
      rw [pJetGridWindow_eq_tripleSum (I := I) (M := M) g₀ P x n]
      exact hC0 g₁ P htie hδ_le hδ0 hbound n x
    have hbgd : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
          (R₁
            - R₀)).toSection x) ≤
        CD n * pJetGridWindow b n := by
      rw [pJetGridWindow_eq_tripleSum (I := I) (M := M) g₀ P x n]
      exact hCD g₁ P htie hδ_le hδ0 hbound n x
    have hfix : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
          R₀).toSection x) ≤ cbg n :=
      hcbg n x
    have hsec2 : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
        R₁).toSection x =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
          (R₁
            - R₀)).toSection x
        + (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
            R₀).toSection x := by
      simpa only [sub_add_cancel] using hsec_add n (R₁ - R₀) R₀
    have hV : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
          R₁).toSection x) ≤
        2 * (CD n * pJetGridWindow b n)
          + 2 * cbg n := by
      rw [hsec2]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + n) x _ _) ?_
      exact add_le_add (mul_le_mul_of_nonneg_left hbgd (by norm_num))
        (mul_le_mul_of_nonneg_left hfix (by norm_num))
    have hsm : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
        ((1 / 2 : ℝ) • R₁)).toSection x =
        (1 / 2 : ℝ) • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
          R₁).toSection x) := by
      exact hsec_smul n (1 / 2) R₁
    have hsecG : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
        G).toSection x =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
          L).toSection x
        + (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
            ((1 / 2 : ℝ) • R₁)).toSection x := by
      exact hsec_add n L ((1 / 2 : ℝ) • R₁)
    rw [hsecG, hsm]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + n) x _ _) ?_
    rw [riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + n) x (1 / 2 : ℝ) _,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
    have e1 : C0 n * pJetGridWindow b n ≤
        C0 n * pJetGridWindow b i :=
      mul_le_mul_of_nonneg_left hWmono (hC0_nn n)
    have e2 : CD n * pJetGridWindow b n ≤
        CD n * pJetGridWindow b i :=
      mul_le_mul_of_nonneg_left hWmono (hCD_nn n)
    have e3 : cbg n ≤ cbg n * pJetGridWindow b i :=
      le_mul_of_one_le_right (hcbg_nn n) hW1
    have hcombine (u v c d b w z : ℝ)
        (hu : u ≤ c * w) (hv : v ≤ 2 * (d * w) + 2 * b)
        (hc : c * w ≤ c * z) (hd : d * w ≤ d * z) (hb : b ≤ b * z) :
        2 * u + 2 * (1 / 4 * v) ≤ (2 * c + d + b) * z := by
      linarith only [hu, hv, hc, hd, hb]
    exact hcombine _ _ _ _ _ _ _ hO0 hV e1 e2 e3
  have hXb : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
          G
          S)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) i *
        ((∑ n ∈ Finset.range (i + 1), (2 * C0 n + CD n + cbg n)) *
          ∑ l ∈ Finset.range (i + 1), csw l) *
        pJetGridWindow b i := by
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ i 2 2 2
      G
      S x) ?_
    have hterm : ∀ n ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
              G).toSection
              x) *
          ∑ l ∈ Finset.range (i + 1 - n),
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
                S).toSection x) ≤
        ((2 * C0 n + CD n + cbg n) * ∑ l ∈ Finset.range (i + 1), csw l) *
          pJetGridWindow b i := by
      intro n hn
      rw [Finset.mem_range] at hn
      have h1 := hG n (by omega)
      have h2 : (∑ l ∈ Finset.range (i + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
              S).toSection x)) ≤
          ∑ l ∈ Finset.range (i + 1), csw l := by
        refine le_trans (Finset.sum_le_sum (fun l _ => hcsw l x)) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) ?_
        intro l _ _
        exact hcsw_nn l
      have hsw_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
              S).toSection x) :=
        Finset.sum_nonneg (fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + l) x _)
      have hKW_nn : 0 ≤ (2 * C0 n + CD n + cbg n) *
          pJetGridWindow b i :=
        mul_nonneg (by exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hC0_nn n))
              (hCD_nn n)) (hcbg_nn n)) hW_nn
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 n
              G).toSection
              x) *
            ∑ l ∈ Finset.range (i + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
                  S).toSection x)
          ≤ ((2 * C0 n + CD n + cbg n) *
              pJetGridWindow b i) *
              ∑ l ∈ Finset.range (i + 1), csw l :=
            mul_le_mul h1 h2 hsw_nn hKW_nn
        _ = ((2 * C0 n + CD n + cbg n) * ∑ l ∈ Finset.range (i + 1), csw l) *
              pJetGridWindow b i := by
            rw [mul_assoc, mul_comm (pJetGridWindow _ i) _, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
      (operatorFieldApplicationGdiag_nonneg (E := E) i)) (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc]
  rw [sub_ccInputSlotSymm_eq_half_smul_sub_ccOperatorFieldComp (I := I) (M := M) g₀
    G]
  have hmain : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      ((1 / 2 : ℝ) • (G
        - OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
          G
          S))).toSection x =
      (1 / 2 : ℝ) • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (G
          - OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            G
            S)).toSection x) := by
    exact hsec_smul i (1 / 2) _
  rw [hmain, riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (1 / 2 : ℝ) _,
    show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
  have hsub : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (G
        - OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
          G
          S)).toSection x =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        G).toSection x
      - (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            G
            S)).toSection x := by
    exact hsec_sub i _ _
  rw [hsub]
  refine le_trans (mul_le_mul_of_nonneg_left
    (riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 2 (2 + i) x _ _)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)) ?_
  have hGi := hG i le_rfl
  have hcombine (u v c d w : ℝ) (hu : u ≤ c * w) (hv : v ≤ d * w) :
      1 / 4 * (2 * u + 2 * v) ≤ (1 / 2 * c + 1 / 2 * d) * w := by
    linarith only [hu, hv]
  exact hcombine _ _ _ _ _ hGi hXb

theorem linearizedRicciConnectionDifferenceOrder0RiemannHalfCombination_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨CS, hCS_nn, hgridS⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfCombInputSymm_gridWindow_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CG, hCG_nn, hgridG⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_linRicciOrder0RiemannHalfCombInputAsymmRem_diagGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders
      (I := I) (M := M) g₀ a ha_super hR
  obtain ⟨Kt, hKt_nn, hKt⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => 2 * (CS i * ((1 + R ^ 2) * Kflat (i + 1)))
      + 2 * (CG i * ((1 + R ^ 2) * ∑ k ∈ Finset.range (i + 3), Kt k)),
    fun i => by
      have h1 : (0 : ℝ) ≤ CS i * ((1 + R ^ 2) * Kflat (i + 1)) :=
        mul_nonneg (hCS_nn i) (mul_nonneg (by positivity) (hKflat_nn (i + 1)))
      have h2 : (0 : ℝ) ≤ CG i * ((1 + R ^ 2) * ∑ k ∈ Finset.range (i + 3), Kt k) :=
        mul_nonneg (hCG_nn i) (mul_nonneg (by positivity)
          (Finset.sum_nonneg (fun k _ => hKt_nn k)))
      linarith, ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  have hwin_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    obtain ⟨hWint₀, hWbound₀⟩ := hKflat P hPball (i + 1)
    have hWint : MeasureTheory.Integrable
        (fun x => Sobolev.boundedFactorGridWindow
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) := hWint₀
    have hWbound : (∫ x, Sobolev.boundedFactorGridWindow
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        Kflat (i + 1) * (1 + ∑ j ∈ Finset.range (i + 3),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := hWbound₀
    have hsplit : ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
        + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ =
        ccInputSlotSymm (I := I) (M := M) g₀
          (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
        + ((ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
            + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
          - ccInputSlotSymm (I := I) (M := M) g₀
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
              + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)) := by
      abel
    have hF_int : MeasureTheory.Integrable
        (fun x => 2 * (CS i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4))
          + 2 * (CG i * ∑ k ∈ Finset.range (i + 3),
              ∑ n ∈ Finset.range (k + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
      refine MeasureTheory.Integrable.add ?_ ?_
      · exact (hWint.const_mul (CS i)).const_mul 2
      · exact ((MeasureTheory.integrable_finsetSum _
          (fun k hk => (hKt P hPball k).1)).const_mul (CG i)).const_mul 2
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))
      (fun x => 2 * (CS i * Sobolev.boundedFactorGridWindow
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4))
        + 2 * (CG i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
      hF_int
      (fun x => by
        have hsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
              + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)).toSection x =
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                  + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁))).toSection x
            + (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
                ((ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                    + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)
                  - ccInputSlotSymm (I := I) (M := M) g₀
                    (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
                      + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
                        g₁))).toSection x := by
          conv_lhs => rw [hsplit]
          rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
          rfl
        rw [hsec]
        refine le_trans
          (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
        have h1 := hgridS g₁ P htie hδ_le hδ0 hδ i x
        have hb_nn : ∀ l : ℕ, 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) :=
          fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
        have h1' := le_trans h1 (mul_le_mul_of_nonneg_left
          (Sobolev.boundedFactorGridWindow_mono
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) hb_nn
            (le_refl (i + 2)) (by omega : i + 3 ≤ i + 4)) (hCS_nn i))
        have h2 := hgridG g₁ P htie hδ_le hδ0 hδ i x
        linarith)
    refine le_trans key ?_
    rw [MeasureTheory.integral_add ((hWint.const_mul (CS i)).const_mul 2)
        (((MeasureTheory.integrable_finsetSum _
          (fun k hk => (hKt P hPball k).1)).const_mul (CG i)).const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun k hk => (hKt P hPball k).1)]
    have htopP : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ≤ R :=
      hPball (i + 2) (by omega)
    have hlayer : ∀ k ∈ Finset.range (i + 3),
        (∫ x, ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        Kt k * ((1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      refine le_trans (hKt P hPball k).2 ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKt_nn k)
      have hsub : ∑ j ∈ Finset.range (k + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
          ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
        omega
      have htail : ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 =
          (∑ j ∈ Finset.range (i + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
            + ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 := by
        rw [Finset.sum_range_succ]
      have htop_sq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 ≤ R ^ 2 := by
        have := norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P)
        nlinarith only [htopP, this, hR]
      nlinarith only [hwin_nn, htop_sq, hsub, htail, sq_nonneg R]
    have hsum_le : ∑ k ∈ Finset.range (i + 3),
        (∫ x, ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (∑ k ∈ Finset.range (i + 3), Kt k) * ((1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hlayer
    have hS_le : CS i * ∫ x, Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 4)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) ≤
        CS i * (((1 + R ^ 2) * Kflat (i + 1)) * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (le_trans hWbound ?_) (hCS_nn i)
      have htail : ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 =
          (∑ j ∈ Finset.range (i + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
            + ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 := by
        rw [Finset.sum_range_succ]
      have htop_sq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 ≤ R ^ 2 := by
        have := norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P)
        nlinarith only [htopP, this, hR]
      have habs : 1 + ∑ j ∈ Finset.range (i + 3),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
          (1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        nlinarith only [hwin_nn, htop_sq, htail, sq_nonneg R]
      calc Kflat (i + 1) * (1 + ∑ j ∈ Finset.range (i + 3),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
          ≤ Kflat (i + 1) * ((1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left habs (hKflat_nn (i + 1))
        _ = ((1 + R ^ 2) * Kflat (i + 1)) * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring
    have hG_le : CG i * ∑ k ∈ Finset.range (i + 3),
        (∫ x, ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        CG i * ((∑ k ∈ Finset.range (i + 3), Kt k) *
          ((1 + R ^ 2) * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left hsum_le (hCG_nn i)
    nlinarith only [hS_le, hG_le]
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
          + (1 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    have h1 : (0 : ℝ) ≤ CS i * ((1 + R ^ 2) * Kflat (i + 1)) :=
      mul_nonneg (hCS_nn i) (mul_nonneg (by positivity) (hKflat_nn (i + 1)))
    have h2 : (0 : ℝ) ≤ CG i * ((1 + R ^ 2) * ∑ k ∈ Finset.range (i + 3), Kt k) :=
      mul_nonneg (hCG_nn i) (mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun k _ => hKt_nn k)))
    nlinarith only [hwin_nn, h1, h2]

theorem exists_correctionTerm0Field_metricPerturbationPath_jetL2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s
                - linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s
                + (3 / 2 : ℝ) • Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroCurvCoeff (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨K0, hK0_nn, hK0⟩ :=
    linearizedRicciConnectionDifferenceOrder0RiemannHalfCombination_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨K0, hK0_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := sub_nonneg.mpr hs1
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    calc
      (1 - s) * δ' + s * δ ≤ (1 - s) * δ₀ + s * δ₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hδ'_le h1ms)
          (mul_le_mul_of_nonneg_left hδ_le hs0)
      _ = δ₀ := by rw [sub_mul, one_mul, sub_add_cancel]
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul_real, iteratedCovGrad_smul_real]
    rw [heq]
    exact norm_convexCombination_le_of_le _ _ hs0 hs1 (hT'ball j hj) (hTball j hj)
  have hwin : ∀ j : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
    intro j
    have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, iteratedCovGrad_smul_real, iteratedCovGrad_smul_real]
    rw [heq]
    exact norm_sq_convexCombination_le _ _ hs0 hs1
  rw [correctionTerm0Combination_eq_order0_add_halfRiemann (I := I) (M := M) g₀ T T' hδ hδ' s]
  have hmain := hK0 (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) hδP_le hδP htie hPball i hi
  refine le_trans hmain ?_
  have hwinsum : ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
      ∑ j ∈ Finset.range (i + 2),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    Finset.sum_le_sum (fun j _ => hwin j)
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hwinsum) (hK0_nn i)




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields

end

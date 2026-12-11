module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.ResidualCoefficientUniformBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.Basic
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LinearizedIdentity
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.EmptyNorm

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem exists_ricciOrderZeroConnectionDifferenceCommutatorCoefficientField_metricPerturbationPath_fiberNormSq_uniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
              ((ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) ≤ Λ := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ :=
    TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.exists_ricciOrderZeroCommutatorCoefficientField_fiberNormSq_jet_le_gridWindow (I := I)
      (M := M) g₀ hδ₁_lt
  obtain ⟨Csob, hCsob_nn, hcap1⟩ :=
    exists_sobolev_pointwise_bound_first_order (I := I) (M := M) g₀ a ha_super
  refine ⟨C 0 * (1 + (Csob * R) ^ 2 + ((Csob * R) ^ 2) ^ 2),
    mul_nonneg (hC_nn 0) (by positivity), ?_⟩
  intro T δ hδ_le hδ hδZ hball s hs x
  by_cases hM : Nonempty M
  swap
  · exact ((not_nonempty_iff.mp hM).false x).elim
  obtain ⟨x₀⟩ := hM
  have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
  have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  obtain ⟨hs0, hs1⟩ := hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
      ring
    rwa [heq] at hraw
  have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
    rw [convexPerturbation, smul_zero, zero_add]
  have h0 := hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
    (convexPerturbation (I := I) g₀ T 0 s) htie hδ_le' hδ0 hδP 0 x
  rw [CovariantGradient.iteratedCovGrad_zero] at h0
  have hss : 0 ≤ s * s := mul_nonneg hs0 hs0
  have hs2 : s * s ≤ 1 := by nlinarith only [hs0, hs1]
  have hb1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1
        (convexPerturbation (I := I) g₀ T 0 s)).toSection x) ≤ (Csob * R) ^ 2 := by
    rw [hcP, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
    rw [show ((s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) =
        s • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]
      rfl]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + 1) x]
    have hT1 := hcap1 T hR hball x
    nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + 1) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x), hT1, hss, hs2, sq_nonneg s]
  have hwin := boundedFactorGridWindow_one_three_le
    (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l
        (convexPerturbation (I := I) g₀ T 0 s)).toSection x))
    (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _)
    hb1
  exact le_trans h0 (mul_le_mul_of_nonneg_left hwin (hC_nn 0))

theorem exists_ricciOrderZeroConnectionDifferenceCommutatorCoefficientField_metricPerturbationPath_l2JetWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ :=
    TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.exists_ricciOrderZeroCommutatorCoefficientField_fiberNormSq_jet_le_gridWindow (I := I)
      (M := M) g₀ hδ₁_lt
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders (I := I) (M := M) g₀ a
      ha_super hR
  refine ⟨fun i => C i * Kflat i, fun i => mul_nonneg (hC_nn i) (hKflat_nn i), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    obtain ⟨hs0, hs1⟩ := hs
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
        ring
      rwa [heq] at hraw
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hss : 0 ≤ s * s := mul_nonneg hs0 hs0
    have hs2 : s * s ≤ 1 := by nlinarith only [hs0, hs1]
    have hptx : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))).toSection x) ≤
          C i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3) := by
      intro x
      refine le_trans (hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (convexPerturbation (I := I) g₀ T 0 s) htie hδ_le' hδ0 hδP i x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hC_nn i)
      rw [Sobolev.boundedFactorGridWindow, Sobolev.boundedFactorGridWindow]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Sobolev.boundedFactorGrid, Sobolev.boundedFactorGrid]
      refine Finset.sum_le_sum fun n _ => ?_
      refine Finset.sum_le_sum fun e _ => ?_
      refine Finset.prod_le_prod₀
        (fun m _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + e m) x _)
        (fun m _ => ?_)
      rw [hcP, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
      rw [show ((s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) =
          s • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + e m) x]
      nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + e m) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x), hss, hs2]
    obtain ⟨hWint, hWbound⟩ := hKflat T hball i
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)))
      (fun x => C i * Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3))
      (hWint.const_mul (C i)) hptx
    refine le_trans key ?_
    rw [MeasureTheory.integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hWbound (hC_nn i)) (le_of_eq ?_)
    ring
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))‖ = 0 :=
      SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * Kflat i := mul_nonneg (hC_nn i) (hKflat_nn i)
    nlinarith only [hwin_nn, hK_nn]

theorem ricci_background_curvature_difference_l2_jet_bound_on_metric_path
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
              - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ :=
    TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.riemannianFiberNormSq_iteratedCovGrad_ricciOrderZeroBackgroundRCommCoeffDiff_gridWindow_le
      (I := I) (M := M) g₀ hδ₁_lt
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders (I := I) (M := M) g₀ a
      ha_super hR
  refine ⟨fun i => C i * Kflat i, fun i => mul_nonneg (hC_nn i) (hKflat_nn i), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    obtain ⟨hs0, hs1⟩ := hs
    have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
        ring
      rwa [heq] at hraw
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hPT : ∀ (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l
              (convexPerturbation (I := I) g₀ T 0 s)).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) := by
      intro l x
      rw [hcP, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
      rw [show ((s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) =
          s • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + l) x]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs0, hs1]
      nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x), hs2]
    have hptx : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
                - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)).toSection x)
                  ≤
          C i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3) := by
      intro x
      have h1 := hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (convexPerturbation (I := I) g₀ T 0 s) htie hδ_le' hδ0 hδP i x
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (hC_nn i))
      exact boundedFactorGridWindow_mono_of_coefficient_le _ _
        (fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _)
        (fun j => hPT j x) (i + 1) (i + 3)
    obtain ⟨hWint, hWbound⟩ := hKflat T hball i
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
          - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀))
      (fun x => C i * Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3))
      (hWint.const_mul (C i)) hptx
    refine le_trans key ?_
    rw [MeasureTheory.integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hWbound (hC_nn i)) (le_of_eq (by ring))
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
          - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)‖ = 0 :=
      SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * Kflat i := mul_nonneg (hC_nn i) (hKflat_nn i)
    nlinarith only [hwin_nn, hK_nn]

private lemma palatiniSingleCell_le_boundedGrid (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    {K q : ℕ} (hq : 1 ≤ q) (hqK : q ≤ K) :
    b q ≤ Sobolev.boundedFactorGrid b K q := by
  have h := Sobolev.single_factor_mul_boundedFactorGrid_le b hb (K := K) 0 q hq hqK
  rw [Sobolev.boundedFactorGrid_zero, mul_one, zero_add] at h
  exact h

private lemma palatiniPairCell_le_boundedWindow (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    {K W q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₁K : q₁ ≤ K) (hq₂ : 1 ≤ q₂) (hq₂K : q₂ ≤ K)
    (hW : q₁ + q₂ < W) :
    b q₁ * b q₂ ≤ Sobolev.boundedFactorGridWindow b K W := by
  have h2 : b q₂ ≤ Sobolev.boundedFactorGrid b K q₂ :=
    palatiniSingleCell_le_boundedGrid b hb hq₂ hq₂K
  have h1 : b q₁ * Sobolev.boundedFactorGrid b K q₂ ≤
      Sobolev.boundedFactorGrid b K (q₂ + q₁) :=
    Sobolev.single_factor_mul_boundedFactorGrid_le b hb q₂ q₁ hq₁ hq₁K
  have hle : b q₁ * b q₂ ≤ Sobolev.boundedFactorGrid b K (q₂ + q₁) :=
    le_trans (mul_le_mul_of_nonneg_left h2 (hb q₁)) h1
  refine le_trans hle ?_
  exact Sobolev.boundedFactorGrid_le_boundedFactorGridWindow b hb (by omega)

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma sharpGradKoszulRaw_gridWindow (g₀ : SmoothRiemannianMetric I M) :
    ∃ CZ : ℕ → ℝ, (∀ w, 0 ≤ CZ w) ∧
      ∀ (τ : Equiv.Perm (Fin 6)) (T : SmoothCcTensor g₀ 0 2) (w K : ℕ), w + 1 ≤ K →
        ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 w
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
                (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                  (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3
                    (koszulCovGradRaw (I := I) (M := M) g₀ T))
                  (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)))).toSection x) ≤
          CZ w * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) K (w + 3) := by
  classical
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun w => diagonalGridGrowthFactor (E := E) w *
      (((w : ℝ) + 1) * (((w : ℝ) + 1) * (100 * fr ^ 3))),
    fun w => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) w)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (by positivity))), ?_⟩
  intro τ T w K hwK x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W3 : ℝ := Sobolev.boundedFactorGridWindow b K (w + 3) with hW3_def
  have hW3_nn : 0 ≤ W3 := Sobolev.boundedFactorGridWindow_nonneg b hb K (w + 3)
  have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 w
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
        (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 w
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
        (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T))).toSection x) :=
    riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M)
      g₀ 0 6 τ
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
        (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T))
      (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
        (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)))
      (fun y d => by
        rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) w x
  rw [hperm]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ w 0 3 6
    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
    (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T) x) ?_
  have hΦ : ∀ w₁ : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (6 + w₁) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 6 w₁
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3
            (koszulCovGradRaw (I := I) (M := M) g₀ T))).toSection x) ≤
      fr * (fr * (fr * (10 * b (w₁ + 1)))) := by
    intro w₁
    have h3 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 5
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 2 (koszulCovGradRaw (I := I) (M := M) g₀ T)) w₁ x
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 4
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 1 (koszulCovGradRaw (I := I) (M := M) g₀ T)) w₁ x
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 3
      (koszulCovGradRaw (I := I) (M := M) g₀ T) w₁ x
    have h0 := riemannianFiberNormSq_iteratedCovGrad_bdKRaw_le (I := I) (M := M) g₀ T w₁ x
    refine le_trans h3 ?_
    refine mul_le_mul_of_nonneg_left (le_trans h2 ?_) hfr_nn
    refine mul_le_mul_of_nonneg_left (le_trans h1 ?_) hfr_nn
    exact mul_le_mul_of_nonneg_left h0 hfr_nn
  have hK : ∀ w₂ : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + w₂) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 w₂ (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)).toSection x) ≤
      10 * b (w₂ + 1) :=
    fun w₂ => Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_pointwise (I := I) (M := M) g₀ T w₂ x
  have hcell : ∀ w₁ ∈ Finset.range (w + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (6 + w₁) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 6 w₁
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3
              (koszulCovGradRaw (I := I) (M := M) g₀ T))).toSection x) *
        ∑ w₂ ∈ Finset.range (w + 1 - w₁),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + w₂) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 w₂ (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)).toSection x) ≤
      (((w : ℝ) + 1) * (100 * fr ^ 3)) * W3 := by
    intro w₁ hw₁
    rw [Finset.mem_range] at hw₁
    have hsum2 : ∑ w₂ ∈ Finset.range (w + 1 - w₁),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + w₂) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 w₂ (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)).toSection x) ≤
        ∑ w₂ ∈ Finset.range (w + 1 - w₁), 10 * b (w₂ + 1) :=
      Finset.sum_le_sum fun w₂ _ => hK w₂
    have hΦnn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 3 (6 + w₁) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 6 w₁
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3
            (koszulCovGradRaw (I := I) (M := M) g₀ T))).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 (6 + w₁) x _
    have hsum2nn : (0 : ℝ) ≤ ∑ w₂ ∈ Finset.range (w + 1 - w₁), 10 * b (w₂ + 1) :=
      Finset.sum_nonneg fun w₂ _ => mul_nonneg (by norm_num) (hb (w₂ + 1))
    refine le_trans (mul_le_mul (hΦ w₁) hsum2
      (Finset.sum_nonneg fun w₂ _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + w₂) x _)
      (mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg hfr_nn
        (mul_nonneg (by norm_num) (hb (w₁ + 1))))))) ?_
    rw [Finset.mul_sum]
    have hterm : ∀ w₂ ∈ Finset.range (w + 1 - w₁),
        fr * (fr * (fr * (10 * b (w₁ + 1)))) * (10 * b (w₂ + 1)) ≤
        (100 * fr ^ 3) * W3 := by
      intro w₂ hw₂
      rw [Finset.mem_range] at hw₂
      have hpair : b (w₁ + 1) * b (w₂ + 1) ≤ W3 := by
        rw [hW3_def]
        exact palatiniPairCell_le_boundedWindow b hb (by omega) (by omega) (by omega) (by omega)
          (by omega)
      calc fr * (fr * (fr * (10 * b (w₁ + 1)))) * (10 * b (w₂ + 1))
          = (100 * fr ^ 3) * (b (w₁ + 1) * b (w₂ + 1)) := by ring
        _ ≤ (100 * fr ^ 3) * W3 :=
            mul_le_mul_of_nonneg_left hpair (by positivity)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    have hcard : ((w + 1 - w₁ : ℕ) : ℝ) ≤ (w : ℝ) + 1 := by
      have : (w + 1 - w₁ : ℕ) ≤ w + 1 := by omega
      exact_mod_cast this
    have hWnn : (0 : ℝ) ≤ (100 * fr ^ 3) * W3 := by positivity
    calc ((w + 1 - w₁ : ℕ) : ℝ) * ((100 * fr ^ 3) * W3)
        ≤ ((w : ℝ) + 1) * ((100 * fr ^ 3) * W3) :=
          mul_le_mul_of_nonneg_right hcard hWnn
      _ = (((w : ℝ) + 1) * (100 * fr ^ 3)) * W3 := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) w)) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have h1 : ((w + 1 : ℕ) : ℝ) = (w : ℝ) + 1 := by push_cast; ring
  rw [h1]
  exact le_of_eq (by ring)

omit [I.Boundaryless] in
private lemma sharpGradKoszulMvWeight_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ CW : ℕ → ℝ, (∀ l, 0 ≤ CW l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (τ : Equiv.Perm (Fin 6))
        (P T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hboundP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (x : M)
        (_hPT : ∀ l' : ℕ,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x))
        (l K : ℕ), l + 1 ≤ K →
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ τ T T)).toSection x) ≤
          CW l * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) K (l + 3) := by
  classical
  obtain ⟨C4, hC4_nn, hC4⟩ := cometricDoubleTrace_iteratedCovGrad_gridWindow (I := I) (M := M) g₀ 4 hδ₀
  obtain ⟨CZ, hCZ_nn, hCZ⟩ := sharpGradKoszulRaw_gridWindow (I := I) (M := M) g₀
  refine ⟨fun l => diagonalGridGrowthFactor (E := E) l *
      ∑ u ∈ Finset.range (l + 1), C4 u *
        ∑ w ∈ Finset.range (l + 1 - u),
          CZ w * Sobolev.windowPairCellCount (u + 1) (w + 3),
    fun l => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (Finset.sum_nonneg fun u _ => mul_nonneg (hC4_nn u)
        (Finset.sum_nonneg fun w _ => mul_nonneg (hCZ_nn w)
          (Sobolev.windowPairCellCount_nonneg _ _))), ?_⟩
  intro g₁ τ P T htie δ hδ_le hδ0 hboundP x hPT l K hlK
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set bP : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hbP_def
  have hbP : ∀ l', 0 ≤ bP l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set W3L : ℝ := Sobolev.boundedFactorGridWindow b K (l + 3) with hW3L_def
  have hW3L_nn : 0 ≤ W3L := Sobolev.boundedFactorGridWindow_nonneg b hb K (l + 3)
  rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ τ T T =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
        (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T))) from rfl]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ l 0 6 4
    (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)
    (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T))) x) ?_
  have hcell : ∀ u ∈ Finset.range (l + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + u) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 u
            (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)).toSection x) *
        ∑ w ∈ Finset.range (l + 1 - u),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 w
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)))).toSection x) ≤
      (C4 u * ∑ w ∈ Finset.range (l + 1 - u),
        CZ w * Sobolev.windowPairCellCount (u + 1) (w + 3)) * W3L := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hDT : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + u) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 u
          (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)).toSection x) ≤
        C4 u * Sobolev.boundedFactorGridWindow b K (u + 1) := by
      refine le_trans (hC4 g₁ P htie hδ_le hδ0 hboundP u x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hC4_nn u)
      refine le_trans (antidiagonalTupleGridWindow_mono bP b hbP (fun j => hPT j) (u + 1)) ?_
      exact Sobolev.antidiagonalTupleGridWindow_le_boundedFactorGridWindow_of_le_succ b (by omega)
    have hZw : ∀ w ∈ Finset.range (l + 1 - u),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 w
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)))).toSection x) ≤
        CZ w * Sobolev.boundedFactorGridWindow b K (w + 3) := by
      intro w hw
      rw [Finset.mem_range] at hw
      exact hCZ τ T w K (by omega) x
    have hsum2 : ∑ w ∈ Finset.range (l + 1 - u),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 w
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)))).toSection x) ≤
        ∑ w ∈ Finset.range (l + 1 - u),
          CZ w * Sobolev.boundedFactorGridWindow b K (w + 3) :=
      Finset.sum_le_sum hZw
    refine le_trans (mul_le_mul hDT hsum2
      (Finset.sum_nonneg fun w _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (6 + w) x _)
      (mul_nonneg (hC4_nn u)
        (Sobolev.boundedFactorGridWindow_nonneg b hb K (u + 1)))) ?_
    rw [Finset.mul_sum]
    have hgoal : ∀ w ∈ Finset.range (l + 1 - u),
        C4 u * Sobolev.boundedFactorGridWindow b K (u + 1) *
          (CZ w * Sobolev.boundedFactorGridWindow b K (w + 3)) ≤
        C4 u * (CZ w * Sobolev.windowPairCellCount (u + 1) (w + 3)) * W3L := by
      intro w hw
      rw [Finset.mem_range] at hw
      have hmul := Sobolev.boundedFactorGridWindow_mul_le b hb K (u + 1) (w + 3)
        (by omega) (by omega)
      have hmono := Sobolev.boundedFactorGridWindow_mono b hb
        (le_refl K) (show u + 1 + (w + 3) - 1 ≤ l + 3 by omega)
      calc C4 u * Sobolev.boundedFactorGridWindow b K (u + 1) *
            (CZ w * Sobolev.boundedFactorGridWindow b K (w + 3))
          = (C4 u * CZ w) *
              (Sobolev.boundedFactorGridWindow b K (u + 1) *
                Sobolev.boundedFactorGridWindow b K (w + 3)) := by ring
        _ ≤ (C4 u * CZ w) *
              (Sobolev.windowPairCellCount (u + 1) (w + 3) *
                Sobolev.boundedFactorGridWindow b K (u + 1 + (w + 3) - 1)) := by
            refine mul_le_mul_of_nonneg_left hmul ?_
            exact mul_nonneg (hC4_nn u) (hCZ_nn w)
        _ ≤ (C4 u * CZ w) *
              (Sobolev.windowPairCellCount (u + 1) (w + 3) * W3L) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hC4_nn u) (hCZ_nn w))
            refine mul_le_mul_of_nonneg_left hmono ?_
            exact Sobolev.windowPairCellCount_nonneg _ _
        _ = C4 u * (CZ w * Sobolev.windowPairCellCount (u + 1) (w + 3)) * W3L := by
            ring
    refine le_trans (Finset.sum_le_sum hgoal) (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
  have hrw : ∑ u ∈ Finset.range (l + 1),
      (C4 u * ∑ w ∈ Finset.range (l + 1 - u),
        CZ w * Sobolev.windowPairCellCount (u + 1) (w + 3)) * W3L =
      (∑ u ∈ Finset.range (l + 1),
        C4 u * ∑ w ∈ Finset.range (l + 1 - u),
          CZ w * Sobolev.windowPairCellCount (u + 1) (w + 3)) * W3L := by
    rw [Finset.sum_mul]
  rw [hrw]
  exact le_of_eq (by ring)

omit [I.Boundaryless] in
private lemma sharpGradKoszulComposite_pointwise_boundedWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hboundP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        (∀ l' : ℕ,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x)) →
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
                (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
                (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))))).toSection x) ≤
          C i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨CW, hCW_nn, hCW⟩ := sharpGradKoszulMvWeight_gridWindow (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ i' ∈ Finset.range (i + 1), CP i' *
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr ^ 2 * (16 * CW l)) * Sobolev.windowPairCellCount (i' + 1) (l + 3),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hCW_nn l)))
          (Sobolev.windowPairCellCount_nonneg _ _))), ?_⟩
  intro g₁ P T htie δ hδ_le hδ0 hboundP i x hPT
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set bP : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hbP_def
  have hbP : ∀ l', 0 ≤ bP l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set WT : ℝ := Sobolev.boundedFactorGridWindow b (i + 1) (i + 3) with hWT_def
  have hWT_nn : 0 ≤ WT :=
    Sobolev.boundedFactorGridWindow_nonneg b hb (i + 1) (i + 3)
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ i 2 6 2
    (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
    (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))) x) ?_
  have hXiJet : ∀ l : ℕ, l ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))).toSection x) ≤
      (fr ^ 2 * (16 * CW l)) * Sobolev.boundedFactorGridWindow b (i + 1) (l + 3) := by
    intro l hl
    have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M)
        g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))
        (fun y d => by
          rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
    rw [hperm]
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 1
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))) l x
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)) l x
    have hsub := riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T)
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T) x
    have hadd12 := riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T)
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) x
    have hadd34 := riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T)
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T) x
    have hW1 := hCW g₁ sharpGradKoszulPermutationOne P T htie hδ_le hδ0 hboundP x hPT l (i + 1) (by omega)
    have hW2 := hCW g₁ sharpGradKoszulPermutationTwo P T htie hδ_le hδ0 hboundP x hPT l (i + 1) (by omega)
    have hW3 := hCW g₁ sharpGradKoszulPermutationThree P T htie hδ_le hδ0 hboundP x hPT l (i + 1) (by omega)
    have hW4 := hCW g₁ sharpGradKoszulPermutationFour P T htie hδ_le hδ0 hboundP x hPT l (i + 1) (by omega)
    have hXi4 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))).toSection x) ≤
        (16 * CW l) * Sobolev.boundedFactorGridWindow b (i + 1) (l + 3) := by
      have hWnn : 0 ≤ Sobolev.boundedFactorGridWindow b (i + 1) (l + 3) :=
        Sobolev.boundedFactorGridWindow_nonneg b hb (i + 1) (l + 3)
      nlinarith only [hsub, hadd12, hadd34, hW1, hW2, hW3, hW4, hWnn, hCW_nn l,
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)).toSection x)]
    refine le_trans h2 ?_
    have hstep : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 5 l
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 1
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x) ≤
        fr * ((16 * CW l) * Sobolev.boundedFactorGridWindow b (i + 1) (l + 3)) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hXi4 hfr_nn)
    refine le_trans (mul_le_mul_of_nonneg_left hstep hfr_nn) (le_of_eq (by ring))
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 i'
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))).toSection x) ≤
      (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr ^ 2 * (16 * CW l)) * Sobolev.windowPairCellCount (i' + 1) (l + 3)) * WT := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hPTO : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 i'
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CP i' * Sobolev.boundedFactorGridWindow b (i + 1) (i' + 1) := by
      refine le_trans (hCP g₁ P htie hδ_le hδ0 hboundP i' x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCP_nn i')
      refine le_trans (antidiagonalTupleGridWindow_mono bP b hbP (fun j => hPT j) (i' + 1)) ?_
      exact Sobolev.antidiagonalTupleGridWindow_le_boundedFactorGridWindow_of_le_succ b (by omega)
    have hsum2 : ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))).toSection x) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr ^ 2 * (16 * CW l)) *
            Sobolev.boundedFactorGridWindow b (i + 1) (l + 3) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_range] at hl
      exact hXiJet l (by omega)
    refine le_trans (mul_le_mul hPTO hsum2
      (Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _)
      (mul_nonneg (hCP_nn i')
        (Sobolev.boundedFactorGridWindow_nonneg b hb (i + 1) (i' + 1)))) ?_
    rw [Finset.mul_sum]
    have hgoal : ∀ l ∈ Finset.range (i + 1 - i'),
        CP i' * Sobolev.boundedFactorGridWindow b (i + 1) (i' + 1) *
          ((fr ^ 2 * (16 * CW l)) *
            Sobolev.boundedFactorGridWindow b (i + 1) (l + 3)) ≤
        CP i' * ((fr ^ 2 * (16 * CW l)) *
          Sobolev.windowPairCellCount (i' + 1) (l + 3)) * WT := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hmul := Sobolev.boundedFactorGridWindow_mul_le b hb (i + 1)
        (i' + 1) (l + 3) (by omega) (by omega)
      have hmono := Sobolev.boundedFactorGridWindow_mono b hb
        (le_refl (i + 1)) (show i' + 1 + (l + 3) - 1 ≤ i + 3 by omega)
      have hcnn : (0 : ℝ) ≤ CP i' * (fr ^ 2 * (16 * CW l)) :=
        mul_nonneg (hCP_nn i')
          (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hCW_nn l)))
      calc CP i' * Sobolev.boundedFactorGridWindow b (i + 1) (i' + 1) *
            ((fr ^ 2 * (16 * CW l)) *
              Sobolev.boundedFactorGridWindow b (i + 1) (l + 3))
          = (CP i' * (fr ^ 2 * (16 * CW l))) *
              (Sobolev.boundedFactorGridWindow b (i + 1) (i' + 1) *
                Sobolev.boundedFactorGridWindow b (i + 1) (l + 3)) := by ring
        _ ≤ (CP i' * (fr ^ 2 * (16 * CW l))) *
              (Sobolev.windowPairCellCount (i' + 1) (l + 3) *
                Sobolev.boundedFactorGridWindow b (i + 1)
                  (i' + 1 + (l + 3) - 1)) :=
            mul_le_mul_of_nonneg_left hmul hcnn
        _ ≤ (CP i' * (fr ^ 2 * (16 * CW l))) *
              (Sobolev.windowPairCellCount (i' + 1) (l + 3) * WT) := by
            refine mul_le_mul_of_nonneg_left ?_ hcnn
            refine mul_le_mul_of_nonneg_left hmono ?_
            exact Sobolev.windowPairCellCount_nonneg _ _
        _ = CP i' * ((fr ^ 2 * (16 * CW l)) *
              Sobolev.windowPairCellCount (i' + 1) (l + 3)) * WT := by ring
    refine le_trans (Finset.sum_le_sum hgoal) (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  have hrw : ∑ i' ∈ Finset.range (i + 1),
      (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr ^ 2 * (16 * CW l)) * Sobolev.windowPairCellCount (i' + 1) (l + 3)) * WT =
      (∑ i' ∈ Finset.range (i + 1),
        CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
          (fr ^ 2 * (16 * CW l)) *
            Sobolev.windowPairCellCount (i' + 1) (l + 3)) * WT := by
    rw [Finset.sum_mul]
  rw [hrw]
  exact le_of_eq (by ring)

theorem exists_ricciCovariantTermSharpGradKoszulResidualField_metricPerturbationPath_l2JetWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ResidualCoefficient.ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ :=
    sharpGradKoszulComposite_pointwise_boundedWindow (I := I) (M := M) g₀ hδ₁_lt
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders (I := I) (M := M) g₀ a
      ha_super hR
  refine ⟨fun i => 4 * (C i * Kflat i),
    fun i => mul_nonneg (by norm_num) (mul_nonneg (hC_nn i) (hKflat_nn i)), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    obtain ⟨hs0, hs1⟩ := hs
    have htie0 : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
        ring
      rwa [heq] at hraw
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ (s • T) y v w := by
      intro y v w
      have h0 := htie0 y v w
      rwa [show convexPerturbation (I := I) g₀ T 0 s = s • T from by
        rw [convexPerturbation, smul_zero, zero_add]] at h0
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hfield : ResidualCoefficient.ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T) =
        ((2 : ℝ) * (s * s)) •
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))) := by
      rw [ricciCovariantTermSharpGradKoszulResidualField_eq_decomposition (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (s • T) (s • T) htie]
      rw [sharpGradKoszulDecomposition_smul (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T s]
      rw [OperatorField.operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2 (s * s)
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))]
      rw [smul_smul]
    rw [hfield, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs, mul_pow]
    have hss : 0 ≤ s * s := mul_nonneg hs0 hs0
    have hs2 : s * s ≤ 1 := by nlinarith only [hs0, hs1]
    have habs2 : |(2 : ℝ) * (s * s)| ^ 2 ≤ 4 := by
      rw [abs_mul]
      have h1 : |(2 : ℝ)| = 2 := by norm_num
      have h2 : |s * s| = s * s := abs_of_nonneg hss
      rw [h1, h2]
      nlinarith only [hss, hs2]
    have hptx : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))))).toSection x) ≤
          C i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3) := by
      intro x
      refine hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (convexPerturbation (I := I) g₀ T 0 s) T
        htie0 hδ_le' hδ0 hδP i x
        (fun l' => ?_)
      rw [hcP, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
      rw [show ((s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x) =
          s • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + l') x]
      nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x), hs2, hss]
    obtain ⟨hWint, hWbound⟩ := hKflat T hball i
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))))
      (fun x => C i * Sobolev.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3))
      (hWint.const_mul (C i)) hptx
    have key2 : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))))‖ ^ 2 ≤
        C i * (Kflat i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2)) := by
      refine le_trans key ?_
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hWbound (hC_nn i)
    nlinarith only [key2, habs2, hwin_nn, hC_nn i, hKflat_nn i,
      sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))))‖,
      sq_abs ((2 : ℝ) * (s * s)),
      mul_nonneg (hC_nn i) (mul_nonneg (hKflat_nn i) hwin_nn)]
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ResidualCoefficient.ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T))‖ = 0 :=
      SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ 4 * (C i * Kflat i) :=
      mul_nonneg (by norm_num) (mul_nonneg (hC_nn i) (hKflat_nn i))
    nlinarith only [hwin_nn, hK_nn]

private lemma palatiniTwoTermFiberNormSq_le {A B S C W : ℝ}
    (hS : S ≤ 2 * A + 2 * B) (hA : A ≤ C * W) (hB : B ≤ C * W) :
    S ≤ (4 * C) * W := by
  linarith only [hS, hA, hB]

omit [I.Boundaryless] in
private theorem ricciContractionWeightComposite_pointwise_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (Λ0 : ℝ) (hΛ0 : 0 ≤ Λ0) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hboundP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (_hPT : ∀ (l : ℕ) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x))
        (_hT0 : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (T.toSection x) ≤ Λ0)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
                (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
                (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
                  (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                      palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))))).toSection x) ≤
          C i * Sobolev.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x)) (i + 2) := by
  classical
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₀
  have hK4ex : ∀ l' : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ b : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l') b
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 l'
          (cometricDoubleTraceField (I := I) g₀ 4)).toSection b) ≤ K :=
    fun l' => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
      g₀ 6 (4 + l')
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 l' (cometricDoubleTraceField (I := I) g₀ 4))
  choose K4 hK4_nn hK4 using hK4ex
  have hK5ex : ∀ m' : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ b : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + m') b
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 m'
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection b) ≤ K :=
    fun m' => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
      g₀ 2 (6 + m')
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 m'
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))
  choose K5 hK5_nn hK5 using hK5ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set C6 : ℕ → ℝ := fun m => diagonalGridGrowthFactor (E := E) m *
    ∑ m' ∈ Finset.range (m + 1),
      K5 m' * (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1)) with hC6_def
  have hC6_nn : ∀ m, 0 ≤ C6 m := by
    intro m
    rw [hC6_def]
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) m)
      (Finset.sum_nonneg fun m' _ => mul_nonneg (hK5_nn m')
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hΛ0 zero_le_one)))
  set C7 : ℕ → ℝ := fun l => diagonalGridGrowthFactor (E := E) l *
    ∑ l' ∈ Finset.range (l + 1),
      K4 l' * ∑ m ∈ Finset.range (l + 1 - l'), C6 m with hC7_def
  have hC7_nn : ∀ l, 0 ≤ C7 l := by
    intro l
    rw [hC7_def]
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (Finset.sum_nonneg fun l' _ => mul_nonneg (hK4_nn l')
        (Finset.sum_nonneg fun m _ => hC6_nn m))
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
      CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (4 * C7 l))) *
          Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg (by norm_num) (hC7_nn l))))
          (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _))), ?_⟩
  intro g₁ P T htie δ hδ_le hδ0 hboundP hPT hT0 i x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x) with hb_def
  set bP : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hbP_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hbP : ∀ l', 0 ≤ bP l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hbPb : ∀ l', bP l' ≤ b l' := fun l' => hPT l' x
  set W : ℝ := Sobolev.antidiagonalTupleGridWindow b (i + 2) with hW_def
  have hW_nn : (0 : ℝ) ≤ W := Sobolev.antidiagonalTupleGridWindow_nonneg b hb (i + 2)
  have hTcell : ∀ n : ℕ, b n ≤ (Λ0 + 1) * Sobolev.antidiagonalTupleGridWindow b (n + 1) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn0 | hn1
    · subst hn0
      have h0 : b 0 ≤ Λ0 := by
        have := hT0 x
        rw [hb_def]
        simpa [CovariantGradient.iteratedCovGrad_zero] using this
      have hone : (1 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow b (0 + 1) :=
        Sobolev.one_le_antidiagonalTupleGridWindow b hb (by norm_num)
      nlinarith only [hΛ0, hone, h0, hb 0]
    · have hsingle : b n ≤ Combinatorics.compositionGrid b n :=
        Sobolev.single_le_antidiagonalTupleGridPartialSum b hb n hn1
      have hgw : Combinatorics.compositionGrid b n ≤
          Sobolev.antidiagonalTupleGridWindow b (n + 1) :=
        Sobolev.antidiagonalTupleGrid_le_window b hb (by omega)
      have hwnn : (0 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow b (n + 1) :=
        Sobolev.antidiagonalTupleGridWindow_nonneg b hb (n + 1)
      nlinarith only [le_trans hsingle hgw, hΛ0, hwnn]
  have hInner : ∀ m : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 m
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)).toSection x) ≤
        C6 m * Sobolev.antidiagonalTupleGridWindow b (m + 2) := by
    intro m
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ m 0 2 6
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T x) ?_
    have hwin_nn : (0 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow b (m + 2) :=
      Sobolev.antidiagonalTupleGridWindow_nonneg b hb (m + 2)
    have hcell : ∀ m' ∈ Finset.range (m + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + m') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 m'
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) *
          ∑ n ∈ Finset.range (m + 1 - m'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x) ≤
        (K5 m' * (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1))) *
          Sobolev.antidiagonalTupleGridWindow b (m + 2) := by
      intro m' hm'
      rw [Finset.mem_range] at hm'
      have hA1 := hK5 m' x
      have hA2 : (∑ n ∈ Finset.range (m + 1 - m'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x)) ≤
          (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1)) *
            Sobolev.antidiagonalTupleGridWindow b (m + 2) := by
        have hstep : ∀ n ∈ Finset.range (m + 1 - m'), b n ≤
            (Λ0 + 1) * Sobolev.antidiagonalTupleGridWindow b (m + 2) := by
          intro n hn
          rw [Finset.mem_range] at hn
          refine le_trans (hTcell n) ?_
          refine mul_le_mul_of_nonneg_left ?_ (add_nonneg hΛ0 zero_le_one)
          exact Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
        calc (∑ n ∈ Finset.range (m + 1 - m'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x))
            ≤ ∑ _n ∈ Finset.range (m + 1 - m'),
                (Λ0 + 1) * Sobolev.antidiagonalTupleGridWindow b (m + 2) :=
              Finset.sum_le_sum hstep
          _ = (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1)) *
                Sobolev.antidiagonalTupleGridWindow b (m + 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_assoc]
      have hsum_nn : (0 : ℝ) ≤ ∑ n ∈ Finset.range (m + 1 - m'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x) :=
        Finset.sum_nonneg fun n _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + n) x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + m') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 m'
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) *
          ∑ n ∈ Finset.range (m + 1 - m'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x)
          ≤ K5 m' * ((((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1)) *
              Sobolev.antidiagonalTupleGridWindow b (m + 2)) :=
            mul_le_mul hA1 hA2 hsum_nn (hK5_nn m')
        _ = (K5 m' * (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1))) *
              Sobolev.antidiagonalTupleGridWindow b (m + 2) :=
            (mul_assoc _ _ _).symm
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
      (operatorFieldApplicationGdiag_nonneg (E := E) m)) ?_
    rw [hC6_def, ← Finset.sum_mul, ← mul_assoc]
  have hWA : ∀ (σw : Equiv.Perm (Fin 6)) (l : ℕ),
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)))).toSection x) ≤
        C7 l * Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
    intro σw l
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ l 0 6 4
      (cometricDoubleTraceField (I := I) g₀ 4)
      (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)) x) ?_
    have hperm : ∀ m : ℕ,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 m
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 m
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)).toSection x) :=
      fun m => riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M)
        g₀ 0 6 σw
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))
        (fun y d => by
          rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) m x
    have hcell : ∀ l' ∈ Finset.range (l + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 l'
              (cometricDoubleTraceField (I := I) g₀ 4)).toSection x) *
          ∑ m ∈ Finset.range (l + 1 - l'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 m
                (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                  (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x) ≤
        (K4 l' * ∑ m ∈ Finset.range (l + 1 - l'), C6 m) *
          Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
      intro l' hl'
      rw [Finset.mem_range] at hl'
      have hA1 := hK4 l' x
      have hA2 : (∑ m ∈ Finset.range (l + 1 - l'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 m
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                  (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x)) ≤
          (∑ m ∈ Finset.range (l + 1 - l'), C6 m) *
            Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [hperm m]
        refine le_trans (hInner m) ?_
        refine mul_le_mul_of_nonneg_left ?_ (hC6_nn m)
        exact Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
      have hsum_nn : (0 : ℝ) ≤ ∑ m ∈ Finset.range (l + 1 - l'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 m
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                  (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x) :=
        Finset.sum_nonneg fun m _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (6 + m) x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 l'
              (cometricDoubleTraceField (I := I) g₀ 4)).toSection x) *
          ∑ m ∈ Finset.range (l + 1 - l'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 6 m
                (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                  (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x)
          ≤ K4 l' * ((∑ m ∈ Finset.range (l + 1 - l'), C6 m) *
              Sobolev.antidiagonalTupleGridWindow b (l + 2)) :=
            mul_le_mul hA1 hA2 hsum_nn (hK4_nn l')
        _ = (K4 l' * ∑ m ∈ Finset.range (l + 1 - l'), C6 m) *
              Sobolev.antidiagonalTupleGridWindow b (l + 2) :=
            (mul_assoc _ _ _).symm
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
      (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
    rw [hC7_def, ← Finset.sum_mul, ← mul_assoc]
  have hXitower : ∀ l : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) ≤
      (fr * (fr * (4 * C7 l))) * Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
    intro l
    have hperm := riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I)
      (M := M)
      g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))
      (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))
      (fun y d => by
        rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
    rw [hperm]
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 1
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)) l x
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ T) l x
    have hW4 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) ≤
        (4 * C7 l) * Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
      rw [iteratedCovGrad_add]
      have hsplit : ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T) +
          CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) =
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T)).toSection x +
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x := by
        rw [SmoothCcTensor.toSection_add]
        rfl
      rw [hsplit]
      have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T)).toSection x)
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x)
      have hA' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T)).toSection x) ≤
          C7 l * Sobolev.antidiagonalTupleGridWindow b (l + 2) :=
        hWA (Equiv.swap (1 : Fin 6) 3) l
      have hB' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) ≤
          C7 l * Sobolev.antidiagonalTupleGridWindow b (l + 2) :=
        hWA TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.ricciContractionWeightBPerm l
      exact palatiniTwoTermFiberNormSq_le hadd hA' hB'
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x)
        ≤ fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 5 l
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 1
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) := h2
      _ ≤ fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x)) :=
          mul_le_mul_of_nonneg_left h1 hfr_nn
      _ ≤ fr * (fr * ((4 * C7 l) *
            Sobolev.antidiagonalTupleGridWindow b (l + 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW4 hfr_nn) hfr_nn
      _ = (fr * (fr * (4 * C7 l))) *
            Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
          simp only [mul_assoc]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ i 2 6 2
    (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
    (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))) x) ?_
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 i'
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
                (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                    palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) ≤
      (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (4 * C7 l))) *
          Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1)) * W := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 i'
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CP i' * Sobolev.antidiagonalTupleGridWindow b (i' + 1) := by
      refine le_trans (hCP g₁ P htie hδ_le hδ0 hboundP i' x) ?_
      exact mul_le_mul_of_nonneg_left
        (antidiagonalTupleGridWindow_mono bP b hbP hbPb (i' + 1)) (hCP_nn i')
    have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr * (fr * (4 * C7 l))) *
            Sobolev.antidiagonalTupleGridWindow b (l + 2) :=
      Finset.sum_le_sum fun l _ => hXitower l
    have hsum_nn : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _
    have hA1_rhs_nn : (0 : ℝ) ≤ CP i' *
        Sobolev.antidiagonalTupleGridWindow b (i' + 1) :=
      mul_nonneg (hCP_nn i')
        (Sobolev.antidiagonalTupleGridWindow_nonneg b hb (i' + 1))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    rw [Finset.mul_sum]
    rw [show (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (4 * C7 l))) *
          Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1)) * W =
        ∑ l ∈ Finset.range (i + 1 - i'),
          (CP i' * ((fr * (fr * (4 * C7 l))) *
            Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1))) * W from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
        Sobolev.antidiagonalTupleGridWindow b (l + 1 + 1) ≤
        Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1) *
          Sobolev.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) :=
      Sobolev.antidiagonalTupleGridWindow_mul_le b hb i' (l + 1)
    have hmono : Sobolev.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) ≤ W := by
      rw [hW_def]
      exact Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hfrC_nn : (0 : ℝ) ≤ fr * (fr * (4 * C7 l)) :=
      mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg (by norm_num) (hC7_nn l)))
    calc CP i' * Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
          ((fr * (fr * (4 * C7 l))) *
            Sobolev.antidiagonalTupleGridWindow b (l + 2))
        = (CP i' * (fr * (fr * (4 * C7 l)))) *
            (Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
              Sobolev.antidiagonalTupleGridWindow b (l + 1 + 1)) := by
          rw [show l + 2 = l + 1 + 1 from rfl]
          ring
      _ ≤ (CP i' * (fr * (fr * (4 * C7 l)))) *
            (Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1) *
              Sobolev.antidiagonalTupleGridWindow b (i' + (l + 1) + 1)) := by
          refine mul_le_mul_of_nonneg_left hpair ?_
          exact mul_nonneg (hCP_nn i') hfrC_nn
      _ ≤ (CP i' * (fr * (fr * (4 * C7 l)))) *
            (Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1) * W) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCP_nn i') hfrC_nn)
          exact mul_le_mul_of_nonneg_left hmono
            (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _)
      _ = (CP i' * ((fr * (fr * (4 * C7 l))) *
            Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1))) * W := by
          ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

theorem exists_ricciContractionRemainderField_metricPerturbationPath_l2JetWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ResidualCoefficient.ricciContractionRemainderField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨Csob, hCsob_nn, hTcapAll⟩ :=
    exists_sobolev_pointwise_bound_zero_order (I := I) (M := M) g₀ a ha_super
  obtain ⟨C, hC_nn, hpt⟩ := ricciContractionWeightComposite_pointwise_gridWindow (I := I) (M := M)
    g₀ hδ₁_lt ((Csob * R) ^ 2) (sq_nonneg _)
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    palatiniL2_tameEnvelope_of_gridWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 2), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    obtain ⟨hs0, hs1⟩ := hs
    have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
        ring
      rwa [heq] at hraw
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hPT : ∀ (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l
              (convexPerturbation (I := I) g₀ T 0 s)).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) := by
      intro l x
      rw [hcP, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
      rw [show ((s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) =
          s • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + l) x]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs0, hs1]
      nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x), hs2]
    have hfield : ResidualCoefficient.ricciContractionRemainderField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T) =
        ((-(1 / 2) : ℝ) * s) •
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))) := by
      rw [palatiniRicciContraction_eq_decomposition (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T)]
      rw [palatiniRicciContractionXi_smul (I := I) (M := M) g₀ T s]
      rw [OperatorField.operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2 s
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))]
      rw [smul_smul]
    rw [hfield, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs, mul_pow]
    have habs2 : |(-(1 / 2) : ℝ) * s| ^ 2 ≤ 1 := by
      rw [abs_mul]
      have h1 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      have h2 : |s| ≤ 1 := by
        rw [abs_of_nonneg hs0]
        exact hs1
      rw [h1]
      nlinarith only [abs_nonneg s, h2]
    have hmain := hKg T hball i (C i) (hC_nn i)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))))
      (fun x => hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (convexPerturbation (I := I) g₀ T 0 s) T htie hδ_le' hδ0 hδP hPT
        (fun x' => hTcapAll T hR hball x') i x)
    nlinarith only [hmain, habs2, sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))))‖,
      sq_abs ((-(1 / 2) : ℝ) * s)]
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ResidualCoefficient.ricciContractionRemainderField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T))‖ = 0 :=
      SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * ∑ k ∈ Finset.range (i + 2), Kg k :=
      mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k)
    nlinarith only [hwin_nn, hK_nn]




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.MoserTameBounds

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Coefficients

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem topKerJetSharp
    (g : SmoothRiemannianMetric I M) :
    ∃ Kk : ℕ → ℝ, (∀ i, 0 ≤ Kk i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ_le : δ ≤ 1 / 3)
        (hδg : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (i : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        covariantJetNormSq (I := I) (M := M) g i
            (Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop (I := I) (M := M) g T hδg hδZ s +
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδg hδZ s -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) ≤
          Kk i * (1 + ∑ j ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  have h30 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h31 : (1 / 3 : ℝ) < 1 := by norm_num
  obtain ⟨AL, SL, hL⟩ := TensorHilbert.MetricPerturbation.HasMoserTameBounds.lieDecomposition2 (I := I) (M := M) g (δ₀ := 1 / 3) h30 h31
  obtain ⟨AP, SP, hP⟩ :=
    TensorHilbert.MetricPerturbation.HasMoserTameBounds.deTurckMetricPrincipalDefectDifference (I := I) (M := M) g (δ₀ := 1 / 3) h30 h31
  obtain ⟨AR, SR, hR⟩ :=
    TensorHilbert.MetricPerturbation.HasMoserTameBounds.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g (δ₀ := 1 / 3) h30 h31
  refine ⟨fun i => |2 * (2 * (AL i + AP i) + 4 * AR i)|,
    fun i => abs_nonneg _, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ i s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le h31
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hTsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * (1 / 3)) ^ 2 := by
    intro x
    have h := Analysis.FunctionalAnalysis.TensorField.riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g h30 T hδ_le hδ0 hδg x
    change riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      ((ccTensor02Symm (I := I) (M := M) g T).toSection x) ≤ _ at h
    rwa [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g T hT] at h
  have hpert := TensorHilbert.MetricPerturbation.metricPerturbationPath_isControlledMetricPerturbation (I := I) (M := M) g T hδ0 hδ_le hδ_lt hδg hδZ hTsup hs
  have hLw := hL T hTsup hδ0 hδ_le hδ_lt hδg hδZ hs
  have hPw := hP T (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
    (convexPerturbation (I := I) g T 0 s) hpert
  have hRw := hR T hTsup (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
    (convexPerturbation (I := I) g T 0 s) hpert
  have hAR : ∀ n, 0 ≤ AR n := fun n => TensorHilbert.MetricPerturbation.HasMoserTameBounds.coefficient_nonneg (I := I) (M := M) hRw n
  have hSR : 0 ≤ SR := hRw.1
  have hRs : TensorHilbert.MetricPerturbation.HasMoserTameBounds (I := I) (M := M) g T (fun n => 4 * AR n) (2 * SR)
      ((-2 * s : ℝ) • DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδg hδZ s) T) := by
    refine TensorHilbert.MetricPerturbation.HasMoserTameBounds.mono (I := I) (M := M)
      (TensorHilbert.MetricPerturbation.HasMoserTameBounds.smul (I := I) (M := M) (-2 * s : ℝ) hRw) (fun n => ?_) ?_
    · have hexp : (-2 * s : ℝ) ^ 2 = 4 * s ^ 2 := by ring
      rw [hexp]
      nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - s ^ 2) (hAR n)]
    · rw [abs_mul, abs_of_nonneg hs0, show |(-2 : ℝ)| = 2 from by norm_num]
      nlinarith [hSR]
  have hfin := TensorHilbert.MetricPerturbation.HasMoserTameBounds.add (I := I) (M := M)
    (TensorHilbert.MetricPerturbation.HasMoserTameBounds.add (I := I) (M := M) hLw hPw) hRs
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.topKernel_eq (I := I) (M := M) g T hδg hδZ s]
  refine (hfin.2.2 i).trans ?_
  have hjetT : (0 : ℝ) ≤ covariantJetNormSq (I := I) (M := M) g i T :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := i) g T
  have hwin : covariantJetNormSq (I := I) (M := M) g i T =
      ∑ j ∈ Finset.range (i + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 := rfl
  rw [← hwin]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith only [hjetT])

theorem topKer_jet
    (g : SmoothRiemannianMetric I M) :
    ∃ Kk : ℕ → ℝ, (∀ i, 0 ≤ Kk i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ_le : δ ≤ 1 / 3)
        (hδg : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (i : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        covariantJetNormSq (I := I) (M := M) g i
            (Intrinsic.DeTurck.RHS.Decomposition.rhsDecompositionTop (I := I) (M := M) g T hδg hδZ s +
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciDeTurckSelfTopOrderCoefficient (I := I) (M := M) g T hδg hδZ s -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) ≤
          Kk i * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  obtain ⟨Kk, hKk_nn, hker⟩ := topKerJetSharp (I := I) (M := M) g
  refine ⟨Kk, hKk_nn, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ i s hs
  refine (hker T hT hδ0 hδ_le hδg hδZ i s hs).trans ?_
  have hsub : Finset.range (i + 1) ⊆ Finset.range (i + 2) := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  have hmono : ∑ j ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤
      ∑ j ∈ Finset.range (i + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith only [hmono]) (hKk_nn i)

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Coefficients

end

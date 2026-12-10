module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.MetricExistence

open DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS
open DifferentialGeometry.Geometry.Metric.DeTurck

public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci

open _root_.Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
    DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.DeTurck
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (ccTensor02Symm)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (domDomCongrSection)

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M]
      [I.Boundaryless] [T2Space M]

private theorem rawTensorConnLapSmooth_ccTensor02Symm
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S) =
      ccTensor02Symm (I := I) (M := M) g₀ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) := by
  have hhalf : ∀ W : SmoothCcTensor g₀ 0 2,
      (1 / 2 : ℝ) • W + (1 / 2 : ℝ) • W = W := fun W => by
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hzero : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (0 : SmoothCcTensor g₀ 0 2) = 0 := by
    have h := rawTensorConnLapSmooth_sub (I := I) (M := M) g₀ 0 2 S S
    rwa [sub_self, sub_self] at h
  have hadd : ∀ A B : SmoothCcTensor g₀ 0 2,
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (A + B) =
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 A +
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 B := by
    intro A B
    have hAB : A + B = A - (0 - B) := by rw [zero_sub, sub_neg_eq_add]
    rw [hAB, rawTensorConnLapSmooth_sub (I := I) (M := M) g₀ 0 2 A (0 - B),
      rawTensorConnLapSmooth_sub (I := I) (M := M) g₀ 0 2 0 B, hzero, zero_sub, sub_neg_eq_add]
  have hLV : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S) +
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S) =
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S +
        domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) := by
    rw [← hadd, ccTensor02Symm, hhalf, hadd,
      rawTensorConnLapSmooth_domDomCongrSection (I := I) (M := M) g₀
        (Equiv.swap (0 : Fin 2) 1) S]
  have hgoal : ccTensor02Symm (I := I) (M := M) g₀ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) =
      (1 / 2 : ℝ) • (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S)
        +
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S)) := by
    rw [ccTensor02Symm, ← hLV]
  rw [hgoal, smul_add, hhalf]

theorem deTurckRicci_solution_with_jointRegularity
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ T : ℝ, ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      QuasiLinear.IsQuasilinearMetricParabolicSolution (I := I)
        (deTurckRicciRHS (I := I) g_bg) g₀ T g_DT ∧
      Regularity.JointChartGramSmooth (I := I) T g_DT := by
  have ha_super : 2 * Module.finrank ℝ E + 10 ≤ 4 * Module.finrank ℝ E + 10 := by omega
  have hRepr : ∀ (S : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
      (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ S) δ)
      (x : M) (v w : TangentSpace I x),
      ccTensorBilinSymm (I := I) g₀
          (deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
              (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
              (gFibreOpBound_ccTensorBilinSymm_ccTensor02Symm (I := I) (M := M) g₀ S hδ) +
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w =
        deTurckRicciRHS (I := I) g_bg
          (tensorSectionRealizeMetric (I := I) g₀ S hδ_lt hδ) x v w := by
    intro S δ hδ_lt hδ x v w
    have hlap : ccTensorBilinSymm (I := I) g₀
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w =
        ccTensorBilinSymm (I := I) g₀
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S)) x v
            w := by
      rw [rawTensorConnLapSmooth_ccTensor02Symm (I := I) (M := M) g₀ S,
        ccTensorBilinSymm_ccTensor02Symm (I := I) (M := M) g₀
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w]
    rw [RicciLinearization.MetricPerturbationPath.ccTensorBilinSymm_add (I := I) g₀
        (deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
          (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
          (gFibreOpBound_ccTensorBilinSymm_ccTensor02Symm (I := I) (M := M) g₀ S hδ))
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w,
      hlap,
      ← RicciLinearization.MetricPerturbationPath.ccTensorBilinSymm_add (I := I) g₀
        (deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
          (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
          (gFibreOpBound_ccTensorBilinSymm_ccTensor02Symm (I := I) (M := M) g₀ S hδ))
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S)) x v w]
    set gDT := tensorSectionRealizeMetric (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
      (gFibreOpBound_ccTensorBilinSymm_ccTensor02Symm (I := I) (M := M) g₀ S hδ) with hgDT_def
    set R : SmoothCcTensor g₀ 0 2 :=
      { toSection := (deTurckRHSSection (I := I) g_bg gDT).toSection
        hasCompactSupport := (deTurckRHSSection (I := I) g_bg gDT).hasCompactSupport }
      with hR_def
    have hsum_eq : deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
        (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
        (gFibreOpBound_ccTensorBilinSymm_ccTensor02Symm (I := I) (M := M) g₀ S hδ) +
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S) = R := by
      rw [deTurckSmoothRemainder, sub_add_cancel]
    rw [hsum_eq,
      ccTensorBilinSymm_toSection_congr R (deTurckRHSSectionBackground (I := I) g_bg gDT)
        (by rw [hR_def, deTurckRHSSectionBackground_toSection]) x v w]
    have hreal : gDT = tensorSectionRealizeMetric (I := I) g₀ S hδ_lt hδ :=
      tensorSectionRealizeMetric_ccTensor02Symm_eq (I := I) g₀ S hδ_lt hδ hδ_lt
        (gFibreOpBound_ccTensorBilinSymm_ccTensor02Symm (I := I) (M := M) g₀ S hδ)
    rw [← hreal]
    exact deTurckRHSSection_ccTensorBilinSymm_eq_deTurckRicciRHS (I := I) g_bg gDT x v w
  obtain ⟨C₁, C₂, hMix⟩ :=
    deTurckSobolevNHa2Symm_mixed_lipschitz_pointwise (I := I) (M := M)
      (g₀ := g₀) (g_bg := g_bg) (4 * Module.finrank ℝ E + 10) ha_super
  exact QuasiLinear.quasilinear_metric_short_time_existence_of_nemytskii (I := I)
    (deTurckRicciRHS (I := I) g_bg) g₀ (4 * Module.finrank ℝ E + 10) rfl
    (deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg (4 * Module.finrank ℝ E + 10))
    (fun S {δ} hδ_lt hδ => deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
      (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
        (gFibreOpBound_ccTensorBilinSymm_ccTensor02Symm (I := I) (M := M) g₀ S hδ))
    (deTurckSobolevNHa2Symm_lipschitzWith_lipConst (I := I) (M := M) (g₀ := g₀) (g_bg := g_bg)
      (4 * Module.finrank ℝ E + 10) ha_super)
    C₁ C₂ hMix
    hRepr
    (deTurckRicci_forcingBootstrap_symm (C₁ := C₁) (C₂ := C₂) (hMix := hMix)
      (I := I) (M := M) g₀ g_bg
      (4 * Module.finrank ℝ E + 10) (by omega))

theorem deturck_ricci_flow_parabolic_short_time_existence
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ T : ℝ, ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      QuasiLinear.IsQuasilinearMetricParabolicSolution (I := I)
        (deTurckRicciRHS (I := I) g_bg) g₀ T g_DT ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
          : TangentBundle I M))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
          : TangentBundle I M))
        (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × M =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun q : ℝ × M =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j
              (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ (chartAt H α).source)) ∧
      (∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
        ContinuousOn
          (fun q : ℝ × M => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j)
            (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α)) := by
  obtain ⟨T, g_DT, hsol, hJ⟩ := deTurckRicci_solution_with_jointRegularity (I := I) g₀ g_bg
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ :=
    Regularity.deTurckRicci_chartRegularity_of_jointChartGramSmooth (I := I) g_bg T g_DT hJ
  exact ⟨T, g_DT, hsol, h2, h3, h4, h5, h6, h7⟩

theorem deTurckRicci_shortTime_existence_of_closed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ T : ℝ, ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      Analysis.Parabolic.QuasiLinear.IsQuasilinearMetricParabolicSolution (I := I)
        (deTurckRicciRHS (I := I) g_bg) g₀ T g_DT := by
  obtain ⟨T, g_DT, hbundle⟩ :=
    deturck_ricci_flow_parabolic_short_time_existence (I := I) g₀ g_bg
  exact ⟨T, g_DT, hbundle.1⟩

end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci

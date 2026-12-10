module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Operator.Gradient.MetricSharpSmoothness
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Geometry.Curvature.RicciDualNorm




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def ricciCovectorChartCoord
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (j : Fin (Module.finrank ℝ E)) (b : M) : ℝ :=
  ricciTensor (I := I) g b (gradFun (I := I) g φ b)
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma ricciCovectorChartCoord_def
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (j : Fin (Module.finrank ℝ E)) (b : M) :
    ricciCovectorChartCoord (I := I) g α φ j b =
      ricciTensor (I := I) g b (gradFun (I := I) g φ b)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricciCovectorChartCoord_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (ricciCovectorChartCoord (I := I) g α φ j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hRic : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) b
        (ricciTensor (I := I) g b)) :=
    ricciTensor_contMDiff (I := I) g
  have hGrad : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => gradFun (I := I) g φ b)) :=
    gradFun_contMDiff_total (I := I) g φ.contMDiff
  have hBasis : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec (I := I) α j)
      (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) α j
  have happ : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun b : M => (⟨b,
          ricciTensor (I := I) g b
            (gradFun (I := I) g φ b)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)⟩ :
          TotalSpace ℝ (Bundle.Trivial M ℝ)))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (b := id) hRic.contMDiffOn hGrad.contMDiffOn hBasis
  change ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => ricciTensor (I := I) g b
        (gradFun (I := I) g φ b) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b))
      (trivializationAt E (TangentSpace I) α).baseSet
  intro b hb
  have hpb := happ b hb
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hpb
  exact hpb.2

noncomputable def chartRicciDualNormSq
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) (b : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    ricciCovectorChartCoord (I := I) g α φ i b *
      ricciCovectorChartCoord (I := I) g α φ j b *
      chartInvGramMatrix (I := I) g α b i j

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma chartRicciDualNormSq_def
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) (b : M) :
    chartRicciDualNormSq (I := I) g α φ b =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ricciCovectorChartCoord (I := I) g α φ i b *
          ricciCovectorChartCoord (I := I) g α φ j b *
          chartInvGramMatrix (I := I) g α b i j := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (chartRicciDualNormSq (I := I) g α φ)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  unfold chartRicciDualNormSq
  refine contMDiffOn_finsetSum (fun i _ => ?_)
  refine contMDiffOn_finsetSum (fun j _ => ?_)
  have h1 := ricciCovectorChartCoord_contMDiffOn (I := I) g α φ i
  have h2 := ricciCovectorChartCoord_contMDiffOn (I := I) g α φ j
  have h3 := chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j
  exact (h1.mul h2).mul h3

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) :
    ContinuousOn (chartRicciDualNormSq (I := I) g α φ)
      (trivializationAt E (TangentSpace I) α).baseSet :=
  (chartRicciDualNormSq_contMDiffOn (I := I) g α φ).continuousOn

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_bdd_on_compact
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {K : Set M} (hK_compact : IsCompact K)
    (hK_subset : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ K, chartRicciDualNormSq (I := I) g α φ b ≤ C := by
  classical
  have h_cont : ContinuousOn (chartRicciDualNormSq (I := I) g α φ) K :=
    (chartRicciDualNormSq_continuousOn (I := I) g α φ).mono hK_subset
  by_cases hK_ne : K.Nonempty
  · obtain ⟨b_max, hb_max_mem, hb_max⟩ :=
      hK_compact.exists_isMaxOn hK_ne h_cont
    refine ⟨max (chartRicciDualNormSq (I := I) g α φ b_max) 0, le_max_right _ _, ?_⟩
    intro b hb
    have h := hb_max hb
    exact h.trans (le_max_left _ _)
  · refine ⟨0, le_refl 0, ?_⟩
    intro b hb
    exfalso; exact hK_ne ⟨b, hb⟩

noncomputable def ricciSharp (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) : TangentSpace I b :=
  DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g b
    (ricciTensor (I := I) g b (gradFun (I := I) g φ b)).toLinearMap

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma ricciSharp_def (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) :
    ricciSharp (I := I) g φ b =
      DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g b
        (ricciTensor (I := I) g b (gradFun (I := I) g φ b)).toLinearMap := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma inner_ricciSharp (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) (w : TangentSpace I b) :
    g.inner b (ricciSharp (I := I) g φ b) w =
      ricciTensor (I := I) g b (gradFun (I := I) g φ b) w := by
  rw [ricciSharp_def]
  exact DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I) g b
    (ricciTensor (I := I) g b (gradFun (I := I) g φ b)).toLinearMap w

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma inner_ricciSharp_right (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) (w : TangentSpace I b) :
    g.inner b w (ricciSharp (I := I) g φ b) =
      ricciTensor (I := I) g b (gradFun (I := I) g φ b) w := by
  rw [g.symm b w (ricciSharp (I := I) g φ b)]
  exact inner_ricciSharp (I := I) g φ b w

noncomputable def ricciSharpChartCoeff
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (k : Fin (Module.finrank ℝ E)) (b : M) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    chartInvGramMatrix (I := I) g α b k j *
      ricciCovectorChartCoord (I := I) g α φ j b

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma ricciSharpChartCoeff_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (k : Fin (Module.finrank ℝ E)) (b : M) :
    ricciSharpChartCoeff (I := I) g α φ k b =
      ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α b k j *
          ricciCovectorChartCoord (I := I) g α φ j b := rfl

noncomputable def ricciSharpChartLocal
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) : TangentSpace I b :=
  ∑ k : Fin (Module.finrank ℝ E),
    ricciSharpChartCoeff (I := I) g α φ k b •
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma inner_ricciSharpChartLocal_chartBasis
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (k : Fin (Module.finrank ℝ E)) :
    g.inner b (ricciSharpChartLocal (I := I) g α φ b)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b) =
      ricciCovectorChartCoord (I := I) g α φ k b := by
  classical
  simpa [ricciSharpChartLocal, ricciSharpChartCoeff, ricciCovectorChartCoord,
    metricSharpChartLocal, metricSharpChartCoeff]
    using inner_metricSharpChartLocal_chartBasis (I := I) g α
      (fun b => (ricciTensor (I := I) g b (gradFun (I := I) g φ b)).toLinearMap) hb k

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciSharpChartLocal_eq_ricciSharp
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ricciSharpChartLocal (I := I) g α φ b =
      ricciSharp (I := I) g φ b := by
  classical
  simpa [ricciSharpChartLocal, ricciSharpChartCoeff, ricciCovectorChartCoord,
    metricSharpChartLocal, metricSharpChartCoeff, ricciSharp]
    using metricSharpChartLocal_eq_metricSharp (I := I) g α
      (fun b => (ricciTensor (I := I) g b (gradFun (I := I) g φ b)).toLinearMap) hb

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_eq_inner_ricciSharp
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartRicciDualNormSq (I := I) g α φ b =
      g.inner b (ricciSharp (I := I) g φ b) (ricciSharp (I := I) g φ b) := by
  classical
  simpa [chartRicciDualNormSq, ricciCovectorChartCoord, ricciSharp]
    using metricSharpChartNormSq_eq_inner (I := I) g α
      (fun b => (ricciTensor (I := I) g b (gradFun (I := I) g φ b)).toLinearMap) hb

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_nonneg
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    0 ≤ chartRicciDualNormSq (I := I) g α φ b := by
  rw [chartRicciDualNormSq_eq_inner_ricciSharp (I := I) g α φ hb]
  exact DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g b _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciPairing_cs_sq
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (b : M) (w : TangentSpace I b) :
    (ricciTensor (I := I) g b (gradFun (I := I) g φ b) w) ^ 2 ≤
      g.inner b (ricciSharp (I := I) g φ b) (ricciSharp (I := I) g φ b) *
        g.inner b w w := by
  rw [show ricciTensor (I := I) g b (gradFun (I := I) g φ b) w =
        g.inner b (ricciSharp (I := I) g φ b) w from
      (inner_ricciSharp (I := I) g φ b w).symm]
  exact metric_inner_cauchy_schwarz_sq (I := I) (M := M) g b _ w

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciPairing_cs_sq_chartLocal
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (w : TangentSpace I b) :
    (ricciTensor (I := I) g b (gradFun (I := I) g φ b) w) ^ 2 ≤
      chartRicciDualNormSq (I := I) g α φ b * g.inner b w w := by
  rw [chartRicciDualNormSq_eq_inner_ricciSharp (I := I) g α φ hb]
  exact ricciPairing_cs_sq (I := I) g φ b w

section GlobalBound

variable [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tsupport_chartAtlasPOU_compact (α : M) :
    IsCompact (tsupport (fun x : M =>
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x)) :=
  isClosed_tsupport _ |>.isCompact

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
private lemma tsupport_chartAtlasPOU_subset_baseSet (α : M) :
    tsupport (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x) ⊆
      (trivializationAt E (TangentSpace I) α).baseSet := by
  intro x hx
  have hsrc : x ∈ (chartAt H α).source :=
    (chartAtlasPOU_isSubordinate I M) α hx
  rw [trivializationAt_baseSet_eq_chartAt_source]
  exact hsrc

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartRicciDualNormSq_bdd_on_chart_tsupport
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ tsupport (fun x : M =>
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x),
      chartRicciDualNormSq (I := I) g α φ b ≤ C :=
  chartRicciDualNormSq_bdd_on_compact (I := I) g α φ
    (tsupport_chartAtlasPOU_compact (I := I) (M := M) α)
    (tsupport_chartAtlasPOU_subset_baseSet (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_global_ricci_dual_normSq_bound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : M,
      g.inner b (ricciSharp (I := I) g φ b) (ricciSharp (I := I) g φ b) ≤ C := by
  classical
  have hbound_each : ∀ α, ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ tsupport (fun x : M =>
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x),
      chartRicciDualNormSq (I := I) g α φ b ≤ C := fun α =>
    chartRicciDualNormSq_bdd_on_chart_tsupport (I := I) (M := M) g φ α
  choose Cfn hCfn_nn hCfn_bdd using hbound_each
  by_cases hM_ne : Nonempty M
  · let b₀ : M := Classical.arbitrary M
    obtain ⟨α_seed, _hα_seed_pos⟩ : ∃ α, 0 < (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b₀ :=
      (chartAtlasPOU I M).exists_pos_of_mem (Set.mem_univ b₀)
    have hα_seed_support : (Function.support ((chartAtlasPOU I M) α_seed)).Nonempty :=
      ⟨b₀, ne_of_gt _hα_seed_pos⟩
    have hα_seed_mem : α_seed ∈ Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M) := by
      rw [Analysis.Integration.Measure.Family.chartAtlasPOU_finset_mem]
      exact hα_seed_support
    have hS_ne : (Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)).Nonempty :=
      ⟨α_seed, hα_seed_mem⟩
    refine ⟨(Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)).sup' hS_ne Cfn, ?_, ?_⟩
    · exact le_trans (hCfn_nn α_seed)
        (Finset.le_sup' (f := Cfn) hα_seed_mem)
    · intro b
      obtain ⟨α₀, hα₀_pos⟩ : ∃ α, 0 < (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b :=
        (chartAtlasPOU I M).exists_pos_of_mem (Set.mem_univ b)
      have hα₀_support : (Function.support ((chartAtlasPOU I M) α₀)).Nonempty :=
        ⟨b, ne_of_gt hα₀_pos⟩
      have hα₀_mem : α₀ ∈ Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M) := by
        rw [Analysis.Integration.Measure.Family.chartAtlasPOU_finset_mem]
        exact hα₀_support
      have hb_tsupp : b ∈ tsupport (fun x : M =>
          (chartAtlasPOU I M α₀ : C^∞⟮I, M; ℝ⟯) x) :=
        subset_tsupport _ (ne_of_gt hα₀_pos)
      have hb_base : b ∈ (trivializationAt E (TangentSpace I) α₀).baseSet :=
        tsupport_chartAtlasPOU_subset_baseSet (I := I) (M := M) α₀ hb_tsupp
      have hg_eq : g.inner b (ricciSharp (I := I) g φ b)
            (ricciSharp (I := I) g φ b) =
          chartRicciDualNormSq (I := I) g α₀ φ b :=
        (chartRicciDualNormSq_eq_inner_ricciSharp (I := I) g α₀ φ hb_base).symm
      rw [hg_eq]
      have hb_le_Cα₀ : chartRicciDualNormSq (I := I) g α₀ φ b ≤ Cfn α₀ :=
        hCfn_bdd α₀ b hb_tsupp
      exact le_trans hb_le_Cα₀ (Finset.le_sup' (f := Cfn) hα₀_mem)
  · refine ⟨0, le_refl 0, ?_⟩
    intro b
    exact absurd ⟨b⟩ hM_ne

end GlobalBound




end DifferentialGeometry.Geometry.Curvature.RicciDualNorm

end

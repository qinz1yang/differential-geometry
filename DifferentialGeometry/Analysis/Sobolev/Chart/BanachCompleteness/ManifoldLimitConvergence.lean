module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Preliminaries
public import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.Banach
public import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.CompletenessLp
public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.MeasurablePullback
public import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartAe
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Completeness.IteratedSobolevBanach

@[expose] public section

section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section
variable [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem wkpNormChart_cauchy_of_seminormCauchySeq
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (hf : CauchySeq f) :
    ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε := by
  intro ε hε_pos
  rw [Metric.cauchySeq_iff] at hf
  obtain ⟨N, hN⟩ := hf ε hε_pos
  refine ⟨N, ?_⟩
  intro m n hm hn
  have hdist := hN m hm n hn
  rw [dist_eq_norm] at hdist
  have h_norm_eq : ‖f m - f n‖ =
      (wkpNormChart (I := I) (M := M) k p (wkpChartFun (f m - f n))).toReal := rfl
  rw [h_norm_eq] at hdist
  have h_sub_val :
      wkpChartFun (f m - f n) =
        fun x => wkpChartFun (f m) x - wkpChartFun (f n) x := by
    ext x; rfl
  rw [h_sub_val] at hdist
  have h_lt_top : wkpNormChart (I := I) (M := M) k p
      (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) < ⊤ :=
    wkpNormChart_lt_top_of_memWkpChart (I := I) (M := M) hp
      (MemWkpChart_sub (I := I) (M := M) hp
        (wkpChartFun_memWkpChart (f m)) (wkpChartFun_memWkpChart (f n)))
  have h_ne_top : wkpNormChart (I := I) (M := M) k p
      (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≠ ⊤ := h_lt_top.ne
  rw [← ENNReal.ofReal_toReal h_ne_top]
  exact ENNReal.ofReal_le_ofReal hdist.le

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_cauchy_of_wkpNormChart_cauchy
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
        (fun y => chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
          (wkpChartFun (f m)) y -
          chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
            (wkpChartFun (f n)) y)
        (chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε := by
  intro ε hε_pos
  obtain ⟨N, hN⟩ := h_cauchy ε hε_pos
  refine ⟨N, ?_⟩
  intro m n hm hn
  have h_le := hN m n hm hn
  have h_chartPushed_eq : (fun y => chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        (wkpChartFun (f m)) y -
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
          (wkpChartFun (f n)) y) =
      chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) := by
    funext y
    unfold chartPushed
    ring
  rw [h_chartPushed_eq]
  unfold wkpNormChart at h_le
  have h_summand_le_tsum :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
          (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x))
        (chartTargetEuclid (I := I) (M := M) α) ≤
      ∑' α' : M,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α'
            (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x))
          (chartTargetEuclid (I := I) (M := M) α') :=
    le_tsum (f := fun α' : M =>
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α'
          (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x))
        (chartTargetEuclid (I := I) (M := M) α')) α
  exact le_trans h_summand_le_tsum h_le

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chart_limit
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    ∃ v_α : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p v_α
        (chartTargetEuclid (I := I) (M := M) α) ∧
      Tendsto
        (fun n =>
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) k p
            (fun y => chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
              (wkpChartFun (f n)) y - v_α y)
            (chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) := by
  have h_chart_cauchy := chartPushed_cauchy_of_wkpNormChart_cauchy
    (I := I) (M := M) (hp := hp) h_cauchy α
  have h_chart_mem : ∀ n,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
          (wkpChartFun (f n)))
        (chartTargetEuclid (I := I) (M := M) α) := fun n =>
    (wkpChartFun_memWkpChart (f n)) α
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.exists_limit_of_wkpNorm_cauchy
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    k p hp_one h_chart_mem h_chart_cauchy

noncomputable def chartLimit
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  (exists_chart_limit (I := I) (M := M) hp_one h_cauchy α).choose

omit [NeZero (Module.finrank ℝ E)] in
lemma chartLimit_memWkp
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p
      (chartLimit (I := I) (M := M) hp_one h_cauchy α)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (exists_chart_limit (I := I) (M := M) hp_one h_cauchy α).choose_spec.1

omit [NeZero (Module.finrank ℝ E)] in
lemma chartLimit_tendsto
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    Tendsto
      (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p
          (fun y => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
            (wkpChartFun (f n)) y -
            chartLimit (I := I) (M := M) hp_one h_cauchy α y)
          (chartTargetEuclid (I := I) (M := M) α))
      atTop (𝓝 0) :=
  (exists_chart_limit (I := I) (M := M) hp_one h_cauchy α).choose_spec.2

omit [NeZero (Module.finrank ℝ E)] in
lemma chartLimit_ae_zero
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    chartLimit (I := I) (M := M) hp_one h_cauchy α
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          toEuclidean ''
            ((extChartAt I α) ''
              (tsupport
                ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ))))]
        0 := by
  classical
  have h_v := chartLimit_tendsto (I := I) (M := M)
    hp_one h_cauchy α
  have h_eLp : Tendsto
      (fun n => eLpNorm
        (fun y => chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
          (wkpChartFun (f n)) y -
          chartLimit (I := I) (M := M) hp_one h_cauchy α y)
        p (volume.restrict (chartTargetEuclid (I := I) (M := M) α)))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε_pos
    rw [ENNReal.tendsto_atTop_zero] at h_v
    obtain ⟨N, hN⟩ := h_v ε hε_pos
    refine ⟨N, ?_⟩
    intro n hn
    have h_eLp_le_wkp :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_iterWeakPartial_le_wkpNorm
        (d := Module.finrank ℝ E) (k := k) p
        (fun y => chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
          (wkpChartFun (f n)) y -
          chartLimit (I := I) (M := M) hp_one h_cauchy α y)
        (chartTargetEuclid (I := I) (M := M) α) 0 (Nat.zero_le _) ![]
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
      at h_eLp_le_wkp
    exact le_trans h_eLp_le_wkp (hN n hn)
  have hp_zero : p ≠ 0 := by
    intro h
    rw [h] at hp_one
    exact absurd hp_one (by norm_num : ¬ ((1 : ℝ≥0∞) ≤ 0))
  have h_meas : TendstoInMeasure
      (volume.restrict (chartTargetEuclid (I := I) (M := M) α))
      (fun n => chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        (wkpChartFun (f n)))
      atTop (chartLimit (I := I) (M := M) hp_one h_cauchy α) :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hp_zero hp_top h_eLp
  obtain ⟨ns, _hns, h_ae⟩ := h_meas.exists_seq_tendsto_ae
  have hK_compact : IsCompact
      (toEuclidean ''
        ((extChartAt I α) ''
          (tsupport
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))) := by
    have h_tsupport : IsCompact
        (tsupport
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)) :=
      (isClosed_tsupport _).isCompact
    have h_sub :
        tsupport
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ) ⊆
          (extChartAt I α).source := by
      intro x hx
      have hx_source : x ∈ (chartAt H α).source :=
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M α hx
      rwa [extChartAt_source]
    have h_chart_image : IsCompact
        ((extChartAt I α) ''
          (tsupport
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ))) :=
      h_tsupport.image_of_continuousOn ((continuousOn_extChartAt α).mono h_sub)
    exact h_chart_image.image toEuclidean.continuous
  have h_off_meas : MeasurableSet
      (chartTargetEuclid (I := I) (M := M) α \
        toEuclidean ''
          ((extChartAt I α) ''
            (tsupport
              ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))) :=
    (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α).diff
      hK_compact.measurableSet
  have h_ae_off :
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          toEuclidean ''
            ((extChartAt I α) ''
              (tsupport
                ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))),
        Tendsto
          (fun i => chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
            (wkpChartFun (f (ns i))) y)
          atTop
          (𝓝 (chartLimit (I := I) (M := M) hp_one h_cauchy α y)) :=
    h_ae.filter_mono
      (ae_mono (Measure.restrict_mono_set volume Set.sdiff_subset))
  filter_upwards [h_ae_off, ae_restrict_mem h_off_meas] with y hy_tendsto hy_off
  have hzero : ∀ i, chartPushed (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
      (wkpChartFun (f (ns i))) y = 0 := by
    intro i
    exact Sobolev.Manifold.Embedding.chartPushed_support_subset_compact_in_target (I := I) (M := M)
      α (wkpChartFun (f (ns i))) y hy_off.1 hy_off.2
  exact tendsto_nhds_unique hy_tendsto
    (by
      simp only [hzero]
      change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ))
      exact tendsto_const_nhds)

noncomputable def manifoldLimitFun
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε) : M → ℝ :=
  fun x =>
    ∑ β ∈ DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      pullbackToManifold (I := I) β
        (chartLimit (I := I) (M := M) hp_one h_cauchy β) x

omit [NeZero (Module.finrank ℝ E)] in
lemma wkpChartFun_eq_finset_sum_pullback
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (u : WkpChart (I := I) (M := M) k p hp) :
    (fun x : M => wkpChartFun u x) =
      fun x =>
        ∑ β ∈ DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset
            (I := I) (M := M),
          pullbackToManifold (I := I) β
            (chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) β
              (wkpChartFun u)) x := by
  funext x
  rw [Finset.sum_congr rfl (fun β _ => congrFun
    (pullbackToManifold_chartPushed_eq_pou_mul (I := I) β (wkpChartFun u)) x)]
  simpa using congrFun
    (fun_eq_finset_sum_pou_mul (I := I) (M := M) (wkpChartFun u)) x

end

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end

section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [IsManifold I ∞ M] in
lemma pullback_eq_chart (α : M) (v : EuclN → ℝ) :
    pullbackToManifold (I := I) α v = chartPullback I α v := by
  funext x
  by_cases hx : x ∈ (chartAt H α).source
  · rw [pullbackToManifold_apply_of_mem (I := I) (α := α) v hx,
      chartPullback_apply_of_mem (I := I) (M := M) α v hx]
  · rw [pullbackToManifold_apply_of_notMem (I := I) (α := α) v hx,
      chartPullback_apply_of_notMem (I := I) (M := M) α v hx]

theorem limitFun_memWkp
    [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε) :
    MemWkpChart (I := I) (M := M) k p
      (manifoldLimitFun (I := I) (M := M) hp_one h_cauchy) := by
  classical
  intro γ
  let ρ := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M
  let S := DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset
    (I := I) (M := M)
  let L : M → EuclN → ℝ := fun β =>
    chartLimit (I := I) (M := M) hp_one h_cauchy β
  let q : M → EuclN → ℝ := fun β =>
    chartPushed (I := I) (M := M) ρ γ (chartPullback I β (L β))
  have hq_mem : ∀ β : M,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p (q β)
        (chartTargetEuclid (I := I) (M := M) γ) := by
    intro β
    let Kβ : Set M := tsupport ((ρ β : C^∞⟮I, M; ℝ⟯) : M → ℝ)
    have hKβ_compact : IsCompact Kβ := (isClosed_tsupport _).isCompact
    have hKβ_sub : Kβ ⊆ (chartAt H β).source :=
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M β
    obtain ⟨_C, _hC, hcross⟩ := crossChartAeJoint (I := I) (M := M)
      k hp_one hp_top γ β hKβ_compact hKβ_sub
    have hL_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p (L β)
        (chartTargetEuclid (I := I) (M := M) β) :=
      chartLimit_memWkp (I := I) (M := M)
        hp_one h_cauchy β
    have hL_zero : L β =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) β \
          (fun x : M => (toEuclidean (E := E)) (extChartAt I β x)) '' Kβ)] 0 := by
      simpa only [L, Kβ, ρ, Set.image_image, Function.comp_apply] using
        (chartLimit_ae_zero (I := I) (M := M)
          hp_one hp_top h_cauchy β)
    exact (hcross hL_mem hL_zero).1
  have hsum_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p (fun y => ∑ β ∈ S, q β y)
      (chartTargetEuclid (I := I) (M := M) γ) := by
    have hΩ : IsOpen (chartTargetEuclid (I := I) (M := M) γ) :=
      chartTargetEuclid_isOpen (I := I) (M := M) γ
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_zero_fun
          (d := Module.finrank ℝ E) hp_one hΩ
    | @insert β T hβ ih =>
        have h_eq :
            (fun y : EuclN => ∑ δ ∈ insert β T, q δ y) =
              (fun y : EuclN => q β y + ∑ δ ∈ T, q δ y) := by
          funext y
          rw [Finset.sum_insert hβ]
        rw [h_eq]
        exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.add
          (d := Module.finrank ℝ E) hp_one hΩ
          (hq_mem β) ih
  have hpushed_eq :
      chartPushed (I := I) (M := M) ρ γ
          (manifoldLimitFun (I := I) (M := M) hp_one h_cauchy) =
        fun y => ∑ β ∈ S, q β y := by
    funext y
    unfold manifoldLimitFun chartPushed
    change (ρ γ : C^∞⟮I, M; ℝ⟯)
          ((extChartAt I γ).symm ((toEuclidean (E := E)).symm y)) *
        (∑ β ∈ S, pullbackToManifold (I := I) β (L β)
          ((extChartAt I γ).symm ((toEuclidean (E := E)).symm y))) =
      ∑ β ∈ S,
        (ρ γ : C^∞⟮I, M; ℝ⟯)
            ((extChartAt I γ).symm ((toEuclidean (E := E)).symm y)) *
          chartPullback I β (L β)
            ((extChartAt I γ).symm ((toEuclidean (E := E)).symm y))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro β _
    rw [pullback_eq_chart (I := I) (M := M)]
  rw [hpushed_eq]
  exact hsum_mem

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def chartErr
    [hCompact : CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (n : ℕ) (β : M) : EuclN → ℝ := by
  let _ := hCompact
  exact fun y =>
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) β
        (wkpChartFun (f n)) y -
      chartLimit (I := I) (M := M) hp_one h_cauchy β y

lemma chartErr_mem
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (n : ℕ) (β : M) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p
      (chartErr (I := I) (M := M) hp_one h_cauchy n β)
      (chartTargetEuclid (I := I) (M := M) β) := by
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.sub
    (d := Module.finrank ℝ E) hp_one
    (chartTargetEuclid_isOpen (I := I) (M := M) β)
    ((wkpChartFun_memWkpChart (f n)) β)
    (chartLimit_memWkp (I := I) (M := M)
      hp_one h_cauchy β)

lemma chartErr_ae_zero
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (n : ℕ) (β : M) :
    chartErr (I := I) (M := M) hp_one h_cauchy n β =ᵐ[
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) β \
          toEuclidean ''
            ((extChartAt I β) ''
              tsupport
                ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) β : M → ℝ)))] 0 := by
  classical
  have h_off_meas : MeasurableSet
      (chartTargetEuclid (I := I) (M := M) β \
        Approximation.Density.chartImagePOUTsupport (I := I) (M := M) β) :=
    (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) β).diff
      (Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) β).measurableSet
  filter_upwards [chartLimit_ae_zero (I := I) (M := M) hp_one hp_top h_cauchy β,
    ae_restrict_mem h_off_meas] with y hy_lim hy
  have hy_push : chartPushed (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) β
      (wkpChartFun (f n)) y = 0 :=
    Approximation.Density.chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M) β
      (wkpChartFun (f n)) hy.1 hy.2
  change chartPushed (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) β
      (wkpChartFun (f n)) y -
    chartLimit (I := I) (M := M) hp_one h_cauchy β y = 0
  simp only [hy_push, hy_lim, Pi.zero_apply, sub_zero]

omit [IsManifold I ∞ M] in
lemma pullback_sub (β : M) (v w : EuclN → ℝ) :
    pullbackToManifold (I := I) β (fun y => v y - w y) =
      fun x => pullbackToManifold (I := I) β v x -
        pullbackToManifold (I := I) β w x := by
  classical
  funext x
  by_cases hx : x ∈ (chartAt H β).source
  · simp only [pullbackToManifold_apply_of_mem (I := I) (α := β) _ hx]
  · simp only [pullbackToManifold_apply_of_notMem (I := I) (α := β) _ hx,
      sub_zero]

lemma limitFun_decomp
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε)
    (n : ℕ) :
    (fun x => wkpChartFun (f n) x -
        manifoldLimitFun (I := I) (M := M) hp_one h_cauchy x) =
      fun x =>
        ∑ β ∈ DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset
            (I := I) (M := M),
          chartPullback I β
            (chartErr (I := I) (M := M) hp_one h_cauchy n β) x := by
  classical
  let S := DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset
    (I := I) (M := M)
  funext x
  have h_iter := congrFun
    (wkpChartFun_eq_finset_sum_pullback (I := I) (M := M) (f n)) x
  rw [h_iter]
  unfold manifoldLimitFun
  change
    (∑ β ∈ S, pullbackToManifold (I := I) β
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) β
          (wkpChartFun (f n))) x) -
      (∑ β ∈ S, pullbackToManifold (I := I) β
        (chartLimit (I := I) (M := M) hp_one h_cauchy β) x) =
    ∑ β ∈ S, chartPullback I β
      (chartErr (I := I) (M := M) hp_one h_cauchy n β) x
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro β _
  rw [← pullback_eq_chart (I := I) (M := M)]
  unfold chartErr
  rw [pullback_sub]

theorem limitFun_tendsto
    [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (I := I) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f m) x - wkpChartFun (f n) x) ≤
        ENNReal.ofReal ε) :
    Tendsto
      (fun n => wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f n) x -
          manifoldLimitFun (I := I) (M := M) hp_one h_cauchy x))
      atTop (𝓝 0) := by
  classical
  let ρ := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M
  let S := DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset
    (I := I) (M := M)
  let K : M → Set M := fun β => tsupport ((ρ β : C^∞⟮I, M; ℝ⟯) : M → ℝ)
  have hK_compact : ∀ β : M, IsCompact (K β) := fun _ =>
    (isClosed_tsupport _).isCompact
  have hK_sub : ∀ β : M, K β ⊆ (chartAt H β).source := fun β =>
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M β
  let C : M → M → ℝ := fun γ β =>
    (crossChartAeJoint (I := I) (M := M) k hp_one hp_top γ β
      (hK_compact β) (hK_sub β)).choose
  have hq : ∀ n γ β,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k p
          (chartPushed (I := I) (M := M) ρ γ
            (chartPullback I β
              (chartErr (I := I) (M := M) hp_one h_cauchy n β)))
          (chartTargetEuclid (I := I) (M := M) γ) ∧
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p
          (chartPushed (I := I) (M := M) ρ γ
            (chartPullback I β
              (chartErr (I := I) (M := M) hp_one h_cauchy n β)))
          (chartTargetEuclid (I := I) (M := M) γ) ≤
        ENNReal.ofReal (C γ β) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) k p
            (chartErr (I := I) (M := M) hp_one h_cauchy n β)
            (chartTargetEuclid (I := I) (M := M) β) := by
    intro n γ β
    refine (crossChartAeJoint (I := I) (M := M) k hp_one hp_top γ β
      (hK_compact β) (hK_sub β)).choose_spec.2
      (chartErr_mem (I := I) (M := M)
        hp_one h_cauchy n β)
      ?_
    simpa only [K, ρ, Set.image_image, Function.comp_apply] using
      (chartErr_ae_zero (I := I) (M := M)
        hp_one hp_top h_cauchy n β)
  let term : ℕ → M → M → ℝ := fun n β =>
    chartPullback I β
      (chartErr (I := I) (M := M) hp_one h_cauchy n β)
  have hterm_mem : ∀ n β,
      MemWkpChart (I := I) (M := M) k p (term n β) := by
    intro n β γ
    exact (hq n γ β).1
  have h_bound : ∀ n,
      wkpNormChart (I := I) (M := M) k p
          (fun x => wkpChartFun (f n) x -
            manifoldLimitFun (I := I) (M := M) hp_one h_cauchy x) ≤
        ∑ β ∈ S, ∑ γ ∈ S,
          ENNReal.ofReal (C γ β) *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) k p
              (chartErr (I := I) (M := M) hp_one h_cauchy n β)
              (chartTargetEuclid (I := I) (M := M) β) := by
    intro n
    rw [limitFun_decomp (I := I) (M := M) hp_one h_cauchy n]
    refine (Approximation.Density.wkpNormChart_finset_sum_le (I := I) (M := M) hp_one S
      (term n) (fun β _ => hterm_mem n β)).trans ?_
    refine Finset.sum_le_sum ?_
    intro β _
    rw [Approximation.Density.wkpNormChart_eq_finset_sum (I := I) (M := M) k hp_one]
    exact Finset.sum_le_sum (fun γ _ => (hq n γ β).2)
  have h_pair : ∀ β ∈ S, ∀ γ ∈ S,
      Tendsto
        (fun n => ENNReal.ofReal (C γ β) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) k p
            (chartErr (I := I) (M := M) hp_one h_cauchy n β)
            (chartTargetEuclid (I := I) (M := M) β))
        atTop (𝓝 0) := by
    intro β _ γ _
    have h_err_tendsto : Tendsto
        (fun n => DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p
          (chartErr (I := I) (M := M) hp_one h_cauchy n β)
          (chartTargetEuclid (I := I) (M := M) β))
        atTop (𝓝 0) := by
      simpa only [chartErr] using
        (chartLimit_tendsto (I := I) (M := M)
          hp_one h_cauchy β)
    have hC_ne_top : ENNReal.ofReal (C γ β) ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.ofReal_ne_top
    have hmul := ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (C γ β)) (b := 0) h_err_tendsto
      (Or.inr hC_ne_top)
    simpa using hmul
  have h_inner : ∀ β ∈ S,
      Tendsto
        (fun n => ∑ γ ∈ S,
          ENNReal.ofReal (C γ β) *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) k p
              (chartErr (I := I) (M := M) hp_one h_cauchy n β)
              (chartTargetEuclid (I := I) (M := M) β))
        atTop (𝓝 0) := by
    intro β hβ
    simpa using tendsto_finsetSum S (fun γ hγ => h_pair β hβ γ hγ)
  have h_rhs : Tendsto
      (fun n => ∑ β ∈ S, ∑ γ ∈ S,
        ENNReal.ofReal (C γ β) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) k p
            (chartErr (I := I) (M := M) hp_one h_cauchy n β)
            (chartTargetEuclid (I := I) (M := M) β))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S h_inner
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h_rhs
    (Filter.Eventually.of_forall (fun _ => zero_le))
    (Filter.Eventually.of_forall h_bound)

theorem wkpChart_complete
    [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (k : ℕ) {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞)) :
    CompleteSpace (WkpChart (I := I) (M := M) k p hp_one) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  let h_cauchy := wkpNormChart_cauchy_of_seminormCauchySeq
    (I := I) (M := M) (k := k) (p := p) hf
  let uFun := manifoldLimitFun (I := I) (M := M)
    hp_one h_cauchy
  have hu_mem : MemWkpChart (I := I) (M := M) k p uFun := by
    exact limitFun_memWkp (I := I) (M := M)
      hp_one hp_top h_cauchy
  let u : WkpChart (I := I) (M := M) k p hp_one := ⟨uFun, hu_mem⟩
  refine ⟨u, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_enn := limitFun_tendsto (I := I) (M := M)
    hp_one hp_top h_cauchy
  have h_real : Tendsto
      (fun n => (wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f n) x -
          manifoldLimitFun (I := I) (M := M) hp_one h_cauchy x)).toReal)
      atTop (𝓝 (0 : ℝ)) := by
    exact Tendsto.congr' (Filter.Eventually.of_forall fun _ => rfl)
      ((ENNReal.tendsto_toReal
        (by simp : (0 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))).comp h_enn)
  have hfun : ∀ n,
      wkpChartFun (f n - u) =
        fun x => wkpChartFun (f n) x - uFun x := by
    intro n
    rfl
  have hnorm_eq : (fun n => ‖f n - u‖) =
      fun n => (wkpNormChart (I := I) (M := M) k p
        (fun x => wkpChartFun (f n) x - uFun x)).toReal := by
    funext n
    rw [norm_wkpChart_def, hfun n]
  rw [hnorm_eq]
  simpa only [uFun] using h_real

theorem wkpQuot_complete
    [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (k : ℕ) {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞)) :
    CompleteSpace (WkpChartQuot (I := I) (M := M) k p hp_one) :=
  SeparationQuotient.completeSpace_iff.mpr
    (wkpChart_complete (I := I) (M := M) k hp_one hp_top)

end Chart
end Sobolev
end Analysis
end DifferentialGeometry

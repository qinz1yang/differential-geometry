module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
public import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.CompletenessLp

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich


namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [IsManifold I ∞ M] in
lemma chartPushedRaw_pou_mul_eq_zero_off_target
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ Chart.chartTargetEuclid (I := I) (M := M) α) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) y = 0 :=
  Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α
    (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) hy

omit [IsManifold I ∞ M] in
lemma chartPushed_eq_chartPushedRaw_pou_ae
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (α : M) (u : M → ℝ) :
    Chart.chartPushed (I := I) (M := M) ρ α u
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)]
      Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x) := by
  filter_upwards [self_mem_ae_restrict
    (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α)] with y hy
  exact Chart.chartPushed_eq_chartPushedRaw_pou_mul_on_target
    (I := I) (M := M) ρ α u hy

variable [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [I.Boundaryless] in
lemma isCompact_extChartAt_image_tsupport_chartAtlasPOU_and_subset_target
    (α : M) :
    IsCompact ((extChartAt I α) ''
      (tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        : M → ℝ))) ∧
    (extChartAt I α) ''
      (tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        : M → ℝ)) ⊆
      (extChartAt I α).target := by
  have hsubord :
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M).IsSubordinate
        (fun α : M => (chartAt H α).source) :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate (I := I) (M := M)
  have hsupp_sub : tsupport
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆
      (chartAt H α).source := hsubord α
  exact Integration.Measure.Chart.image_extChartAt_tsupport_compact_subset_target
    (I := I) (M := M)
    (u := ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
    (α := α) hsupp_sub

omit [I.Boundaryless] in
private lemma toEuclidean_image_tsupport_pou_compact_subset_target
    (α : M) :
    IsCompact (toEuclidean ''
        ((extChartAt I α) ''
          (tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ)))) ∧
      toEuclidean ''
        ((extChartAt I α) ''
          (tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ))) ⊆
        Chart.chartTargetEuclid (I := I) (M := M) α := by
  obtain ⟨hcomp, hsub⟩ :=
    isCompact_extChartAt_image_tsupport_chartAtlasPOU_and_subset_target (I := I) (M := M) α
  refine ⟨hcomp.image (toEuclidean (E := E)).continuous, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact ⟨z, hsub hz, rfl⟩

noncomputable def chartCompact (α : M) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  toEuclidean ''
    ((extChartAt I α) ''
      (tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ)))

omit [I.Boundaryless] in
lemma chartCompact_isCompact (α : M) :
    IsCompact (chartCompact (I := I) (M := M) α) :=
  (toEuclidean_image_tsupport_pou_compact_subset_target (I := I) (M := M) α).1

omit [I.Boundaryless] in
lemma chartCompact_subset_chartTargetEuclid (α : M) :
    chartCompact (I := I) (M := M) α ⊆ Chart.chartTargetEuclid (I := I) (M := M) α :=
  (toEuclidean_image_tsupport_pou_compact_subset_target (I := I) (M := M) α).2

noncomputable def chartThickeningRadius (α : M) : ℝ :=
  ((chartCompact_isCompact (I := I) (M := M) α).exists_thickening_subset_open
    (Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartCompact_subset_chartTargetEuclid (I := I) (M := M) α)).choose

private lemma chartThickeningRadius_pos (α : M) :
    0 < chartThickeningRadius (I := I) (M := M) α :=
  ((chartCompact_isCompact (I := I) (M := M) α).exists_thickening_subset_open
    (Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartCompact_subset_chartTargetEuclid (I := I) (M := M) α)).choose_spec.1

private lemma chartThickeningRadius_subset (α : M) :
    Metric.thickening (chartThickeningRadius (I := I) (M := M) α)
        (chartCompact (I := I) (M := M) α) ⊆
      Chart.chartTargetEuclid (I := I) (M := M) α :=
  ((chartCompact_isCompact (I := I) (M := M) α).exists_thickening_subset_open
    (Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartCompact_subset_chartTargetEuclid (I := I) (M := M) α)).choose_spec.2

noncomputable def chartNeighborhood (α : M) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  Metric.thickening (chartThickeningRadius (I := I) (M := M) α)
    (chartCompact (I := I) (M := M) α)

private lemma chartNeighborhood_isOpen (α : M) :
    IsOpen (chartNeighborhood (I := I) (M := M) α) :=
  Metric.isOpen_thickening

private lemma chartNeighborhood_isBounded (α : M) :
    Bornology.IsBounded (chartNeighborhood (I := I) (M := M) α) :=
  (chartCompact_isCompact (I := I) (M := M) α).isBounded.thickening

private lemma chartNeighborhood_subset_chartTargetEuclid (α : M) :
    chartNeighborhood (I := I) (M := M) α ⊆ Chart.chartTargetEuclid (I := I) (M := M) α :=
  chartThickeningRadius_subset (I := I) (M := M) α

private lemma chartCompact_subset_chartNeighborhood (α : M) :
    chartCompact (I := I) (M := M) α ⊆ chartNeighborhood (I := I) (M := M) α :=
  Metric.self_subset_thickening
    (chartThickeningRadius_pos (I := I) (M := M) α)
    (chartCompact (I := I) (M := M) α)

omit [I.Boundaryless] in
lemma chartPushedRaw_pou_mul_eq_zero_off_chartCompact
    (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ chartCompact (I := I) (M := M) α) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x) y = 0 := by
  classical
  by_cases hy_target : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α
  · have hsmul :
        tsupport (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) ⊆
          tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
      have h_eq : (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) =
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x • u x) := by
        funext x; rfl
      rw [h_eq]
      exact tsupport_smul_subset_left
        (f := fun x : M => ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) (g := u)
    have h_support_sub :
        tsupport (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) ⊆
          (chartAt H α).source := by
      have hsubord :
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M).IsSubordinate
            (fun α : M => (chartAt H α).source) :=
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate (I := I) (M := M)
      exact hsmul.trans (hsubord α)
    apply Integration.Measure.Chart.chartPushedRaw_eq_zero_off_image_tsupport
      (I := I) (M := M)
      (u := fun x : M => ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * u x)
      (α := α) hy_target
    intro hcontra
    apply hy
    obtain ⟨z, hz_chart_image, hzy⟩ := hcontra
    obtain ⟨x, hx_support, hxz⟩ := hz_chart_image
    refine ⟨z, ⟨x, ?_, hxz⟩, hzy⟩
    have h_t_sub : tsupport (fun y : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        I M α : C^∞⟮I, M; ℝ⟯) y * u y) ⊆ tsupport
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          : M → ℝ) := by
      have h_eq : (fun y : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) y * u y) =
          (fun y : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) y • u y) := by
        funext y; rfl
      rw [h_eq]
      exact tsupport_smul_subset_left
        (f := fun y : M => ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) y) (g := u)
    exact h_t_sub hx_support
  · exact Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy_target

lemma chartPushedRaw_pou_mul_tsupport_subset_chartNeighborhood
    (α : M) (u : M → ℝ) :
    tsupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
      chartNeighborhood (I := I) (M := M) α := by
  have h_support_sub_compact :
      Function.support (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
        chartCompact (I := I) (M := M) α := by
    intro y hy
    by_contra hcontra
    apply hy
    exact chartPushedRaw_pou_mul_eq_zero_off_chartCompact (I := I) (M := M) α u hcontra
  have h_compact_closed : IsClosed (chartCompact (I := I) (M := M) α) :=
    (chartCompact_isCompact (I := I) (M := M) α).isClosed
  have h_tsupp_sub_compact :
      tsupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
        chartCompact (I := I) (M := M) α := by
    rw [tsupport]
    exact h_compact_closed.closure_subset_iff.mpr h_support_sub_compact
  exact h_tsupp_sub_compact.trans (chartCompact_subset_chartNeighborhood (I := I) (M := M) α)

omit [I.Boundaryless] in
lemma chartPushedRaw_pou_mul_hasCompactSupport
    (α : M) (u : M → ℝ) :
    HasCompactSupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x)) := by
  have h_tsupp_sub :
      tsupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
        chartCompact (I := I) (M := M) α := by
    intro y hy
    by_contra hcontra
    have h_support_sub_compact :
        Function.support (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
          chartCompact (I := I) (M := M) α := by
      intro z hz
      by_contra hcontraZ
      apply hz
      exact chartPushedRaw_pou_mul_eq_zero_off_chartCompact (I := I) (M := M) α u hcontraZ
    have h_compact_closed : IsClosed (chartCompact (I := I) (M := M) α) :=
      (chartCompact_isCompact (I := I) (M := M) α).isClosed
    have htsupp_sub :
        tsupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆
          chartCompact (I := I) (M := M) α := by
      rw [tsupport]
      exact h_compact_closed.closure_subset_iff.mpr h_support_sub_compact
    exact hcontra (htsupp_sub hy)
  exact (chartCompact_isCompact (I := I) (M := M) α).of_isClosed_subset
    isClosed_closure h_tsupp_sub

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
omit [IsManifold I ∞ M] in
lemma chartPushedRaw_sub
    (α : M) (u v : M → ℝ) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α (fun x => u x - v x) =
      fun y => Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α u y -
        Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α v y := by
  classical
  funext y
  unfold Integration.Measure.Chart.chartPushedRaw
  by_cases hy : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α
  · simp [hy]
  · simp [hy]

omit [I.Boundaryless] [CompactSpace M] in
omit [IsManifold I ∞ M] [T2Space M] in
lemma chartPushedRaw_pullbackToM_apply
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (Integration.Measure.Chart.pullbackToM (M := M) I α w) y =
      (Chart.chartTargetEuclid (I := I) (M := M) α).indicator w y := by
  classical
  by_cases hy : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α
  · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
    rw [Set.indicator_of_mem hy]
    rw [Integration.Measure.Chart.pullbackToM_apply_of_mem (M := M) (I := I) α w
      (Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy)]
    obtain ⟨z, hz_target, hzy⟩ := hy
    have hz_eq : (extChartAt I α) ((extChartAt I α).symm z) = z :=
      (extChartAt I α).right_inv hz_target
    have hy_symm : (toEuclidean (E := E)).symm y = z := by
      rw [← hzy]; exact (toEuclidean (E := E)).symm_apply_apply z
    rw [hy_symm, hz_eq, ← hzy]
  · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy]
    rw [Set.indicator_of_notMem hy]

omit [I.Boundaryless] [CompactSpace M] in
omit [IsManifold I ∞ M] [T2Space M] in
lemma chartPushedRaw_pullbackToM_eq_indicator
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α (Integration.Measure.Chart.pullbackToM (M := M) I α w) =
      (Chart.chartTargetEuclid (I := I) (M := M) α).indicator w := by
  funext y
  exact chartPushedRaw_pullbackToM_apply (I := I) (M := M) α w y

omit [I.Boundaryless] in
lemma pullbackToM_tsupport_subset_of_support_in_chartCompact
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (hw_support : tsupport w ⊆ chartCompact (I := I) (M := M) α) :
    tsupport (Integration.Measure.Chart.pullbackToM (M := M) I α w) ⊆ (chartAt H α).source := by
  classical
  set P : Set M :=
    (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      (extChartAt I α).symm ((toEuclidean : E ≃L[ℝ] _).symm y)) ''
        chartCompact (I := I) (M := M) α
  have hP_compact : IsCompact P := by
    apply (chartCompact_isCompact (I := I) (M := M) α).image_of_continuousOn
    have hcompact_sub_target := chartCompact_subset_chartTargetEuclid (I := I) (M := M) α
    exact (Integration.Measure.Chart.continuousOn_symm_toEuclideanSymm (I := I) (M := M) α).mono hcompact_sub_target
  have hP_subset_source : P ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy_compact, rfl⟩
    have hy_target : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α :=
      chartCompact_subset_chartTargetEuclid (I := I) (M := M) α hy_compact
    exact Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy_target
  have h_support_sub : Function.support (Integration.Measure.Chart.pullbackToM (M := M) I α w) ⊆ P := by
    intro x hx
    by_cases hxsource : x ∈ (chartAt H α).source
    · have hpb : Integration.Measure.Chart.pullbackToM (M := M) I α w x =
          w (toEuclidean (extChartAt I α x)) :=
        Integration.Measure.Chart.pullbackToM_apply_of_mem (M := M) (I := I) α w hxsource
      have hwy_ne : w (toEuclidean (extChartAt I α x)) ≠ 0 := by
        intro h
        apply hx
        rw [hpb, h]
      have hy_chartCompact :
          (toEuclidean : E ≃L[ℝ] _) (extChartAt I α x) ∈
            chartCompact (I := I) (M := M) α := by
        apply hw_support
        exact subset_tsupport _ (Function.mem_support.mpr hwy_ne)
      refine ⟨(toEuclidean : E ≃L[ℝ] _) (extChartAt I α x), hy_chartCompact, ?_⟩
      change (extChartAt I α).symm
        ((toEuclidean : E ≃L[ℝ] _).symm
          ((toEuclidean : E ≃L[ℝ] _) (extChartAt I α x))) = x
      have h_t_inv : (toEuclidean : E ≃L[ℝ] _).symm
          ((toEuclidean : E ≃L[ℝ] _) (extChartAt I α x)) = extChartAt I α x := by
        simp
      rw [h_t_inv]
      have hsource :
          x ∈ (extChartAt I α).source := by
        rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
          (I := I) (M := M)]
        exact hxsource
      exact (extChartAt I α).left_inv hsource
    · exfalso
      apply hx
      exact Integration.Measure.Chart.pullbackToM_apply_of_notMem (M := M) (I := I) α w hxsource
  have h_P_closed : IsClosed P := hP_compact.isClosed
  have h_tsupp_sub_P : tsupport (Integration.Measure.Chart.pullbackToM (M := M) I α w) ⊆ P := by
    rw [tsupport]
    exact h_P_closed.closure_subset_iff.mpr h_support_sub
  exact h_tsupp_sub_P.trans hP_subset_source

lemma memW1p_chartPushedRaw_pou_mul_of_memWkpChart
    {p : ℝ≥0∞}
    {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 p u)
    (α : M) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) p
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x))
      (Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_ae := chartPushed_eq_chartPushedRaw_pou_ae
    (I := I) (M := M)
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u
  have h_chart_pushed : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 p
      (Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
      (Chart.chartTargetEuclid (I := I) (M := M) α) := hu α
  have h_chart_pushed_w1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) p
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        (Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p.mp
      h_chart_pushed
  have hopen := Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
    (d := Module.finrank ℝ E) (p := p) h_ae).mp h_chart_pushed_w1p

lemma memW1p_chartPushedRaw_pou_mul_chartNeighborhood
    {p : ℝ≥0∞}
    {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 p u)
    (α : M) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) p
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x))
      (chartNeighborhood (I := I) (M := M) α) := by
  classical
  have h_target := memW1p_chartPushedRaw_pou_mul_of_memWkpChart
    (I := I) (M := M) hu α
  set hwT : DeGiorgi.MemW1pWitness (d := Module.finrank ℝ E) p
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x))
      (Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DeGiorgi.MemW1p.someWitness h_target with hwT_def
  have hwN : DeGiorgi.MemW1pWitness (d := Module.finrank ℝ E) p
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x))
      (chartNeighborhood (I := I) (M := M) α) :=
    hwT.restrict (chartNeighborhood_isOpen (I := I) (M := M) α)
      (chartNeighborhood_subset_chartTargetEuclid (I := I) (M := M) α)
  exact hwN.memW1p

lemma memW01p_chartPushedRaw_pou_mul_chartNeighborhood
    [NeZero (Module.finrank ℝ E)]
    {p : ℝ} (hp_one : 1 < p)
    {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u)
    (α : M) :
    DeGiorgi.MemW01p (d := Module.finrank ℝ E) (ENNReal.ofReal p)
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x))
      (chartNeighborhood (I := I) (M := M) α) := by
  classical
  have h_w1p := memW1p_chartPushedRaw_pou_mul_chartNeighborhood (I := I) (M := M) hu α
  have h_support := chartPushedRaw_pou_mul_tsupport_subset_chartNeighborhood (I := I) (M := M) α u
  have h_compact := chartPushedRaw_pou_mul_hasCompactSupport (I := I) (M := M) α u
  exact DeGiorgi.memW01p_of_memW1p_of_tsupport_subset
    (chartNeighborhood_isOpen (I := I) (M := M) α) hp_one h_w1p h_compact h_support

omit [I.Boundaryless] in
lemma eLpNorm_chartPushedRaw_pou_mul_eq_chartPushed
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ≥0∞}
    (u : M → ℝ) (α : M) :
    eLpNorm (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)) =
      eLpNorm (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  let _ := g
  refine eLpNorm_congr_ae ?_
  exact (chartPushed_eq_chartPushedRaw_pou_ae (I := I) (M := M)
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u).symm

lemma eLpNorm_chartPushedRaw_pou_mul_chartNeighborhood_le
    {p : ℝ≥0∞} (u : M → ℝ) (α : M) :
    eLpNorm (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (chartNeighborhood (I := I) (M := M) α)) ≤
      eLpNorm (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x)) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  refine eLpNorm_mono_measure _ ?_
  exact MeasureTheory.Measure.restrict_mono_set _
    (chartNeighborhood_subset_chartTargetEuclid (I := I) (M := M) α)

lemma rellich_chosenWeakGrad_isWeakPartial
    [NeZero (Module.finrank ℝ E)]
    {p : ℝ} (hp_one : 1 < p)
    {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u)
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    let h_mem := memW01p_chartPushedRaw_pou_mul_chartNeighborhood
      (I := I) (M := M) hp_one hu α
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (fun x => (Classical.choose h_mem.2).weakGrad x i)
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x))
      (chartNeighborhood (I := I) (M := M) α) := by
  intro h_mem
  exact (Classical.choose h_mem.2).isWeakGrad i

lemma rellich_chosenWeakGrad_memLp
    [NeZero (Module.finrank ℝ E)]
    {p : ℝ} (hp_one : 1 < p)
    {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u)
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    let h_mem := memW01p_chartPushedRaw_pou_mul_chartNeighborhood
      (I := I) (M := M) hp_one hu α
    MemLp (fun x => (Classical.choose h_mem.2).weakGrad x i) (ENNReal.ofReal p)
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartNeighborhood (I := I) (M := M) α)) := by
  intro h_mem
  exact (Classical.choose h_mem.2).weakGrad_component_memLp i

lemma rellich_chosenWeakGrad_ae_eq_chosenWeakPartial
    [NeZero (Module.finrank ℝ E)]
    {p : ℝ} (hp_one : 1 < p)
    {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u)
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    let h_mem := memW01p_chartPushedRaw_pou_mul_chartNeighborhood
      (I := I) (M := M) hp_one hu α
    (fun x => (Classical.choose h_mem.2).weakGrad x i) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (chartNeighborhood (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        (Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  intro h_mem
  have hp_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp_one.le :
      ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have hChart_w1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) (ENNReal.ofReal p)
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        (Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have h := hu α
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p.mp h
  have hChart_w1p_chosenWeakPartial :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α))
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        (Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      hChart_w1p i
  have hChart_w1p_chosenWeakPartial_chartNeighborhood :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α))
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        (chartNeighborhood (I := I) (M := M) α) :=
    DeGiorgi.HasWeakPartialDeriv.restrict (chartNeighborhood_isOpen (I := I) (M := M) α)
      (chartNeighborhood_subset_chartTargetEuclid (I := I) (M := M) α)
      hChart_w1p_chosenWeakPartial
  have h_ae_chartNeighborhood :
      Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (chartNeighborhood (I := I) (M := M) α)]
        Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x) := by
    have h_full := chartPushed_eq_chartPushedRaw_pou_ae (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u
    have h_restrict : (volume :
        Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartNeighborhood (I := I) (M := M) α) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (Chart.chartTargetEuclid (I := I) (M := M) α) :=
      MeasureTheory.Measure.restrict_mono_set _
        (chartNeighborhood_subset_chartTargetEuclid (I := I) (M := M) α)
    exact h_full.filter_mono (MeasureTheory.ae_mono h_restrict)
  have hChart_w1p_chosenWeakPartial_raw :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α))
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x))
        (chartNeighborhood (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_congr_ae
      i h_ae_chartNeighborhood
      hChart_w1p_chosenWeakPartial_chartNeighborhood
  have hWit_isWeak := (Classical.choose h_mem.2).isWeakGrad i
  have hWit_local :=
    ((Classical.choose h_mem.2).weakGrad_component_memLp i).locallyIntegrable hp_le
  have hChosen_memLp :
      MemLp
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
      hChart_w1p i
  have hChosen_memLp_chartNeighborhood :
      MemLp
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (chartNeighborhood (I := I) (M := M) α)) :=
    hChosen_memLp.mono_measure
      (MeasureTheory.Measure.restrict_mono_set _
        (chartNeighborhood_subset_chartTargetEuclid (I := I) (M := M) α))
  have hChosen_local := hChosen_memLp_chartNeighborhood.locallyIntegrable hp_le
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq
    (chartNeighborhood_isOpen (I := I) (M := M) α) hWit_isWeak
    hChart_w1p_chosenWeakPartial_raw hWit_local hChosen_local

omit [I.Boundaryless] in
lemma eLpNorm_chartPushed_le_wkpNormChart
    {p : ℝ≥0∞}
    (u : M → ℝ) (α : M) :
    eLpNorm (Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)) ≤
      Chart.wkpNormChart (I := I) (M := M) 1 p u := by
  classical
  have hbound1 :
      eLpNorm (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u) p
          ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (Chart.chartTargetEuclid (I := I) (M := M) α)) ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α) := by
    unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
    rw [Finset.sum_range_succ]
    refine le_trans ?_ le_self_add
    rw [Finset.sum_range_one]
    have hUniq : ∀ α : Fin 0 → Fin (Module.finrank ℝ E), α = (fun i : Fin 0 => i.elim0) :=
      fun α => by funext i; exact i.elim0
    have : Unique (Fin 0 → Fin (Module.finrank ℝ E)) :=
      { default := fun i : Fin 0 => i.elim0
        uniq := fun α => (hUniq α).symm ▸ rfl }
    rw [Fintype.sum_unique
      (f := fun α' : Fin 0 → Fin (Module.finrank ℝ E) =>
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
            (d := Module.finrank ℝ E) p 0 α'
            (Chart.chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
            (Chart.chartTargetEuclid (I := I) (M := M) α)) p
          ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (Chart.chartTargetEuclid (I := I) (M := M) α)))]
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
  exact hbound1.trans (le_tsum (f := fun α =>
    Euclidean.iteratedWeakSobolevNorm 1 p
      (Chart.chartPushed (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
      (Chart.chartTargetEuclid (I := I) α)) α)

lemma eLpNorm_rellich_chosenWeakGrad_le_wkpNormChart
    [NeZero (Module.finrank ℝ E)]
    {p : ℝ} (hp_one : 1 < p)
    {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u)
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    let h_mem := memW01p_chartPushedRaw_pou_mul_chartNeighborhood
      (I := I) (M := M) hp_one hu α
    eLpNorm (fun x => (Classical.choose h_mem.2).weakGrad x i) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (chartNeighborhood (I := I) (M := M) α)) ≤
      Chart.wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u := by
  classical
  intro h_mem
  have h_ae := rellich_chosenWeakGrad_ae_eq_chosenWeakPartial
    (I := I) (M := M) hp_one hu α i
  rw [eLpNorm_congr_ae h_ae]
  have h_subset_le :
      eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
            (Chart.chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
            (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (chartNeighborhood (I := I) (M := M) α)) ≤
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
            (Chart.chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
            (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (Chart.chartTargetEuclid (I := I) (M := M) α)) :=
    eLpNorm_mono_measure _
      (MeasureTheory.Measure.restrict_mono_set _
        (chartNeighborhood_subset_chartTargetEuclid (I := I) (M := M) α))
  refine h_subset_le.trans ?_
  have h_in_wkpNorm :
      eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
            (Chart.chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
            (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (Chart.chartTargetEuclid (I := I) (M := M) α)) ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 (ENNReal.ofReal p)
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α) := by
    unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    refine le_trans ?_ le_add_self
    set f : (Fin 1 → Fin (Module.finrank ℝ E)) → ℝ≥0∞ := fun α' =>
      eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
          (d := Module.finrank ℝ E) (ENNReal.ofReal p) 1 α'
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)) with hf_def
    set α_i : Fin 1 → Fin (Module.finrank ℝ E) := fun _ => i with hα_i_def
    have h_iter_eq :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
          (d := Module.finrank ℝ E) (ENNReal.ofReal p) 1 α_i
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α) =
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α) := by
      rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_succ]
      rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
    have hf_α_i :
        f α_i =
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
              (Chart.chartPushed (I := I) (M := M)
                (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
              (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (Chart.chartTargetEuclid (I := I) (M := M) α)) := by
      change eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
            (d := Module.finrank ℝ E) (ENNReal.ofReal p) 1 α_i
            (Chart.chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
            (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (Chart.chartTargetEuclid (I := I) (M := M) α)) = _
      rw [h_iter_eq]
    rw [← hf_α_i]
    exact Finset.single_le_sum (f := f)
      (fun α' _ => zero_le) (Finset.mem_univ α_i)
  exact h_in_wkpNorm.trans (le_tsum (f := fun α =>
    Euclidean.iteratedWeakSobolevNorm 1 (ENNReal.ofReal p)
      (Chart.chartPushed (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
      (Chart.chartTargetEuclid (I := I) α)) α)

private lemma exists_chart_rellich_subseq
    [NeZero (Module.finrank ℝ E)]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp_one : 1 < p)
    {u : ℕ → M → ℝ}
    (hu_mem : ∀ n, Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) (u n))
    {R : ℝ}
    (hu_bdd : ∀ n, Chart.wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) (u n) ≤
      ENNReal.ofReal R)
    (α : M) (ψ : ℕ → ℕ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ w_α : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
        MemLp w_α (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (chartNeighborhood (I := I) (M := M) α)) ∧
        Filter.Tendsto
          (fun k => eLpNorm
              (fun y => Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
                (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
                  : C^∞⟮I, M; ℝ⟯) x * u (ψ (σ k)) x) y - w_α y)
              (ENNReal.ofReal p)
              ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
                (chartNeighborhood (I := I) (M := M) α)))
          Filter.atTop (𝓝 0) := by
  classical
  set v : ℕ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun n =>
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u (ψ n) x) with hv_def
  have hv_mem : ∀ n, DeGiorgi.MemW01p (d := Module.finrank ℝ E) (ENNReal.ofReal p)
      (v n) (chartNeighborhood (I := I) (M := M) α) := by
    intro n
    exact memW01p_chartPushedRaw_pou_mul_chartNeighborhood
      (I := I) (M := M) hp_one (hu_mem (ψ n)) α
  have hv_bdd_fun : ∀ n, eLpNorm (v n) (ENNReal.ofReal p)
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartNeighborhood (I := I) (M := M) α)) ≤ ENNReal.ofReal R := by
    intro n
    have h_step1 : eLpNorm (v n) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (chartNeighborhood (I := I) (M := M) α)) ≤
        eLpNorm (v n) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (Chart.chartTargetEuclid (I := I) (M := M) α)) := by
      rw [hv_def]
      exact eLpNorm_chartPushedRaw_pou_mul_chartNeighborhood_le
        (I := I) (M := M) (u := u (ψ n)) α
    have h_step2 : eLpNorm (v n) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)) =
        eLpNorm (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u (ψ n)))
          (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (Chart.chartTargetEuclid (I := I) (M := M) α)) := by
      rw [hv_def]
      exact eLpNorm_chartPushedRaw_pou_mul_eq_chartPushed
        (I := I) (M := M) g (u (ψ n)) α
    rw [h_step2] at h_step1
    refine h_step1.trans ?_
    exact (eLpNorm_chartPushed_le_wkpNormChart
      (I := I) (M := M) (u (ψ n)) α).trans
      (hu_bdd (ψ n))
  have hv_bdd_grad : ∀ n,
      ∑ i : Fin (Module.finrank ℝ E),
        eLpNorm (fun x => (Classical.choose (hv_mem n).2).weakGrad x i)
          (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (chartNeighborhood (I := I) (M := M) α)) ≤ ENNReal.ofReal R := by
    intro n
    refine le_trans ?_ (hu_bdd (ψ n))
    have h_term_bound : ∀ i : Fin (Module.finrank ℝ E),
        eLpNorm (fun x => (Classical.choose (hv_mem n).2).weakGrad x i)
            (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (chartNeighborhood (I := I) (M := M) α)) ≤
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
              (Chart.chartPushed (I := I) (M := M)
                (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u (ψ n)))
              (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (Chart.chartTargetEuclid (I := I) (M := M) α)) := by
      intro i
      have h_ae := rellich_chosenWeakGrad_ae_eq_chosenWeakPartial
        (I := I) (M := M) hp_one (hu_mem (ψ n)) α i
      rw [eLpNorm_congr_ae h_ae]
      exact eLpNorm_mono_measure _
        (MeasureTheory.Measure.restrict_mono_set _
          (chartNeighborhood_subset_chartTargetEuclid (I := I) (M := M) α))
    refine le_trans (Finset.sum_le_sum (fun i _ => h_term_bound i)) ?_
    have h_grad_sum_le_wkpNorm :
        ∑ i : Fin (Module.finrank ℝ E),
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
              (Chart.chartPushed (I := I) (M := M)
                (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u (ψ n)))
              (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (Chart.chartTargetEuclid (I := I) (M := M) α)) ≤
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 (ENNReal.ofReal p)
            (Chart.chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u (ψ n)))
            (Chart.chartTargetEuclid (I := I) (M := M) α) := by
      unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      refine le_trans ?_ le_add_self
      let hEquiv : (Fin 1 → Fin (Module.finrank ℝ E)) ≃ Fin (Module.finrank ℝ E) := {
        toFun := fun f => f 0
        invFun := fun i _ => i
        left_inv := by
          intro f
          funext k
          fin_cases k
          rfl
        right_inv := fun i => rfl }
      have hEquiv_app : ∀ f : Fin 1 → Fin (Module.finrank ℝ E), hEquiv f = f 0 := fun _ => rfl
      have h_sum_eq :
          ∑ α' : Fin 1 → Fin (Module.finrank ℝ E),
            eLpNorm
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
                (d := Module.finrank ℝ E) (ENNReal.ofReal p) 1 α'
                (Chart.chartPushed (I := I) (M := M)
                  (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u (ψ n)))
                (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
              ((volume :
                Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
                (Chart.chartTargetEuclid (I := I) (M := M) α)) =
          ∑ i : Fin (Module.finrank ℝ E),
            eLpNorm
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) (ENNReal.ofReal p) i
                (Chart.chartPushed (I := I) (M := M)
                  (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u (ψ n)))
                (Chart.chartTargetEuclid (I := I) (M := M) α)) (ENNReal.ofReal p)
              ((volume :
                Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
                (Chart.chartTargetEuclid (I := I) (M := M) α)) := by
        apply Finset.sum_bijective hEquiv (Equiv.bijective hEquiv)
        · intro a; simp
        · intro α' _
          have h_iter :
              DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
                (d := Module.finrank ℝ E) (ENNReal.ofReal p) 1 α'
                (Chart.chartPushed (I := I) (M := M)
                  (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u (ψ n)))
                (Chart.chartTargetEuclid (I := I) (M := M) α) =
              DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) (ENNReal.ofReal p) (α' 0)
                (Chart.chartPushed (I := I) (M := M)
                  (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u (ψ n)))
                (Chart.chartTargetEuclid (I := I) (M := M) α) := by
            rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_succ]
            rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
          rw [h_iter, hEquiv_app α']
      rw [← h_sum_eq]
    refine h_grad_sum_le_wkpNorm.trans ?_
    exact le_tsum (f := fun α =>
      Euclidean.iteratedWeakSobolevNorm 1 (ENNReal.ofReal p)
        (Chart.chartPushed (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u (ψ n)))
        (Chart.chartTargetEuclid (I := I) α)) α
  have h_neighborhood_open := chartNeighborhood_isOpen (I := I) (M := M) α
  have h_neighborhood_bdd := chartNeighborhood_isBounded (I := I) (M := M) α
  have hp_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp_one.le :
      ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases DifferentialGeometry.Analysis.Sobolev.rellich_kondrachov_W01p_seq
    (d := Module.finrank ℝ E) h_neighborhood_open h_neighborhood_bdd hp_le hp_top hv_mem
    hv_bdd_fun hv_bdd_grad with ⟨σ, hσ_mono, w_α, hw_α_memLp, h_tendsto⟩
  exact ⟨σ, hσ_mono, w_α, hw_α_memLp, h_tendsto⟩

omit [I.Boundaryless] in
lemma pullbackToM_chartCompact_indicator_tsupport_subset_chart_source
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    tsupport (Integration.Measure.Chart.pullbackToM (M := M) I α
        ((chartCompact (I := I) (M := M) α).indicator w)) ⊆
      (chartAt H α).source := by
  classical
  have h_support_indic : Function.support
      ((chartCompact (I := I) (M := M) α).indicator w) ⊆
      chartCompact (I := I) (M := M) α := by
    intro y hy
    by_contra hcontra
    apply hy
    exact Set.indicator_of_notMem hcontra _
  have h_chartCompact_closed : IsClosed (chartCompact (I := I) (M := M) α) :=
    (chartCompact_isCompact (I := I) (M := M) α).isClosed
  have h_tsupp_indic : tsupport
      ((chartCompact (I := I) (M := M) α).indicator w) ⊆
      chartCompact (I := I) (M := M) α := by
    rw [tsupport]
    exact h_chartCompact_closed.closure_subset_iff.mpr h_support_indic
  exact pullbackToM_tsupport_subset_of_support_in_chartCompact
    (I := I) (M := M) α _ h_tsupp_indic

omit [I.Boundaryless] in
lemma chartPushedRaw_pullbackToM_chartCompact_indicator
    (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (Integration.Measure.Chart.pullbackToM (M := M) I α
        ((chartCompact (I := I) (M := M) α).indicator w)) =
      (chartCompact (I := I) (M := M) α).indicator w := by
  classical
  funext y
  rw [chartPushedRaw_pullbackToM_apply (I := I) (M := M) α _ y]
  by_cases hy : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    rw [Set.indicator_of_notMem]
    intro hy_compact
    exact hy (chartCompact_subset_chartTargetEuclid (I := I) (M := M) α hy_compact)

private lemma exists_diagonal_chart_extraction
    [NeZero (Module.finrank ℝ E)]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp_one : 1 < p)
    {u : ℕ → M → ℝ}
    (hu_mem : ∀ n, Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) (u n))
    {R : ℝ}
    (hu_bdd : ∀ n, Chart.wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) (u n) ≤
      ENNReal.ofReal R)
    (S : Finset M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ α ∈ S, ∃ w_α : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
        MemLp w_α (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (chartNeighborhood (I := I) (M := M) α)) ∧
        Filter.Tendsto
          (fun k => eLpNorm
              (fun y => Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
                (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
                  : C^∞⟮I, M; ℝ⟯) x * u (φ k) x) y - w_α y)
              (ENNReal.ofReal p)
              ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
                (chartNeighborhood (I := I) (M := M) α)))
          Filter.atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨id, strictMono_id, fun α hα => ?_⟩
      exact absurd hα (Finset.notMem_empty α)
  | insert a S' ha_notin ih =>
      rcases ih with ⟨φ_S', hφ_S'_mono, hP_S'⟩
      rcases exists_chart_rellich_subseq (I := I) (M := M) g hp_one
        hu_mem hu_bdd a φ_S' with
        ⟨σ_a, hσ_a_mono, w_a, hw_a_memLp, h_tendsto_a⟩
      refine ⟨φ_S' ∘ σ_a, hφ_S'_mono.comp hσ_a_mono, ?_⟩
      intro α hα
      rcases Finset.mem_insert.mp hα with rfl | hα_S'
      · refine ⟨w_a, hw_a_memLp, ?_⟩
        exact h_tendsto_a
      · rcases hP_S' α hα_S' with ⟨w_α, hw_α_memLp, h_tendsto_α⟩
        refine ⟨w_α, hw_α_memLp, ?_⟩
        exact h_tendsto_α.comp (Filter.tendsto_atTop_atTop_of_monotone hσ_a_mono.monotone
          (fun n => ⟨n, hσ_a_mono.id_le n⟩))

end Chart


end DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich

noncomputable section

namespace DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich


namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance _root_.DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [I.Boundaryless] in
lemma chartAtlasPOU_measurable (α : M) :
    Measurable
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
  ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
    : C^∞⟮I, M; ℝ⟯).contMDiff.continuous).measurable

omit [I.Boundaryless] in
lemma pou_mul_measurable (α : M) {u : M → ℝ} (hu : Measurable u) :
    Measurable (fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x) :=
  (chartAtlasPOU_measurable (I := I) (M := M) α).mul hu

omit [I.Boundaryless] in
lemma pou_mul_sub_measurable (α : M) {u v : M → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x : M =>
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) -
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * v x)) :=
  ((chartAtlasPOU_measurable (I := I) (M := M) α).mul hu).sub
    ((chartAtlasPOU_measurable (I := I) (M := M) α).mul hv)

omit [I.Boundaryless] in
lemma tsupport_pou_mul_subset_tsupport_pou
    (α : M) (u : M → ℝ) :
    tsupport (fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x) ⊆
      tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
  have h_eq : (fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x) =
      (fun x : M =>
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x • u x) := by
    funext x; rfl
  rw [h_eq]
  exact tsupport_smul_subset_left _ _

omit [I.Boundaryless] in
lemma tsupport_pou_mul_sub_subset_tsupport_pou
    (α : M) (u v : M → ℝ) :
    tsupport (fun x : M =>
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) -
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * v x)) ⊆
      tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
  classical
  have h_support : Function.support (fun x : M =>
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) -
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * v x)) ⊆
      Function.support (fun x : M =>
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x) ∪
        Function.support (fun x : M =>
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * v x) := by
    intro x hx
    by_contra hcontra
    apply hx
    rw [Set.mem_union, not_or] at hcontra
    obtain ⟨hu_zero, hv_zero⟩ := hcontra
    have hu_eq :
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x = 0 :=
      Function.notMem_support.mp hu_zero
    have hv_eq :
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * v x = 0 :=
      Function.notMem_support.mp hv_zero
    change ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x) -
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * v x) = 0
    rw [hu_eq, hv_eq, sub_zero]
  have h_tsupp_closed : IsClosed
      (tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ)) := isClosed_tsupport _
  rw [tsupport]
  refine h_tsupp_closed.closure_subset_iff.mpr ?_
  intro x hx
  rcases h_support hx with hu_support | hv_support
  · exact tsupport_pou_mul_subset_tsupport_pou (I := I) (M := M) α u
      (subset_tsupport _ hu_support)
  · exact tsupport_pou_mul_subset_tsupport_pou (I := I) (M := M) α v
      (subset_tsupport _ hv_support)

omit [I.Boundaryless] in
private lemma tsupport_pou_mul_subset_chart_source
    (α : M) (u : M → ℝ) :
    tsupport (fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x) ⊆ (chartAt H α).source :=
  (tsupport_pou_mul_subset_tsupport_pou (I := I) (M := M) α u).trans
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate
      (I := I) (M := M) α)

omit [I.Boundaryless] in
private lemma tsupport_pou_mul_sub_subset_chart_source
    (α : M) (u v : M → ℝ) :
    tsupport (fun x : M =>
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) -
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * v x)) ⊆ (chartAt H α).source :=
  (tsupport_pou_mul_sub_subset_tsupport_pou (I := I) (M := M) α u v).trans
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate
      (I := I) (M := M) α)

private noncomputable def kPouCompact (α : M) : Set E :=
  (extChartAt I α) ''
    (tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ))

omit [I.Boundaryless] in
private lemma kPouCompact_isCompact (α : M) :
    IsCompact (kPouCompact (I := I) (M := M) α) :=
  (isCompact_extChartAt_image_tsupport_chartAtlasPOU_and_subset_target (I := I) (M := M) α).1

omit [I.Boundaryless] in
private lemma kPouCompact_subset_target (α : M) :
    kPouCompact (I := I) (M := M) α ⊆ (extChartAt I α).target :=
  (isCompact_extChartAt_image_tsupport_chartAtlasPOU_and_subset_target (I := I) (M := M) α).2

omit [I.Boundaryless] in
private lemma kPouCompact_nonempty_of_pouNonempty
    {α : M}
    (hα_support : (Function.support
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty) :
    (kPouCompact (I := I) (M := M) α).Nonempty := by
  obtain ⟨x, hx⟩ := hα_support
  exact ⟨_, x, subset_tsupport _ hx, rfl⟩

omit [I.Boundaryless] in
private lemma image_extChartAt_tsupport_pou_mul_subset_kPouCompact
    (α : M) (u : M → ℝ) :
    (extChartAt I α) '' (tsupport (fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x)) ⊆ kPouCompact (I := I) (M := M) α := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, tsupport_pou_mul_subset_tsupport_pou (I := I) (M := M) α u hx, rfl⟩

omit [I.Boundaryless] in
private lemma image_extChartAt_tsupport_pou_mul_sub_subset_kPouCompact
    (α : M) (u v : M → ℝ) :
    (extChartAt I α) '' (tsupport (fun x : M =>
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) -
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * v x))) ⊆ kPouCompact (I := I) (M := M) α := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, tsupport_pou_mul_sub_subset_tsupport_pou
    (I := I) (M := M) α u v hx, rfl⟩

omit [I.Boundaryless] in
private lemma chartPushedRaw_pou_mul_sub_eq_zero_off_chartCompact
    (α : M) (u v : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ chartCompact (I := I) (M := M) α) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (fun x : M =>
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x) -
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * v x)) y = 0 := by
  classical
  have h_eq := chartPushedRaw_sub (I := I) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * u x)
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) x * v x)
  have h_app : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M =>
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * u x) -
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * v x)) y =
      Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) y -
      Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * v x) y := congrFun h_eq y
  rw [h_app]
  rw [chartPushedRaw_pou_mul_eq_zero_off_chartCompact
    (I := I) (M := M) α u hy]
  rw [chartPushedRaw_pou_mul_eq_zero_off_chartCompact
    (I := I) (M := M) α v hy]
  ring

omit [I.Boundaryless] in
private lemma tsupport_chartPushedRaw_pou_mul_sub_subset_chartCompact
    (α : M) (u v : M → ℝ) :
    tsupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (fun x : M =>
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x) -
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * v x))) ⊆ chartCompact (I := I) (M := M) α := by
  classical
  have h_support_sub : Function.support
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M =>
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * u x) -
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * v x))) ⊆ chartCompact (I := I) (M := M) α := by
    intro y hy
    by_contra hcontra
    apply hy
    exact chartPushedRaw_pou_mul_sub_eq_zero_off_chartCompact
      (I := I) (M := M) α u v hcontra
  have h_chartCompact_closed : IsClosed (chartCompact (I := I) (M := M) α) :=
    (chartCompact_isCompact (I := I) (M := M) α).isClosed
  rw [tsupport]
  exact h_chartCompact_closed.closure_subset_iff.mpr h_support_sub

lemma memLp_pou_mul_riemannianMeasure
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp_one : 1 < p)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u)
    (α : M) :
    MemLp (fun x : M =>
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x) (ENNReal.ofReal p)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianMeasure (I := I) g
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M)) := by
  classical
  have hp_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp_one.le :
      ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_raw_w1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) (ENNReal.ofReal p)
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (fun x : M =>
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * u x))
        (Chart.chartTargetEuclid (I := I) (M := M) α) :=
    memW1p_chartPushedRaw_pou_mul_of_memWkpChart (I := I) (M := M) hu α
  have h_raw_memLp :
      MemLp (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (fun x : M =>
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * u x)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ
            (Fin (Module.finrank ℝ E)))).restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)) := h_raw_w1p.1
  by_cases hPouNE : (Function.support
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty
  · have hK_compact := kPouCompact_isCompact (I := I) (M := M) α
    have hK_sub := kPouCompact_subset_target (I := I) (M := M) α
    have hK_ne := kPouCompact_nonempty_of_pouNonempty (I := I) (M := M) hPouNE
    obtain ⟨C_K, _hC_K_pos, hC_K_bnd⟩ :=
      Integration.Measure.Chart.eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform
        (I := I) (M := M) g α hK_compact hK_ne hK_sub hp_le hp_top
    have h_bnd := hC_K_bnd
      (pou_mul_measurable (I := I) (M := M) α hu_meas)
      (tsupport_pou_mul_subset_chart_source (I := I) (M := M) α u)
      (image_extChartAt_tsupport_pou_mul_subset_kPouCompact (I := I) (M := M) α u)
    refine lt_of_le_of_lt h_bnd ?_
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact h_raw_memLp.eLpNorm_lt_top
  · have hρ_zero : ∀ x : M,
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0 := by
      intro x
      rw [Set.not_nonempty_iff_eq_empty] at hPouNE
      have : x ∉ Function.support
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
        rw [hPouNE]; exact Set.notMem_empty x
      exact Function.notMem_support.mp this
    have h_zero_fn :
        (fun x : M =>
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x) = (fun _ => (0 : ℝ)) := by
      funext x
      rw [hρ_zero x, zero_mul]
    rw [h_zero_fn]
    exact MemLp.zero

private lemma memLp_riemannianMeasure_of_memWkpChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp_one : 1 < p)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u) :
    MemLp u (ENNReal.ofReal p)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianMeasure (I := I) g
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M)) := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)
    with hS_def
  have h_sum : u =
      fun x : M => ∑ α ∈ S,
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x := by
    funext x
    rw [← Finset.sum_mul]
    rw [Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x]
    rw [one_mul]
  rw [h_sum]
  exact memLp_finsetSum S
    (fun α _ => memLp_pou_mul_riemannianMeasure (I := I) (M := M) g hp_one hu_meas hu α)

end Chart


end DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich

module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Compactness.Lindelof
public import DifferentialGeometry.Geometry.Geodesic.Naturality.OpenSubtype
public import DifferentialGeometry.Geometry.Metric.Coordinates.OpenChartTimeJets
public import DifferentialGeometry.Geometry.Metric.Coordinates.OpenRestriction
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Metric.Measure.ChartSource

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle Manifold Set MeasureTheory TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open scoped Manifold ContDiff ENNReal _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance openRestrictionVolumeModelMeasurable : MeasurableSpace E := borel E
private local instance openRestrictionVolumeModelBorel : BorelSpace E := ⟨rfl⟩

attribute [local instance] openRestrictionVolumeMeasurable openRestrictionVolumeSubtypeMeasurable

private local instance openRestrictionVolumeBorel : BorelSpace M := ⟨rfl⟩
private local instance openRestrictionVolumeSubtypeBorel (U : Opens M) :
    BorelSpace U := ⟨rfl⟩

theorem riemannianVolumeMeasure_apply_eq_chart_of_subset_source
    (g : SmoothRiemannianMetric I M) (a : M)
    {A : Set M} (hA : A ⊆ (chartAt H a).source) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g A = chartLocalMeasure (I := I) g a A := by
  calc
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g A =
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict (chartAt H a).source A :=
      (Measure.restrict_eq_self _ hA).symm
    _ = (chartLocalMeasure (I := I) g a).restrict (chartAt H a).source A :=
      congrArg (fun mu : Measure M => mu A)
        (DifferentialGeometry.Geometry.Metric.riemannianVolumeMeasure_restrict_chartSource g a)
    _ = chartLocalMeasure (I := I) g a A := Measure.restrict_eq_self _ hA

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem extChartAt_subtype_symm_eq
    (U : Opens M) (a : U) {y : E} (hy : y ∈ (extChartAt I a).target) :
    (((extChartAt I a).symm y : U) : M) = (extChartAt I (a : M)).symm y := by
  have hxU : (extChartAt I a).symm y ∈ (chartAt H a).source := by
    rw [← extChartAt_source (I := I) a]
    exact (extChartAt I a).map_target hy
  have hxM : (((extChartAt I a).symm y : U) : M) ∈
      (extChartAt I (a : M)).source := by
    let _ : Nonempty U := ⟨a⟩
    rw [extChartAt_source]
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hxU
    exact hxU
  have hforward :
      (extChartAt I (a : M)) (((extChartAt I a).symm y : U) : M) = y :=
    (extChartAt I a).right_inv hy
  calc
    (((extChartAt I a).symm y : U) : M) =
        (extChartAt I (a : M)).symm
          ((extChartAt I (a : M)) (((extChartAt I a).symm y : U) : M)) :=
      ((extChartAt I (a : M)).left_inv hxM).symm
    _ = (extChartAt I (a : M)).symm y := congrArg _ hforward

omit [SigmaCompactSpace M] in
private theorem openRestrictionVolume_chart_density
    (g : SmoothRiemannianMetric I M) (U : Opens M) (a x : U)
    (hx : x ∈ (chartAt H a).source) :
    chartDensity (I := I) (g.restrictOpen U) a x =
      chartDensity (I := I) g (a : M) (x : M) := by
  have hGram :
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (I := I) (g.restrictOpen U) a x =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (I := I) g (a : M) (x : M) := by
    let _ : Nonempty U := ⟨a⟩
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hx
    ext i j
    exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_restrictOpen g U a x
      hx i j
  unfold chartDensity
  rw [hGram]

omit [SigmaCompactSpace M] in
private theorem openRestrictionVolume_chart_apply
    (g : SmoothRiemannianMetric I M) (U : Opens M) (a : U)
    {A : Set U} (hA : MeasurableSet A) (hsource : A ⊆ (chartAt H a).source) :
    chartLocalMeasure (I := I) (g.restrictOpen U) a A =
      chartLocalMeasure (I := I) g (a : M) ((Subtype.val : U → M) '' A) := by
  classical
  have hval : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpenEmbedding'.measurableEmbedding
  have himage : MeasurableSet ((Subtype.val : U → M) '' A) :=
    hval.measurableSet_image' hA
  have hleft : chartLocalMeasure (I := I) (g.restrictOpen U) a A =
      ∫⁻ y in (extChartAt I a).target,
        ENNReal.ofReal (chartDensity (I := I) (g.restrictOpen U) a
          ((extChartAt I a).symm y)) *
          A.indicator (1 : U → ℝ≥0∞) ((extChartAt I a).symm y)
        ∂modelHaar (E := E) := by
    rw [← lintegral_indicator_one hA]
    exact Analysis.Integration.Measure.Riemannian.chartLocalMeasure_lintegral (g.restrictOpen U) a (measurable_const.indicator hA)
  have hright :
      chartLocalMeasure (I := I) g (a : M) ((Subtype.val : U → M) '' A) =
      ∫⁻ y in (extChartAt I (a : M)).target,
        ENNReal.ofReal (chartDensity (I := I) g (a : M)
          ((extChartAt I (a : M)).symm y)) *
          ((Subtype.val : U → M) '' A).indicator (1 : M → ℝ≥0∞)
            ((extChartAt I (a : M)).symm y)
        ∂modelHaar (E := E) := by
    rw [← lintegral_indicator_one himage]
    exact Analysis.Integration.Measure.Riemannian.chartLocalMeasure_lintegral g (a : M) (measurable_const.indicator himage)
  rw [hleft, hright]
  have hTU : MeasurableSet (extChartAt I a).target :=
    Analysis.Integration.Measure.Riemannian.measurableSet_extChartAt_target a
  have hTM : MeasurableSet (extChartAt I (a : M)).target :=
    Analysis.Integration.Measure.Riemannian.measurableSet_extChartAt_target (a : M)
  have hsub := Coordinates.extChartAt_opens_target_subset (I := I) U a
  have hextend (f : E → ℝ≥0∞) :
      ∫⁻ y in (extChartAt I a).target, f y ∂modelHaar (E := E) =
        ∫⁻ y in (extChartAt I (a : M)).target,
          (extChartAt I a).target.indicator f y ∂modelHaar (E := E) := by
    rw [setLIntegral_indicator hTU, Set.inter_eq_left.mpr hsub]
  rw [hextend]
  apply setLIntegral_congr_fun hTM
  intro y hy
  dsimp only
  by_cases hyU : y ∈ (extChartAt I a).target
  · rw [Set.indicator_of_mem hyU]
    have hxU : (extChartAt I a).symm y ∈ (chartAt H a).source := by
      rw [← extChartAt_source (I := I) a]
      exact (extChartAt I a).map_target hyU
    have hsymm := extChartAt_subtype_symm_eq (I := I) U a hyU
    rw [openRestrictionVolume_chart_density g U a _ hxU, ← hsymm]
    have hmem : (((extChartAt I a).symm y : U) : M) ∈
        (Subtype.val : U → M) '' A ↔ (extChartAt I a).symm y ∈ A := by
      constructor
      · rintro ⟨z, hz, hzx⟩
        exact (Subtype.val_injective hzx) ▸ hz
      · intro hx
        exact ⟨_, hx, rfl⟩
    by_cases hx : (extChartAt I a).symm y ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]
  · rw [Set.indicator_of_notMem hyU]
    have hnot : (extChartAt I (a : M)).symm y ∉ (Subtype.val : U → M) '' A := by
      rintro ⟨x, hx, hxy⟩
      have hxsource : x ∈ (extChartAt I a).source := by
        rw [extChartAt_source]
        exact hsource hx
      have hforward : (extChartAt I a) x = y := by
        change (extChartAt I (a : M)) (x : M) = y
        rw [hxy]
        exact (extChartAt I (a : M)).right_inv hy
      exact hyU (hforward ▸ (extChartAt I a).map_source hxsource)
    rw [Set.indicator_of_notMem hnot, mul_zero]

theorem riemannianVolumeMeasure_restrictOpen_eq_comap
    (g : SmoothRiemannianMetric I M) (U : Opens M) [SigmaCompactSpace U] :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U) =
      Measure.comap (Subtype.val : U → M) (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hval : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpenEmbedding'.measurableEmbedding
  obtain ⟨S, hScount, hScover⟩ :=
    isLindelof_univ.elim_countable_subcover (fun a : U => (chartAt H a).source)
      (fun a => (chartAt H a).open_source) (by rw [iUnion_source_chartAt])
  apply Measure.ext_of_biUnion_eq_univ hScount (Set.eq_univ_of_univ_subset hScover)
  intro a _ha
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hval.comap_apply]
  have hB : MeasurableSet (A ∩ (chartAt H a).source) :=
    hA.inter (chartAt H a).open_source.measurableSet
  have hsource : A ∩ (chartAt H a).source ⊆ (chartAt H a).source := inter_subset_right
  have hsourceM : (Subtype.val : U → M) '' (A ∩ (chartAt H a).source) ⊆
      (chartAt H (a : M)).source := by
    rintro _ ⟨x, hx, rfl⟩
    let _ : Nonempty U := ⟨a⟩
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hx
    exact hx.2
  calc
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U) (A ∩ (chartAt H a).source) =
        chartLocalMeasure (I := I) (g.restrictOpen U) a (A ∩ (chartAt H a).source) :=
      riemannianVolumeMeasure_apply_eq_chart_of_subset_source (g.restrictOpen U) a hsource
    _ = chartLocalMeasure (I := I) g (a : M)
        ((Subtype.val : U → M) '' (A ∩ (chartAt H a).source)) :=
      openRestrictionVolume_chart_apply g U a hB hsource
    _ = Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
        ((Subtype.val : U → M) '' (A ∩ (chartAt H a).source)) :=
      (riemannianVolumeMeasure_apply_eq_chart_of_subset_source g (a : M) hsourceM).symm

theorem riemannianVolumeMeasure_restrictOpen_apply
    (g : SmoothRiemannianMetric I M) (U : Opens M) [SigmaCompactSpace U]
    (A : Set U) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U) A =
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g ((Subtype.val : U → M) '' A) := by
  rw [riemannianVolumeMeasure_restrictOpen_eq_comap]
  exact U.isOpenEmbedding'.measurableEmbedding.comap_apply _ A

theorem map_riemannianVolumeMeasure_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : Opens M) [SigmaCompactSpace U] :
    Measure.map (Subtype.val : U → M)
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U)) =
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict (U : Set M) := by
  rw [riemannianVolumeMeasure_restrictOpen_eq_comap,
    U.isOpenEmbedding'.measurableEmbedding.map_comap, Subtype.range_coe]

end DifferentialGeometry.Geometry.Metric

end

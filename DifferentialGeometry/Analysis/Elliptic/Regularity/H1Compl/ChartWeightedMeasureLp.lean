module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.WithDensity
public import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance instMeasurableSpaceToLpChartBridge : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartAtlasPOU_continuous (α : M) :
    Continuous fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
  (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff.continuous

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartAtlasPOU_measurable (α : M) :
    Measurable fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
  (chartAtlasPOU_continuous (I := I) (M := M) α).measurable

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma enorm_pou_mul_le (α : M) (u : M → ℝ) (x : M) :
    ‖(chartAtlasPOU I M α : M → ℝ) x * u x‖ₑ ≤ ‖u x‖ₑ := by
  have h_nn : (0 : ℝ) ≤ (chartAtlasPOU I M α : M → ℝ) x :=
    (chartAtlasPOU I M).nonneg α x
  have h_le : (chartAtlasPOU I M α : M → ℝ) x ≤ 1 :=
    (chartAtlasPOU I M).le_one α x
  have h_abs : |(chartAtlasPOU I M α : M → ℝ) x| ≤ 1 := by
    rw [abs_of_nonneg h_nn]; exact h_le
  have habsmul : |(chartAtlasPOU I M α : M → ℝ) x * u x| ≤ |u x| := by
    rw [abs_mul]
    have h_abs_u_nn : 0 ≤ |u x| := abs_nonneg _
    calc |(chartAtlasPOU I M α : M → ℝ) x| * |u x|
        ≤ 1 * |u x| := by gcongr
      _ = |u x| := one_mul _
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal habsmul

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tsupport_pou_mul_subset_chartSource (α : M) (u : M → ℝ) :
    tsupport (fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) ⊆
      (chartAt H α).source := by
  classical
  have h_support_sub : Function.support
      (fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) ⊆
        Function.support fun x : M => (chartAtlasPOU I M α : M → ℝ) x := by
    intro x hx
    simp only [Function.mem_support] at hx
    by_contra hρ_zero
    apply hx
    simp only [Function.mem_support, not_not] at hρ_zero
    rw [hρ_zero]; ring
  have h_tsupp_sub : tsupport (fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) ⊆
      tsupport fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
    closure_mono h_support_sub
  exact h_tsupp_sub.trans
    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) α)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tsupport_pou_mul_subset_tsupport_pou (α : M) (u : M → ℝ) :
    tsupport (fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) ⊆
      tsupport fun x : M => (chartAtlasPOU I M α : M → ℝ) x := by
  classical
  have h_support_sub : Function.support
      (fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) ⊆
        Function.support fun x : M => (chartAtlasPOU I M α : M → ℝ) x := by
    intro x hx
    simp only [Function.mem_support] at hx
    by_contra hρ_zero
    apply hx
    simp only [Function.mem_support, not_not] at hρ_zero
    rw [hρ_zero]; ring
  exact closure_mono h_support_sub

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPushed_eq_chartPushedRaw_on_chartTarget
    (α : M) (u : M → ℝ) {y : EuclN}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u y =
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α
        (fun x : M =>
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ) x * u x) y := by
  classical
  unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
  rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_mem
    (I := I) (M := M) α (fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) hy]

private def kαCompact (α : M) : Set EuclN :=
  (toEuclidean : E ≃L[ℝ] EuclN) ''
    ((extChartAt I α) '' (tsupport fun x : M => (chartAtlasPOU I M α : M → ℝ) x))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma kαCompact_isCompact (α : M) :
    IsCompact (kαCompact (I := I) (M := M) α) := by
  classical
  unfold kαCompact
  have h_tsupp_compact : IsCompact (tsupport
      fun x : M => (chartAtlasPOU I M α : M → ℝ) x) :=
    isClosed_tsupport _ |>.isCompact
  have h_tsupp_sub_source : tsupport (fun x : M => (chartAtlasPOU I M α : M → ℝ) x) ⊆
      (chartAt H α).source :=
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) α
  have h_ext_cont : ContinuousOn (extChartAt I α)
      (tsupport fun x : M => (chartAtlasPOU I M α : M → ℝ) x) := by
    have h_source_eq : (chartAt H α).source = (extChartAt I α).source :=
      (DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
        (I := I) (M := M) α).symm
    refine (continuousOn_extChartAt (I := I) α).mono ?_
    rw [← h_source_eq]; exact h_tsupp_sub_source
  have h_ext_image_compact : IsCompact ((extChartAt I α) '' (tsupport
      fun x : M => (chartAtlasPOU I M α : M → ℝ) x)) :=
    h_tsupp_compact.image_of_continuousOn h_ext_cont
  exact h_ext_image_compact.image (toEuclidean (E := E)).continuous

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma kαCompact_subset_chartTargetEuclid (α : M) :
    kαCompact (I := I) (M := M) α ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := by
  classical
  intro y hy
  rcases hy with ⟨z, hz, hzy⟩
  rcases hz with ⟨x, hx, hxz⟩
  have h_tsupp_sub_source : tsupport (fun x : M => (chartAtlasPOU I M α : M → ℝ) x) ⊆
      (chartAt H α).source :=
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) α
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
      (I := I) (M := M)]
    exact h_tsupp_sub_source hx
  have hz_target : z ∈ (extChartAt I α).target := by
    rw [← hxz]; exact (extChartAt I α).map_source hxsrc
  refine ⟨z, hz_target, hzy⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPushedRaw_pou_mul_support_subset_kα
    (α : M) (u : M → ℝ) :
    Function.support (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α
        fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) ⊆
      kαCompact (I := I) (M := M) α := by
  classical
  intro y hy
  have hy_ne : DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α
      (fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) y ≠ 0 := hy
  by_cases hy_in : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α
  · have h_apply :=
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_mem
        (I := I) (M := M) α (fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) hy_in
    rw [h_apply] at hy_ne
    have hρα_ne : (chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ≠ 0 := by
      intro h_ρ_zero
      apply hy_ne
      rw [h_ρ_zero]; ring
    have hp_in_support_ρα : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
        Function.support (fun x : M => (chartAtlasPOU I M α : M → ℝ) x) := hρα_ne
    have hp_in_tsupp : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
        tsupport fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
      subset_tsupport _ hp_in_support_ρα
    rcases hy_in with ⟨z, hz_target, hzy⟩
    have hyz_symm : (toEuclidean (E := E)).symm y = z := by
      rw [← hzy]; exact (toEuclidean (E := E)).symm_apply_apply z
    have hext_right : (extChartAt I α) ((extChartAt I α).symm z) = z :=
      (extChartAt I α).right_inv hz_target
    refine ⟨z, ⟨(extChartAt I α).symm z, ?_, hext_right⟩, hzy⟩
    rwa [hyz_symm] at hp_in_tsupp
  · exfalso
    apply hy_ne
    exact DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α (fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) hy_in

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPushedRaw_pou_mul_tsupport_subset_kα
    (α : M) (u : M → ℝ) :
    tsupport (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α
        fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x) ⊆
      kαCompact (I := I) (M := M) α := by
  refine closure_minimal (chartPushedRaw_pou_mul_support_subset_kα
    (I := I) (M := M) α u) ?_
  exact (kαCompact_isCompact (I := I) (M := M) α).isClosed

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma exists_density_sup_on_kα
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ M_sup : ℝ, 0 < M_sup ∧
      ∀ y ∈ kαCompact (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y ≤ M_sup := by
  classical
  by_cases hKne : (kαCompact (I := I) (M := M) α).Nonempty
  · have hK_compact : IsCompact (kαCompact (I := I) (M := M) α) :=
      kαCompact_isCompact (I := I) (M := M) α
    have hK_in : kαCompact (I := I) (M := M) α ⊆
        DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
      kαCompact_subset_chartTargetEuclid (I := I) (M := M) α
    have h_dens_contOn : ContinuousOn (densityOnEuclid (I := I) g α)
        (kαCompact (I := I) (M := M) α) :=
      (ChartBilinear.densityOnEuclid_continuousOn (I := I) g α).mono hK_in
    obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
      hK_compact.exists_isMaxOn hKne h_dens_contOn
    have h_pos : 0 < densityOnEuclid (I := I) g α y₀ :=
      densityOnEuclid_pos (I := I) g α (hK_in hy₀_mem)
    refine ⟨densityOnEuclid (I := I) g α y₀, h_pos, fun y hy => hy₀_max hy⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy
    rw [Set.not_nonempty_iff_eq_empty] at hKne
    rw [hKne] at hy
    exact absurd hy (Set.notMem_empty y)

omit [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_chartPulledWeighted_le_density_volume_on_kα
    (g : SmoothRiemannianMetric I M) (α : M)
    (M_sup : ℝ) (hM_sup_pos : 0 < M_sup)
    (hM_sup_bd : ∀ y ∈ kαCompact (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y ≤ M_sup)
    {f : EuclN → ℝ} (hf_meas : Measurable f)
    (hf_support : tsupport f ⊆ kαCompact (I := I) (M := M) α)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm f p
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) ≤
      ENNReal.ofReal (M_sup ^ (1 / p.toReal)) *
        eLpNorm f p
          ((volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M)
              α)) := by
  classical
  have hp_ne_zero : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp_one)
  have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  let S : Set EuclN := DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
    (I := I) (M := M) α
  let K : Set EuclN := kαCompact (I := I) (M := M) α
  have hS_open : IsOpen S :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hK_compact : IsCompact K := kαCompact_isCompact (I := I) (M := M) α
  have hK_meas : MeasurableSet K := hK_compact.measurableSet
  have hK_sub_S : K ⊆ S :=
    kαCompact_subset_chartTargetEuclid (I := I) (M := M) α
  have hf_aestrong :
      AEStronglyMeasurable f (chartPulledWeightedMeasure (I := I) g α) :=
    hf_meas.aestronglyMeasurable
  have hf_support_K : Function.support f ⊆ K :=
    (subset_tsupport f).trans hf_support
  have h_left :
      eLpNorm f p
          ((chartPulledWeightedMeasure (I := I) g α).restrict S) =
        eLpNorm f p (chartPulledWeightedMeasure (I := I) g α) :=
    eLpNorm_restrict_eq_of_support_subset hf_aestrong
      (hf_support_K.trans hK_sub_S)
  have h_K :
      eLpNorm f p
          ((chartPulledWeightedMeasure (I := I) g α).restrict K) =
        eLpNorm f p (chartPulledWeightedMeasure (I := I) g α) :=
    eLpNorm_restrict_eq_of_support_subset hf_aestrong hf_support_K
  have hvolK :
      eLpNorm f p ((volume : Measure EuclN).restrict K) =
        eLpNorm f p (volume : Measure EuclN) :=
    eLpNorm_restrict_eq_of_support_subset hf_meas.aestronglyMeasurable hf_support_K
  have hvolS :
      eLpNorm f p ((volume : Measure EuclN).restrict S) =
        eLpNorm f p (volume : Measure EuclN) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS_open.measurableSet.nullMeasurableSet,
      Set.indicator_eq_self.2 (hf_support_K.trans hK_sub_S)]
  have hmu :
      (chartPulledWeightedMeasure (I := I) g α).restrict K =
        ((volume : Measure EuclN).restrict K).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y)) := by
    unfold chartPulledWeightedMeasure
    exact MeasureTheory.restrict_withDensity hK_meas _
  have hdens :
      (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y)) ≤ᵐ[
          (volume : Measure EuclN).restrict K]
        (fun _ => ENNReal.ofReal M_sup) := by
    refine (MeasureTheory.ae_restrict_iff' hK_meas).mpr
      (Filter.Eventually.of_forall ?_)
    intro y hy
    exact ENNReal.ofReal_le_ofReal (hM_sup_bd y hy)
  have hmeasure :
      (chartPulledWeightedMeasure (I := I) g α).restrict K ≤
        ENNReal.ofReal M_sup • ((volume : Measure EuclN).restrict K) := by
    rw [hmu, ← MeasureTheory.withDensity_const]
    exact MeasureTheory.withDensity_mono hdens
  have hstep := MeasureTheory.eLpNorm_le_of_measure_le_smul
    (μ := (volume : Measure EuclN).restrict K)
    (μ' := (chartPulledWeightedMeasure (I := I) g α).restrict K)
    (c := ENNReal.ofReal M_sup) (f := f) (p := p) hmeasure
  calc
    eLpNorm f p
        ((chartPulledWeightedMeasure (I := I) g α).restrict S) =
        eLpNorm f p
          ((chartPulledWeightedMeasure (I := I) g α).restrict K) :=
      h_left.trans h_K.symm
    _ ≤ ENNReal.ofReal M_sup ^ (1 / p).toReal •
          eLpNorm f p ((volume : Measure EuclN).restrict K) := hstep
    _ = ENNReal.ofReal (M_sup ^ (1 / p.toReal)) *
          eLpNorm f p ((volume : Measure EuclN).restrict S) := by
      rw [hvolK, ← hvolS, ENNReal.ofReal_rpow_of_pos hM_sup_pos, smul_eq_mul]
      congr 1
      rw [ENNReal.toReal_div]
      norm_num

omit [NeZero (Module.finrank ℝ E)] in
theorem eLpNorm_chartPushed_chartPulledWeightedMeasure_restrict_le
    (g : SmoothRiemannianMetric I M) (α : M)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ}, Measurable u →
      eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u) p
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C *
            eLpNorm u p (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  obtain ⟨M_sup, hM_sup_pos, hM_sup_bd⟩ := exists_density_sup_on_kα (I := I) (M := M) g α
  by_cases hKne : (kαCompact (I := I) (M := M) α).Nonempty
  · have hKα_compact : IsCompact (kαCompact (I := I) (M := M) α) :=
      kαCompact_isCompact (I := I) (M := M) α
    set K_E : Set E := (toEuclidean (E := E)).symm '' (kαCompact (I := I) (M := M) α)
      with hK_E_def
    have hK_E_compact : IsCompact K_E :=
      hKα_compact.image (toEuclidean (E := E)).symm.continuous
    have hK_E_ne : K_E.Nonempty := hKne.image _
    have hK_E_sub_target : K_E ⊆ (extChartAt I α).target := by
      rintro x ⟨y, hy_kα, rfl⟩
      have hy_target : y ∈
          DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
        kαCompact_subset_chartTargetEuclid (I := I) (M := M) α hy_kα
      rcases hy_target with ⟨z, hz_target, rfl⟩
      rw [(toEuclidean (E := E)).symm_apply_apply]
      exact hz_target
    obtain ⟨C_K, hC_K_pos, hC_K_bnd⟩ :=
      Integration.Measure.Chart.eLpNorm_chartPushedRaw_le_const_mul_eLpNorm_riemannianMeasure_uniform
        (I := I) (M := M) g α hK_E_compact hK_E_ne hK_E_sub_target hp_one hp_top
    refine ⟨M_sup ^ (1 / p.toReal) * C_K, ?_, ?_⟩
    · exact mul_pos (Real.rpow_pos_of_pos hM_sup_pos _) hC_K_pos
    intro u hu_meas
    set v : M → ℝ := fun x : M => (chartAtlasPOU I M α : M → ℝ) x * u x with hv_def
    have hv_meas : Measurable v :=
      (chartAtlasPOU_measurable (I := I) (M := M) α).mul hu_meas
    have hv_support : tsupport v ⊆ (chartAt H α).source :=
      tsupport_pou_mul_subset_chartSource (I := I) (M := M) α u
    have hv_image_sub_K_E : (extChartAt I α) '' (tsupport v) ⊆ K_E := by
      rintro z ⟨x, hx_support_v, rfl⟩
      have hx_support_ρα : x ∈ tsupport fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
        tsupport_pou_mul_subset_tsupport_pou (I := I) (M := M) α u hx_support_v
      have h_toEz_in_Kα : (toEuclidean (E := E)) ((extChartAt I α) x) ∈
          kαCompact (I := I) (M := M) α :=
        ⟨(extChartAt I α) x, ⟨x, hx_support_ρα, rfl⟩, rfl⟩
      exact ⟨(toEuclidean (E := E)) ((extChartAt I α) x), h_toEz_in_Kα,
        (toEuclidean (E := E)).symm_apply_apply ((extChartAt I α) x)⟩
    have h_aeeq :
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u =ᵐ[
            (chartPulledWeightedMeasure (I := I) g α).restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I) (M := M) α)]
          DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α v := by
      refine (MeasureTheory.ae_restrict_iff'
        (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartTargetEuclid_measurableSet
        (I := I) (M := M) α)).mpr ?_
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      exact chartPushed_eq_chartPushedRaw_on_chartTarget (I := I) (M := M) α u hy
    refine (MeasureTheory.eLpNorm_congr_ae (p := p) h_aeeq).le.trans ?_
    have h_step1 :=
      eLpNorm_chartPulledWeighted_le_density_volume_on_kα
        (I := I) (M := M) g α M_sup hM_sup_pos hM_sup_bd
        (f := DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α v)
        (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_measurable
          (I := I) α hv_meas)
        (chartPushedRaw_pou_mul_tsupport_subset_kα (I := I) (M := M) α u)
        hp_one hp_top
    have h_step2 : eLpNorm
          (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α v) p
          ((volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C_K *
            eLpNorm v p (riemannianVolumeMeasure (I := I) (M := M) g) :=
      hC_K_bnd hv_meas hv_support hv_image_sub_K_E
    have h_step3 :
        eLpNorm v p (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          eLpNorm u p (riemannianVolumeMeasure (I := I) (M := M) g) := by
      refine MeasureTheory.eLpNorm_mono_eNorm hv_meas.aestronglyMeasurable (fun x => ?_)
      exact enorm_pou_mul_le (I := I) (M := M) α u x
    have h_bound := h_step1.trans
      (mul_le_mul' (le_refl (ENNReal.ofReal (M_sup ^ (1 / p.toReal))))
        (h_step2.trans (mul_le_mul' (le_refl (ENNReal.ofReal C_K)) h_step3)))
    exact h_bound.trans_eq (by
      rw [← mul_assoc,
        ← ENNReal.ofReal_mul (le_of_lt (Real.rpow_pos_of_pos hM_sup_pos _))])
  · refine ⟨1, zero_lt_one, ?_⟩
    intro u hu_meas
    have hρα_zero : ∀ x : M, (chartAtlasPOU I M α : M → ℝ) x = 0 := by
      intro x
      by_contra hx
      apply hKne
      refine ⟨(toEuclidean (E := E)) ((extChartAt I α) x), ?_⟩
      unfold kαCompact
      exact ⟨(extChartAt I α) x, ⟨x, subset_tsupport _ hx, rfl⟩, rfl⟩
    have h_chartPushed_zero :
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u =
          fun _ : EuclN => (0 : ℝ) := by
      funext y
      unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
      rw [hρα_zero, zero_mul]
    rw [h_chartPushed_zero]
    change eLpNorm (0 : EuclN → ℝ) p _ ≤ _
    rw [MeasureTheory.eLpNorm_zero]
    exact zero_le

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu_memLp : MemLp u 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    MemLp
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨C, hC_pos, hC_bnd⟩ :=
    eLpNorm_chartPushed_chartPulledWeightedMeasure_restrict_le (I := I) (M := M) g α
      (p := 2) hp_one hp_top
  refine lt_of_le_of_lt (hC_bnd hu_meas) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_memLp.eLpNorm_lt_top

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_tendsto_chartPulledWeightedMeasure
    (g : SmoothRiemannianMetric I M) (α : M)
    {u : ℕ → M → ℝ} {u_lim : M → ℝ}
    (hu_meas : ∀ n, Measurable (u n)) (hu_lim_meas : Measurable u_lim)
    (h_tendsto : Filter.Tendsto
      (fun n => eLpNorm (fun x => u n x - u_lim x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n => eLpNorm
        (fun y =>
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u n) y -
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u_lim y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))
      Filter.atTop (nhds 0) := by
  classical
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨C, hC_pos, hC_bnd⟩ :=
    eLpNorm_chartPushed_chartPulledWeightedMeasure_restrict_le (I := I) (M := M) g α
      (p := 2) hp_one hp_top
  have h_chartPushed_sub : ∀ n,
      (fun y =>
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u n) y -
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u_lim y) =
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        (fun x : M => u n x - u_lim x) := by
    intro n
    funext y
    unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
    ring
  have h_bnd : ∀ n,
      eLpNorm (fun y =>
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α (u n) y -
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u_lim y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal C *
          eLpNorm (fun x : M => u n x - u_lim x) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro n
    rw [h_chartPushed_sub n]
    exact hC_bnd ((hu_meas n).sub hu_lim_meas)
  have h_rhs_tendsto :
      Filter.Tendsto (fun n => ENNReal.ofReal C *
          eLpNorm (fun x : M => u n x - u_lim x) 2
            (riemannianVolumeMeasure (I := I) (M := M) g))
        Filter.atTop (nhds (ENNReal.ofReal C * 0)) :=
    ENNReal.Tendsto.const_mul h_tendsto (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h_rhs_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_tendsto
    (fun _ => zero_le) ?_
  intro n
  exact h_bnd n




end DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl

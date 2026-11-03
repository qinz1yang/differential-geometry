module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.HigherOrder
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
variable [NeZero (Module.finrank ℝ E)]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance SmoothRepresentative.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private lemma chartPushed_apply_toE_extChartAt
    (α : M) (u : M → ℝ) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u
        ((toEuclidean (E := E)) (extChartAt I α x)) =
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x) * u x := by
  classical
  unfold chartPushed
  have h_x_source : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]; exact hx
  have h_inv :
      (extChartAt I α).symm
        ((toEuclidean (E := E)).symm ((toEuclidean (E := E)) (extChartAt I α x))) = x := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I α).left_inv h_x_source
  rw [h_inv]

omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private lemma continuousOn_chartPushed_of_continuous
    (α : M) {ũ : M → ℝ} (hũ_cont : Continuous ũ) :
    ContinuousOn (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α ũ)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold chartPushed
  have h_inv_cont : ContinuousOn
      (fun y : EuclN =>
        (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) :=
    continuousOn_symm_toEuclideanSymm (I := I) (M := M) α
  have hρ_cont : Continuous
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α).contMDiff.continuous
  exact (hρ_cont.comp_continuousOn h_inv_cont).mul (hũ_cont.comp_continuousOn h_inv_cont)

omit [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
private lemma exists_ball_subset_chartTargetEuclid
    (α : M) {y₀ : EuclN} (hy₀ : y₀ ∈ chartTargetEuclid (I := I) (M := M) α) :
    ∃ R : ℝ, 0 < R ∧ Metric.ball y₀ R ⊆ chartTargetEuclid (I := I) (M := M) α := by
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  exact Metric.isOpen_iff.mp hopen y₀ hy₀

theorem exists_contMDiff_representative_of_supercritical_chart_sobolev
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (m : ℕ)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu : MemWkpChart (I := I) (M := M) (m + 1) (ENNReal.ofReal p) u) :
    ∃ u_smooth : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) m u_smooth ∧
      u_smooth =ᵐ[DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := I) (M := M) g] u := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hn_pos : 0 < Module.finrank ℝ E := NeZero.pos _
  have hn_one : 1 ≤ Module.finrank ℝ E := hn_pos
  have hn_real_one : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast hn_one
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hp_one : 1 ≤ p := hn_real_one.trans hp.le
  have hp_one_strict : 1 < p := hn_real_one.trans_lt hp
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  have h_m1_pos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h_m1_real : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast h_m1_pos
  have h_kp_gt_n : (Module.finrank ℝ E : ℝ) < ((m + 1 : ℕ) : ℝ) * p :=
    hp.trans_le (le_mul_of_one_le_left hp_pos.le h_m1_real)
  have h_side : 2 ≤ Module.finrank ℝ E ∨ 1 < p := Or.inr hp_one_strict
  obtain ⟨ũ, _C, hũ_cont, _hC_nn, hũ_ae, _hũ_bound⟩ :=
    iterated_sobolev_embedding_chart_continuous
      (I := I) (M := M) g h_m1_pos hp_one h_kp_gt_n h_side hu_meas hu
  have hũ_meas : Measurable ũ := hũ_cont.measurable
  refine ⟨ũ, ?_, ?_⟩
  · refine contMDiff_of_locally_contMDiffOn ?_
    intro x
    obtain ⟨α, hρα_pos⟩ :=
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M).exists_pos_of_mem
        (Set.mem_univ x)
    let ρ : C^∞⟮I, M; ℝ⟯ :=
      DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
    have hx_source : x ∈ (chartAt H α).source :=
      DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate
        (I := I) (M := M) α (subset_tsupport _ (ne_of_gt hρα_pos))
    set c : ℝ := ρ x / 2 with hc_def
    have hc_pos : 0 < c := div_pos hρα_pos (by norm_num)
    have hc_lt : c < ρ x := half_lt_self hρα_pos
    set V : Set M := (chartAt H α).source ∩ {y : M | c < ρ y}
    have hVopen : IsOpen V :=
      (chartAt H α).open_source.inter
        (ρ.contMDiff.continuous.isOpen_preimage _ isOpen_Ioi)
    have hxV : x ∈ V := ⟨hx_source, hc_lt⟩
    have hVsource : V ⊆ (chartAt H α).source := fun _ hy => hy.1
    set y₀ : EuclN := (toEuclidean (E := E)) (extChartAt I α x)
    have hy₀_in : y₀ ∈ chartTargetEuclid (I := I) (M := M) α := by
      have hx_ext_source : x ∈ (extChartAt I α).source := by
        rw [extChartAt_source (I := I)]
        exact hx_source
      exact ⟨extChartAt I α x, (extChartAt I α).map_source hx_ext_source, rfl⟩
    obtain ⟨R, hR_pos, hR_subset⟩ :=
      exists_ball_subset_chartTargetEuclid (I := I) (M := M) α hy₀_in
    have h_chart_mem_ball :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (m + 1) (ENNReal.ofReal p)
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u)
          (Metric.ball y₀ R) :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.mono_set
        (d := Module.finrank ℝ E) hp_enn_one Metric.isOpen_ball hR_subset (hu α)
    obtain ⟨u_α, hu_α_cdiff, hu_α_ae⟩ :=
      DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey.morrey_iteratedFDeriv_representative
        (d := Module.finrank ℝ E) (p := p) (x₀ := y₀) (R := R) hp hR_pos m h_chart_mem_ball
    let F : EuclN → ℝ := chartPushed (I := I) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α ũ
    have h_pushed_ae : F
        =ᵐ[(volume : Measure EuclN).restrict (chartTargetEuclid (I := I) (M := M) α)]
          chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u :=
      chartPushed_aeEq_of_ae_eq_riemannianMeasure (I := I) (M := M)
        g α hũ_meas hu_meas hũ_ae
    have h_ball_quarter_open : IsOpen (Metric.ball y₀ (R / 4)) := Metric.isOpen_ball
    have h_ball_quarter_subset_ball : Metric.ball y₀ (R / 4) ⊆ Metric.ball y₀ R := by
      intro z hz
      exact lt_of_lt_of_le hz (div_le_self hR_pos.le (by norm_num))
    have h_ball_quarter_subset_target :
        Metric.ball y₀ (R / 4) ⊆ chartTargetEuclid (I := I) (M := M) α :=
      h_ball_quarter_subset_ball.trans hR_subset
    have h_pushed_ae_quarter : F
        =ᵐ[(volume : Measure EuclN).restrict (Metric.ball y₀ (R / 4))]
          chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' h_ball_quarter_open.measurableSet]
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff'
        (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet] at h_pushed_ae
      filter_upwards [h_pushed_ae] with z hz hz_in
      exact hz (h_ball_quarter_subset_target hz_in)
    have h_pushed_eq_u_α_on_ball : Set.EqOn F u_α (Metric.ball y₀ (R / 4)) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq (h_pushed_ae_quarter.trans hu_α_ae)
        h_ball_quarter_open
        ((continuousOn_chartPushed_of_continuous (I := I) (M := M) α hũ_cont).mono
          h_ball_quarter_subset_target)
        hu_α_cdiff.continuous.continuousOn
    set Q : Set M :=
      (chartAt H α).source ∩ extChartAt I α ⁻¹'
        ((toEuclidean (E := E)).symm '' Metric.ball y₀ (R / 4))
    have hQ_open : IsOpen Q :=
      isOpen_extChartAt_preimage (I := I) α
        ((toEuclidean (E := E)).symm.toHomeomorph.isOpenMap _ h_ball_quarter_open)
    set W : Set M := V ∩ Q
    have hW_open : IsOpen W := hVopen.inter hQ_open
    have hxQ : x ∈ Q := by
      refine ⟨hx_source, y₀, ?_, ?_⟩
      · exact Metric.mem_ball_self (div_pos hR_pos (by norm_num))
      · exact (toEuclidean (E := E)).symm_apply_apply (extChartAt I α x)
    refine ⟨W, hW_open, ⟨hxV, hxQ⟩, ?_⟩
    have h_order : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
      change ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    have h_ext_smooth : ContMDiffOn I 𝓘(ℝ, E) m (extChartAt I α) W :=
      ((contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)).of_le h_order).mono
        (fun _ hy => hVsource hy.1)
    have h_toE_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclN) m
        ((toEuclidean : E ≃L[ℝ] EuclN) : E → EuclN) :=
      ContinuousLinearMap.contMDiff
        (toEuclidean : E ≃L[ℝ] EuclN).toContinuousLinearMap
    have h_num_smooth : ContMDiffOn I 𝓘(ℝ, ℝ) m
        (fun y : M => u_α ((toEuclidean (E := E)) (extChartAt I α y))) W := by
      intro y hy
      exact hu_α_cdiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
        (h_toE_smooth.contMDiffAt.comp_contMDiffWithinAt y (h_ext_smooth y hy))
    have hρ_ne : ∀ y ∈ W, ρ y ≠ 0 :=
      fun _ hy => ne_of_gt (hc_pos.trans hy.1.2)
    have h_quot_smooth : ContMDiffOn I 𝓘(ℝ, ℝ) m
        (fun y : M => u_α ((toEuclidean (E := E)) (extChartAt I α y)) / ρ y) W :=
      h_num_smooth.div₀ (ρ.contMDiff.of_le h_order).contMDiffOn hρ_ne
    refine h_quot_smooth.congr ?_
    intro y hy
    have hy_ball : (toEuclidean (E := E)) (extChartAt I α y) ∈
        Metric.ball y₀ (R / 4) := by
      rcases hy.2.2 with ⟨z, hz, heq⟩
      rw [← heq, (toEuclidean (E := E)).apply_symm_apply]
      exact hz
    have h_push : F ((toEuclidean (E := E)) (extChartAt I α y)) = ρ y * ũ y :=
      chartPushed_apply_toE_extChartAt (I := I) (M := M) α ũ (hVsource hy.1)
    rw [eq_div_iff (hρ_ne y hy), mul_comm]
    exact h_push.symm.trans (h_pushed_eq_u_α_on_ball hy_ball)
  · rw [DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_def]
    exact hũ_ae

end Chart
end Sobolev
end Analysis
end DifferentialGeometry

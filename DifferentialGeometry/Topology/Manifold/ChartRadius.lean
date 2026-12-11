module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  {c : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E Y ∞}

open Classical in
def partialDiffeomorphChartRadius (c : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E Y ∞) (y : Y) : ℝ :=
  if y ∈ c '' Metric.ball 0 2 then min ‖c.symm y‖ (3 / 2) else 3 / 2

theorem partialDiffeomorphChartRadius_apply (hc : Metric.closedBall 0 2 ⊆ c.source) {v : E}
    (hv : ‖v‖ < 2) :
    partialDiffeomorphChartRadius c (c v) = min ‖v‖ (3 / 2) := by
  have hvs : v ∈ c.source := hc (mem_closedBall_zero_iff.mpr hv.le)
  have hl : c.symm (c v) = v := c.toPartialEquiv.left_inv hvs
  unfold partialDiffeomorphChartRadius
  rw [ite_eq_left ⟨v, mem_ball_zero_iff.mpr hv, rfl⟩, hl]

theorem partialDiffeomorph_mem_image_iff
    (hc : Metric.closedBall 0 2 ⊆ c.source) {v : E} (hv : ‖v‖ ≤ 2)
    {s : Set E} (hs : s ⊆ Metric.closedBall 0 2) : c v ∈ c '' s ↔ v ∈ s := by
  constructor
  · rintro ⟨w, hw, hwv⟩
    rwa [← c.toOpenPartialHomeomorph.injOn (hc (hs hw))
      (hc (mem_closedBall_zero_iff.mpr hv)) hwv]
  · intro h
    exact ⟨v, h, rfl⟩

theorem partialDiffeomorph_injOn_closedBall
    (hc : Metric.closedBall 0 2 ⊆ c.source) {v w : E}
    (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) (h : c v = c w) : v = w :=
  c.toOpenPartialHomeomorph.injOn (hc (mem_closedBall_zero_iff.mpr hv))
    (hc (mem_closedBall_zero_iff.mpr hw)) h

theorem partialDiffeomorph_not_mem_image_ball
    (hc : Metric.closedBall 0 2 ⊆ c.source) {v : E} (hv1 : 1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ 2) :
    c v ∉ c '' Metric.ball 0 1 := by
  rw [partialDiffeomorph_mem_image_iff hc hv2
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))]
  exact fun h => absurd (mem_ball_zero_iff.mp h) (not_lt.mpr hv1)

theorem partialDiffeomorph_not_mem_image_closedBall
    (hc : Metric.closedBall 0 2 ⊆ c.source) {v : E} (hv1 : 1 < ‖v‖) (hv2 : ‖v‖ ≤ 2) :
    c v ∉ c '' Metric.closedBall 0 1 := by
  rw [partialDiffeomorph_mem_image_iff hc hv2 (Metric.closedBall_subset_closedBall (by norm_num))]
  exact fun h => absurd (mem_closedBall_zero_iff.mp h) (not_le.mpr hv1)

theorem isOpen_partialDiffeomorph_image_ball
    (hc : Metric.closedBall 0 2 ⊆ c.source) : IsOpen (c '' Metric.ball 0 2) :=
  c.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hc)

theorem isClosed_partialDiffeomorph_image_closedBall [T2Space Y] [FiniteDimensional ℝ E]
    (hc : Metric.closedBall 0 2 ⊆ c.source) {r : ℝ} (hr : r ≤ 2) :
    IsClosed (c '' Metric.closedBall 0 r) :=
  ((isCompact_closedBall (0 : E) r).image_of_continuousOn
    (c.contMDiffOn.continuousOn.mono ((Metric.closedBall_subset_closedBall hr).trans hc))).isClosed

theorem partialDiffeomorphChartRadius_le (y : Y) :
    partialDiffeomorphChartRadius c y ≤ 3 / 2 := by
  unfold partialDiffeomorphChartRadius
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem exists_chart_of_partialDiffeomorphChartRadius_lt
    (hc : Metric.closedBall 0 2 ⊆ c.source) {y : Y}
    (hy : partialDiffeomorphChartRadius c y < 3 / 2) :
    ∃ v : E, ‖v‖ < 3 / 2 ∧ c v = y ∧ partialDiffeomorphChartRadius c y = ‖v‖ := by
  by_cases hin : y ∈ c '' Metric.ball 0 2
  · obtain ⟨v, hv, rfl⟩ := hin
    have hv2 := mem_ball_zero_iff.mp hv
    have hchart : partialDiffeomorphChartRadius c (c v) = min ‖v‖ (3 / 2) := by
      have hvs : v ∈ c.source := hc (mem_closedBall_zero_iff.mpr hv2.le)
      have hl : c.symm (c v) = v := c.toPartialEquiv.left_inv hvs
      unfold partialDiffeomorphChartRadius
      rw [ite_eq_left ⟨v, mem_ball_zero_iff.mpr hv2, rfl⟩, hl]
    rw [hchart] at hy ⊢
    have hv32 : ‖v‖ < 3 / 2 := by
      by_contra h
      rw [min_eq_right (not_lt.mp h)] at hy
      exact lt_irrefl _ hy
    exact ⟨v, hv32, rfl, min_eq_left hv32.le⟩
  · unfold partialDiffeomorphChartRadius at hy
    rw [ite_eq_right hin] at hy
    exact (lt_irrefl _ hy).elim

theorem partialDiffeomorphChartRadius_lt_iff
    (hc : Metric.closedBall 0 2 ⊆ c.source) {y : Y} {r : ℝ} (hr : r ≤ 3 / 2) :
    partialDiffeomorphChartRadius c y < r ↔ y ∈ c '' Metric.ball 0 r := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl, hrv⟩ := exists_chart_of_partialDiffeomorphChartRadius_lt hc
      (lt_of_lt_of_le h hr)
    exact ⟨v, mem_ball_zero_iff.mpr (by linarith only [h, hrv]), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' := mem_ball_zero_iff.mp hv
    have hchart : partialDiffeomorphChartRadius c (c v) = min ‖v‖ (3 / 2) := by
      have hvs : v ∈ c.source := hc (mem_closedBall_zero_iff.mpr (show ‖v‖ ≤ 2 from by linarith only [hv', hr]))
      have hl : c.symm (c v) = v := c.toPartialEquiv.left_inv hvs
      unfold partialDiffeomorphChartRadius
      rw [ite_eq_left ⟨v, mem_ball_zero_iff.mpr (by linarith only [hv', hr]), rfl⟩, hl]
    rw [hchart]
    exact lt_of_le_of_lt (min_le_left _ _) hv'

theorem one_le_partialDiffeomorphChartRadius
    (hc : Metric.closedBall 0 2 ⊆ c.source) {y : Y}
    (hy : y ∉ c '' Metric.ball 0 1) : 1 ≤ partialDiffeomorphChartRadius c y := by
  by_contra hlt
  have hlt' : partialDiffeomorphChartRadius c y < 1 := not_le.mp hlt
  obtain ⟨v, hv, rfl, hr⟩ := exists_chart_of_partialDiffeomorphChartRadius_lt hc
    (show partialDiffeomorphChartRadius c y < 3 / 2 by linarith only [hlt'])
  exact hy ⟨v, mem_ball_zero_iff.mpr (by linarith only [hr, hlt']), rfl⟩

theorem not_mem_closedBall_of_one_lt_partialDiffeomorphChartRadius
    (hc : Metric.closedBall 0 2 ⊆ c.source) {y : Y}
    (hy : 1 < partialDiffeomorphChartRadius c y) : y ∉ c '' Metric.closedBall 0 1 := by
  rintro ⟨v, hv, rfl⟩
  have hv1 := mem_closedBall_zero_iff.mp hv
  have hchart : partialDiffeomorphChartRadius c (c v) = min ‖v‖ (3 / 2) := by
    have hvs : v ∈ c.source := hc (mem_closedBall_zero_iff.mpr (show ‖v‖ ≤ 2 from by linarith only [hv1]))
    have hl : c.symm (c v) = v := c.toPartialEquiv.left_inv hvs
    unfold partialDiffeomorphChartRadius
    rw [ite_eq_left ⟨v, mem_ball_zero_iff.mpr (by linarith only [hv1]), rfl⟩, hl]
  rw [hchart] at hy
  exact absurd (lt_of_lt_of_le hy (min_le_left _ _)) (not_lt.mpr hv1)

variable [FiniteDimensional ℝ E]

theorem continuous_partialDiffeomorphChartRadius [T2Space Y]
    (hc : Metric.closedBall 0 2 ⊆ c.source) :
    Continuous (partialDiffeomorphChartRadius c) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hin : y ∈ c '' Metric.ball 0 2
  · have hU := isOpen_partialDiffeomorph_image_ball hc
    have hev : partialDiffeomorphChartRadius c =ᶠ[𝓝 y]
        fun y' => min ‖c.symm y'‖ (3 / 2) := by
      filter_upwards [hU.mem_nhds hin] with y' hy'
      unfold partialDiffeomorphChartRadius
      rw [ite_eq_left hy']
    have hyt : y ∈ c.target := by
      obtain ⟨v, hv, rfl⟩ := hin
      exact c.map_source (hc (Metric.ball_subset_closedBall hv))
    have hcs : ContinuousAt c.symm y :=
      c.symm.contMDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds hyt)
    have hc' : ContinuousAt (fun y' => min ‖c.symm y'‖ (3 / 2 : ℝ)) y :=
      hcs.norm.min continuousAt_const
    exact hc'.congr_of_eventuallyEq hev
  · have hy32 : y ∉ c '' Metric.closedBall 0 (3 / 2) := fun h =>
      hin (image_mono (Metric.closedBall_subset_ball (by norm_num)) h)
    have hev : partialDiffeomorphChartRadius c =ᶠ[𝓝 y] fun _ => 3 / 2 := by
      filter_upwards [(isClosed_partialDiffeomorph_image_closedBall hc (by norm_num)).isOpen_compl.mem_nhds
        hy32] with y' hy'
      by_cases hin' : y' ∈ c '' Metric.ball 0 2
      · obtain ⟨v, hv, rfl⟩ := hin'
        have hchart : partialDiffeomorphChartRadius c (c v) = min ‖v‖ (3 / 2) := by
          have hvs : v ∈ c.source := hc (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hv).le)
          have hl : c.symm (c v) = v := c.toPartialEquiv.left_inv hvs
          unfold partialDiffeomorphChartRadius
          rw [ite_eq_left ⟨v, hv, rfl⟩, hl]
        rw [hchart]
        refine min_eq_right (not_lt.mp fun hlt => hy' ⟨v, ?_, rfl⟩)
        exact mem_closedBall_zero_iff.mpr hlt.le
      · unfold partialDiffeomorphChartRadius
        rw [ite_eq_right hin']
    exact continuousAt_const.congr_of_eventuallyEq hev

section CornerScale

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_cornerScale (κ : PartialDiffeomorph I 𝓘(ℝ, ℝ × ℝ) M (ℝ × ℝ) ∞) {c : M}
    (hc : c ∈ κ.source) (hc0 : κ c = 0) {O : Set M} (hO : IsOpen O) (hcO : c ∈ O) {r : ℝ}
    (hr : 0 < r) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∀ v : ℝ × ℝ, |v.1| ≤ r → |v.2| ≤ r →
      l • v ∈ κ.target ∧ κ.toPartialEquiv.symm (l • v) ∈ O := by
  have h0 : (0 : ℝ × ℝ) ∈ κ.target := hc0 ▸ κ.map_source hc
  have hsymm0 : κ.toPartialEquiv.symm 0 = c := by
    rw [← hc0]
    exact κ.toPartialEquiv.left_inv hc
  have hnhds : κ.target ∩ κ.toPartialEquiv.symm ⁻¹' O ∈ 𝓝 (0 : ℝ × ℝ) := by
    refine Filter.inter_mem (κ.open_target.mem_nhds h0) ?_
    have hca : ContinuousAt κ.toPartialEquiv.symm 0 :=
      (κ.symm.contMDiffOn.continuousOn).continuousAt (κ.open_target.mem_nhds h0)
    exact hca.preimage_mem_nhds (hO.mem_nhds (hsymm0 ▸ hcO))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨ε / (2 * r), div_pos hε (by positivity), fun l hl hll v hv1 hv2 => ?_⟩
  have hnorm : ‖l • v‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    have hv : ‖v‖ ≤ r := by
      rw [Prod.norm_def]
      exact max_le (by rw [Real.norm_eq_abs]; exact hv1) (by rw [Real.norm_eq_abs]; exact hv2)
    calc l * ‖v‖ ≤ ε / (2 * r) * r := mul_le_mul hll hv (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hmem := hball (mem_ball_zero_iff.mpr hnorm)
  exact ⟨hmem.1, hmem.2⟩

end CornerScale

end DifferentialGeometry.Topology.Manifold

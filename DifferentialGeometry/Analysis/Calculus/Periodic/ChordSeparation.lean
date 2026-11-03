module

public import DifferentialGeometry.Topology.Embedding.PeriodicCurve

@[expose] public section

open Set Metric

namespace DifferentialGeometry.Analysis

theorem exists_uniform_positive_projection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} (hv : ContinuousOn v (Icc 0 2))
    (hne : ∀ x ∈ Icc (0 : ℝ) 2, v x ≠ 0) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ L : E →L[ℝ] ℝ, ‖L‖ = 1 ∧
        ∀ y ∈ Icc x (x + δ), 0 < L (v y) := by
  obtain ⟨c, hc, d, hd, hproj⟩ := exists_uniform_positive_functionals hv hne
  refine ⟨min (d / 2) 1, lt_min (half_pos hd) zero_lt_one, min_le_right _ _, ?_⟩
  intro x hx
  obtain ⟨L, hL, hpos⟩ := hproj x ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨L, hL, ?_⟩
  intro y hy
  apply hc.trans (hpos y ?_ ?_)
  · exact ⟨hx.1.trans hy.1, by linarith [hy.2, hx.2, min_le_right (d / 2) (1 : ℝ)]⟩
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.1)]
    linarith [hy.2, min_le_left (d / 2) (1 : ℝ)]

private theorem segment_inter_segment_subset_endpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {a b c d : E}
    (hab : L a < L b) (hbc : L b ≤ L c) (hcd : L c < L d) :
    segment ℝ a b ∩ segment ℝ c d ⊆ {b} ∩ {c} := by
  intro z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨u, hu, rfl⟩ := hz.1
  obtain ⟨v, hv, heq⟩ := (segment_eq_image_lineMap ℝ c d) ▸ hz.2
  have heq' := congrArg L heq
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul] at heq'
  have hleft : (1 - u) * L a + u * L b ≤ L b := by nlinarith [hu.2]
  have hright : L c ≤ (1 - v) * L c + v * L d := by nlinarith [hv.1]
  have hu1 : u = 1 := by nlinarith [hu.2]
  have hv0 : v = 0 := by nlinarith [hv.1]
  rw [hu1, AffineMap.lineMap_apply_one]
  refine ⟨mem_singleton _, ?_⟩
  simpa [hu1, hv0] using heq.symm

private theorem strictMonoOn_projection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ v : ℝ → E} (hγ : Continuous γ) (hd : ∀ x, HasDerivAt γ (v x) x)
    (L : E →L[ℝ] ℝ) {a b : ℝ} (hpos : ∀ x ∈ Icc a b, 0 < L (v x)) :
    StrictMonoOn (fun x => L (γ x)) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) (L.continuous.comp hγ).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(L.hasFDerivAt.comp_hasDerivAt x (hd x)).deriv]
  exact hpos x (Ioo_subset_Icc_self hx)

theorem exists_uniform_chord_separation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ v : ℝ → E} (hv : Continuous v) (hd : ∀ x, HasDerivAt γ (v x) x)
    (hne : ∀ x, v x ≠ 0) (hperiod : Function.Periodic γ 1)
    (hinj : InjOn γ (Ico (0 : ℝ) 1)) :
    ∃ η > 0, η ≤ 1 ∧ ∀ h ∈ Ioo (0 : ℝ) η,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        x + h ≤ y → y + h ≤ 1 →
        segment ℝ (γ x) (γ (x + h)) ∩ segment ℝ (γ y) (γ (y + h)) ⊆
          {γ x, γ (x + h)} ∩ {γ y, γ (y + h)} := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨δ, hδ, hδ1, hprojection⟩ :=
    exists_uniform_positive_projection hv.continuousOn (fun x _ => hne x)
  obtain ⟨ε, hε, hsep⟩ :=
    DifferentialGeometry.Topology.PeriodicCurve.exists_uniform_separation hγ hperiod hinj
      (half_pos hδ)
  obtain ⟨d, hdpos, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hγ.continuousOn : ContinuousOn γ (Icc (0 : ℝ) 2))) (ε / 4) (by positivity)
  refine ⟨min (δ / 4) d, lt_min (by positivity) hdpos, ?_, ?_⟩
  · exact (min_le_left _ _).trans (by linarith)
  intro h hh x hx y hy hxy hyh
  have hhδ : h < δ / 4 := hh.2.trans_le (min_le_left _ _)
  have hhd : h < d := hh.2.trans_le (min_le_right _ _)
  have hxy' : x < y := by linarith [hh.1]
  have hxh : x + h ≤ 1 := hxy.trans hy.2
  have hchord : ∀ a ∈ Icc (0 : ℝ) 1, a + h ≤ 1 →
      segment ℝ (γ a) (γ (a + h)) ⊆ ball (γ a) (ε / 4) := by
    intro a ha hah
    apply (convex_ball (γ a) (ε / 4)).segment_subset
    · exact mem_ball_self (by positivity)
    · have haa : dist (a + h) a < d := by
        simpa [Real.dist_eq, abs_of_pos hh.1] using hhd
      exact hunif (a + h) ⟨by linarith [ha.1, hh.1], by linarith⟩
        a ⟨ha.1, by linarith [ha.2]⟩ haa
  intro z hz
  by_cases hnear : y - x < δ / 2
  · obtain ⟨L, hL, hpos⟩ := hprojection x hx
    have hm := strictMonoOn_projection hγ hd L hpos
    have hxmem : x ∈ Icc x (x + δ) := ⟨le_rfl, by linarith⟩
    have hxhmem : x + h ∈ Icc x (x + δ) := ⟨by linarith [hh.1], by linarith⟩
    have hymem : y ∈ Icc x (x + δ) := ⟨hxy'.le, by linarith⟩
    have hyhmem : y + h ∈ Icc x (x + δ) := ⟨by linarith [hh.1], by linarith⟩
    obtain ⟨hzx, hzy⟩ := segment_inter_segment_subset_endpoints L
      (hm hxmem hxhmem (by linarith [hh.1]))
      (hm.monotoneOn hxhmem hymem hxy)
      (hm hymem hyhmem (by linarith [hh.1])) hz
    exact ⟨Or.inr hzx, Or.inl hzy⟩
  by_cases hwrap : 1 - δ / 2 < y - x
  · obtain ⟨L, hL, hpos⟩ := hprojection y hy
    have hm := strictMonoOn_projection hγ hd L hpos
    have hymem : y ∈ Icc y (y + δ) := ⟨le_rfl, by linarith⟩
    have hyhmem : y + h ∈ Icc y (y + δ) := ⟨by linarith [hh.1], by linarith⟩
    have hxmem : x + 1 ∈ Icc y (y + δ) := ⟨by linarith [hy.2, hx.1], by linarith⟩
    have hxhmem : (x + h) + 1 ∈ Icc y (y + δ) :=
      ⟨by linarith [hy.2, hx.1, hh.1], by linarith⟩
    have hz' : z ∈ segment ℝ (γ y) (γ (y + h)) ∩
        segment ℝ (γ (x + 1)) (γ ((x + h) + 1)) := by
      simpa only [hperiod x, hperiod (x + h), mem_inter_iff] using And.intro hz.2 hz.1
    obtain ⟨hzy, hzx⟩ := segment_inter_segment_subset_endpoints L
      (hm hymem hyhmem (by linarith [hh.1]))
      (hm.monotoneOn hyhmem hxmem (by linarith [hx.1]))
      (hm hxmem hxhmem (by linarith [hh.1])) hz'
    rw [hperiod x] at hzx
    exact ⟨Or.inl hzx, Or.inr hzy⟩
  · have hdist := hsep x hx y hy (le_of_not_gt hnear) (le_of_not_gt hwrap)
    have hzx := hchord x hx hxh hz.1
    have hzy := hchord y hy hyh hz.2
    have htri := dist_triangle (γ x) z (γ y)
    rw [dist_comm (γ x) z] at htri
    exact False.elim (by linarith [mem_ball.mp hzx, mem_ball.mp hzy])

end DifferentialGeometry.Analysis

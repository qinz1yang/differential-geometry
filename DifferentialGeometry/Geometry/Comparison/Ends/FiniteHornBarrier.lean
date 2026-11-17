module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.Rays
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornIntrinsic
public import DifferentialGeometry.Geometry.Neck.FiniteHornLimitPoint

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem subend_contains_ball {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : FiniteHorn g)
    (d : ℕ → ℝ) (hzero : Filter.Tendsto d Filter.atTop (nhds 0)) (e : ℝ) :
    ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 - e) * d i} ⊆ H.subend j := by
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H 0
  have hlim : Filter.Tendsto (fun i => (1 - e) * d i) Filter.atTop (nhds 0) := by
    simpa using hzero.const_mul (1 - e)
  filter_upwards [hlim.eventually (eventually_lt_nhds hdelta)] with i hi
  exact ⟨0, fun x hx => hball x (lt_trans hx hi)⟩

omit [SigmaCompactSpace W] in
theorem subend_inside_ball {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : FiniteHorn g)
    (d : ℕ → ℝ) {e : ℝ} (he : 0 < e) (i : ℕ) (hdi : 0 < d i) :
    ∃ j : ℕ, H.subend j ⊆
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + e) * d i} := by
  obtain ⟨j, hj⟩ := finiteHorn_subend_radial_small g H
    (eta := (1 + e) * d i) (mul_pos (by linarith only [he]) hdi)
  exact ⟨j, fun x hx => hj x hx⟩

omit [SigmaCompactSpace W] in
theorem not_unrestricted_subend_radial_nesting {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : FiniteHorn g) (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0)) :
    ¬ (∀ a b : ℝ, -1 < a → a < b → b < 1 / 10 → ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 - a) * d i} ⊆ H.subend j ∧
      H.subend j ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + b) * d i}) := by
  intro hnest
  have hspec : ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 - (-0.9)) * d i} ⊆ H.subend j ∧
      H.subend j ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + 0.05) * d i} :=
    hnest (-0.9) 0.05 (by norm_num) (by norm_num) (by norm_num)
  have hlim : Filter.Tendsto (fun i => 1.2 * d i) Filter.atTop (nhds 0) := by
    simpa using hzero.const_mul (1.2 : ℝ)
  have hsmall : ∀ᶠ i in Filter.atTop, 1.2 * d i < H.axial.length :=
    hlim.eventually (eventually_lt_nhds H.axial.length_pos)
  obtain ⟨i, hsi, hi⟩ := (hspec.and hsmall).exists
  obtain ⟨j, hsub, hsup⟩ := hsi
  have hmem : 1.2 * d i ∈ Set.Ioc 0 H.axial.length := ⟨by linarith [hd i], hi.le⟩
  have hrad := H.axial.radial (1.2 * d i) hmem
  have hx1 : dist (H.axial.point (1.2 * d i) : UniformSpace.Completion W) H.endpoint <
      (1 - (-0.9)) * d i := by
    rw [hrad, show (1 - (-0.9)) * d i = 1.9 * d i by norm_num]
    linarith [hd i]
  have hx2 : dist (H.axial.point (1.2 * d i) : UniformSpace.Completion W) H.endpoint <
      (1 + 0.05) * d i := hsup (hsub hx1)
  rw [hrad, show (1 + 0.05) * d i = 1.05 * d i by norm_num] at hx2
  linarith [hd i]

omit [SigmaCompactSpace W] in
private theorem mem_range_of_mem_closure_subend
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : FiniteHorn g) (i : ℕ)
    {z : UniformSpace.Completion W}
    (hz : z ∈ closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i))
    (hne : z ≠ H.endpoint) :
    z ∈ range (fun x : W => (x : UniformSpace.Completion W)) := by
  have hd : 0 < dist z H.endpoint := dist_pos.mpr hne
  obtain ⟨j, hsmall⟩ := finiteHorn_subend_radial_small g H (half_pos hd)
  let K : Set W := H.tube.map '' (univ ×ˢ Icc (H.cutHeight j) (H.cutHeight i))
  have hK : IsCompact K := H.tube.isCompact_slab (H.cut_height_mem j).1 (H.cut_height_mem i).2
  have hKC : IsCompact ((fun x : W => (x : UniformSpace.Completion W)) '' K) :=
    hK.image (UniformSpace.Completion.continuous_coe W)
  have hcover : (fun x : W => (x : UniformSpace.Completion W)) '' H.subend i ⊆
      ((fun x : W => (x : UniformSpace.Completion W)) '' K) ∪
        Metric.closedBall H.endpoint (dist z H.endpoint / 2) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxj : x ∈ H.subend j
    · exact Or.inr (hsmall x hxj).le
    · apply Or.inl
      refine ⟨x, ?_, rfl⟩
      have hxlow : H.cutHeight j ≤ H.tube.height x := by
        apply le_of_not_gt
        intro hlt
        apply hxj
        rw [H.subend_eq j]
        exact hlt
      have hxhigh : H.tube.height x ≤ H.cutHeight i := by
        rw [H.subend_eq i] at hx
        exact hx.le
      refine ⟨H.tube.map.symm x, ⟨mem_univ _, hxlow, hxhigh⟩, ?_⟩
      exact H.tube.map.right_inv' (by rw [H.tube.target_eq]; trivial)
  have hclosed := closure_minimal hcover (hKC.isClosed.union Metric.isClosed_closedBall)
  rcases hclosed hz with hzK | hzball
  · obtain ⟨x, _hx, hxeq⟩ := hzK
    exact ⟨x, hxeq⟩
  · change dist z H.endpoint ≤ dist z H.endpoint / 2 at hzball
    linarith

theorem finiteHorn_eventually_exists_endRay_through (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W)
    (H : FiniteHorn g) (d : ℕ → ℝ) (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    {b : ℝ} :
    ∀ᶠ i in Filter.atTop, ∀ w : W,
      dist (w : UniformSpace.Completion W) H.endpoint ≤ b * d i →
      ∃ γ : EndRay H.endpoint,
        γ.point (dist (w : UniformSpace.Completion W) H.endpoint) = w ∧
        γ.length = dist (w : UniformSpace.Completion W) H.endpoint := by
  obtain ⟨j, hrays⟩ := intrinsic_rays_subend g H
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H j
  have hbd : ∀ᶠ i in Filter.atTop, b * d i < delta := by
    have h0 : Filter.Tendsto (fun i => b * d i) Filter.atTop (nhds 0) := by
      simpa using hzero.const_mul b
    exact h0.eventually (eventually_lt_nhds hdelta)
  filter_upwards [hbd] with i hi w hw
  have hx : w ∈ H.subend j := hball w (lt_of_le_of_lt hw hi)
  obtain ⟨a, ha⟩ := hrays w hx
  have hlen : a.length = dist (w : UniformSpace.Completion W) H.endpoint := by
    rw [← ha]
    exact (a.radial a.length ⟨a.length_pos, le_rfl⟩).symm
  exact ⟨a, by rw [← hlen]; exact ha, hlen⟩

omit [SigmaCompactSpace W] in
theorem finiteHorn_isCompact_scaled_radial_annulus (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W)
    (H : FiniteHorn g) (ray : EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length) (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ i in Filter.atTop, IsCompact {w : W |
      a ≤ dist (w : UniformSpace.Completion W) H.endpoint / d i ∧
      dist (w : UniformSpace.Completion W) H.endpoint / d i ≤ b} := by
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H 0
  let r : ℝ := delta / 2
  have hr : 0 < r := half_pos hdelta
  have hsub : Metric.closedBall H.endpoint r ⊆
      closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend 0) := by
    intro z hz
    change dist z H.endpoint ≤ delta / 2 at hz
    refine Metric.mem_closure_iff.mpr ?_
    intro eta heta
    obtain ⟨x, hx⟩ := (UniformSpace.Completion.denseRange_coe (α := W)).exists_dist_lt z
      (lt_min heta (half_pos hdelta))
    have hxd : dist (x : UniformSpace.Completion W) z < delta / 2 := by
      rw [dist_comm]
      exact hx.trans_le (min_le_right _ _)
    have hxend : dist (x : UniformSpace.Completion W) H.endpoint < delta := by
      have htri := dist_triangle (x : UniformSpace.Completion W) z H.endpoint
      linarith
    exact ⟨(x : UniformSpace.Completion W), ⟨x, hball x hxend, rfl⟩,
      hx.trans_le (min_le_left _ _)⟩
  have hcompactBall : IsCompact (Metric.closedBall H.endpoint r) :=
    (finiteHorn_isCompact_closure_subend g H 0).of_isClosed_subset Metric.isClosed_closedBall hsub
  have hev : ∀ᶠ i in Filter.atTop, b * d i ≤ r := by
    have h0 : Filter.Tendsto (fun i => b * d i) Filter.atTop (nhds 0) := by
      simpa using hzero.const_mul b
    exact (h0.eventually (eventually_lt_nhds hr)).mono (fun i hi => hi.le)
  refine hev.mono (fun i hi => ?_)
  have hc : 0 < d i := (hd i).1
  let S : Set (UniformSpace.Completion W) :=
    {z | a * d i ≤ dist z H.endpoint ∧ dist z H.endpoint ≤ b * d i}
  have hcont : Continuous (fun z : UniformSpace.Completion W => dist z H.endpoint) :=
    continuous_id.dist continuous_const
  have hSclosed : IsClosed S :=
    (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hSsub : S ⊆ Metric.closedBall H.endpoint r := by
    intro z hz
    change dist z H.endpoint ≤ r
    exact hz.2.trans hi
  have hScompact : IsCompact S := hcompactBall.of_isClosed_subset hSclosed hSsub
  have hSrange : S ⊆ range (fun x : W => (x : UniformSpace.Completion W)) := by
    intro z hz
    have hpos : 0 < dist z H.endpoint := lt_of_lt_of_le (mul_pos ha hc) hz.1
    refine mem_range_of_mem_closure_subend g H 0 (hsub (hSsub hz)) ?_
    intro heq
    rw [heq, dist_self] at hpos
    exact lt_irrefl 0 hpos
  have hpre : IsCompact ((fun x : W => (x : UniformSpace.Completion W)) ⁻¹' S) :=
    ((UniformSpace.Completion.isUniformInducing_coe W).isInducing.isCompact_preimage_iff
      hSrange).mpr hScompact
  have hset : {w : W | a ≤ dist (w : UniformSpace.Completion W) H.endpoint / d i ∧
      dist (w : UniformSpace.Completion W) H.endpoint / d i ≤ b} =
      (fun x : W => (x : UniformSpace.Completion W)) ⁻¹' S := by
    ext w
    change (a ≤ dist (w : UniformSpace.Completion W) H.endpoint / d i ∧
        dist (w : UniformSpace.Completion W) H.endpoint / d i ≤ b) ↔
      (a * d i ≤ dist (w : UniformSpace.Completion W) H.endpoint ∧
        dist (w : UniformSpace.Completion W) H.endpoint ≤ b * d i)
    exact ⟨fun h => ⟨(le_div_iff₀ hc).mp h.1, (div_le_iff₀ hc).mp h.2⟩,
      fun h => ⟨(le_div_iff₀ hc).mpr h.1, (div_le_iff₀ hc).mpr h.2⟩⟩
  rw [hset]
  exact hpre

end DifferentialGeometry.Geometry.Neck.FiniteHorn

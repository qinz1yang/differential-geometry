module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.Rays
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornIntrinsic
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRayRegularity
public import DifferentialGeometry.Geometry.Neck.FiniteHornLimitPoint

public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem subend_contains_ball {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g)
    (d : ℕ → ℝ) (hzero : Filter.Tendsto d Filter.atTop (nhds 0)) (e : ℝ) :
    ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 - e) * d i} ⊆ H.subend j := by
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H 0
  have hlim : Filter.Tendsto (fun i => (1 - e) * d i) Filter.atTop (nhds 0) := by
    simpa using hzero.const_mul (1 - e)
  filter_upwards [hlim.eventually (eventually_lt_nhds hdelta)] with i hi
  exact ⟨0, fun x hx => hball x (lt_trans hx hi)⟩

omit [SigmaCompactSpace W] in
theorem subend_inside_ball {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g)
    (d : ℕ → ℝ) {e : ℝ} (he : 0 < e) (i : ℕ) (hdi : 0 < d i) :
    ∃ j : ℕ, H.subend j ⊆
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + e) * d i} := by
  obtain ⟨j, hj⟩ := finiteHorn_subend_radial_small g H
    (eta := (1 + e) * d i) (mul_pos (by linarith only [he]) hdi)
  exact ⟨j, fun x hx => hj x hx⟩

omit [SigmaCompactSpace W] in
theorem not_unrestricted_subend_radial_nesting {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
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
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g) (i : ℕ)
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

theorem finiteHorn_eventually_exists_endRay_through (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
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
theorem finiteHorn_isCompact_scaled_radial_annulus (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [SigmaCompactSpace W] in
private theorem geodesics_eqOn_of_common_germ
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) {f h : ℝ → W} {L q : ℝ}
    (hq : q ∈ Ioo 0 L)
    (hf : Geodesic.Equation.IsGeodesicOn g f (Ioo 0 L))
    (hh : Geodesic.Equation.IsGeodesicOn g h (Ioo 0 L))
    (hfc : ContinuousOn f (Ioo 0 L)) (hhc : ContinuousOn h (Ioo 0 L))
    (hgerm : f =ᶠ[𝓝 q] h) : EqOn f h (Ioo 0 L) :=
  Geodesic.Equation.IsGeodesicOn.eqOn_of_eventuallyEq g isOpen_Ioo isPreconnected_Ioo
    hf hh hfc hhc hq hgerm

theorem endRay_unique_inward
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint, ∀ t : ℝ,
      0 < t → t < min a.length d → t ≤ b.length → a.point t = b.point t →
      ∀ s ∈ Ioc 0 t, a.point s = b.point s := by
  obtain ⟨d, hd, hregular⟩ := DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.endRay_smooth_geodesic g H
  refine ⟨d, hd, ?_⟩
  intro a b t ht htd htb hcontact
  have hta : t < a.length := htd.trans_le (min_le_left _ _)
  let c : EndRay H.endpoint :=
    DifferentialGeometry.Geometry.EndRay.splice a b ⟨ht, hta.le⟩ htb hcontact
  obtain ⟨haSmooth, haGeo⟩ := hregular a
  obtain ⟨hcSmooth, hcGeo⟩ := hregular c
  let L : ℝ := min a.length d
  let q : ℝ := (t + L) / 2
  have htq : t < q := by dsimp only [q]; linarith
  have hqL : q < L := by dsimp only [q]; linarith
  have hq : q ∈ Ioo 0 L := ⟨ht.trans htq, hqL⟩
  have hgerm : c.point =ᶠ[𝓝 q] a.point := by
    filter_upwards [isOpen_Ioi.mem_nhds htq] with s hs
    change (if s ≤ t then b.point s else a.point s) = a.point s
    exact ite_eq_right (not_le_of_gt hs)
  have heq : EqOn c.point a.point (Ioo 0 L) :=
    geodesics_eqOn_of_common_germ g hq hcGeo haGeo hcSmooth.continuousOn haSmooth.continuousOn hgerm
  intro s hs
  have hsL : s ∈ Ioo 0 L := ⟨hs.1, hs.2.trans_lt htd⟩
  have h := heq hsL
  change (if s ≤ t then b.point s else a.point s) = a.point s at h
  simpa only [ite_eq_left hs.2] using h.symm

omit [SigmaCompactSpace W] in
theorem twoScale_lower_bound {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Tendsto d atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 := by
  obtain ⟨c, hc, hlower⟩ := H.curvature_distance_lower
  obtain ⟨delta, hdelta, hball⟩ := Comparison.Ends.FiniteHorn.finiteHorn_ball_subset_subend g H 0
  refine ⟨c, hc, ?_⟩
  filter_upwards [(tendsto_order.1 hzero).2 delta hdelta] with i hi
  have hmem : ray.point (d i) ∈ H.subend 0 := by
    apply hball
    rw [ray.radial (d i) (hd i)]
    exact hi
  simpa only [ray.radial (d i) (hd i)] using hlower (ray.point (d i)) hmem

omit [SigmaCompactSpace W] in
theorem twoScale_comparison_of_upper_bound {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Tendsto d atTop (nhds 0))
    (hupper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      metricScalarAt g (ray.point (d i)) * d i ^ 2 ≤ C) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ i in atTop,
      c ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 ∧
      metricScalarAt g (ray.point (d i)) * d i ^ 2 ≤ C := by
  obtain ⟨c, hc, hlower⟩ := twoScale_lower_bound H ray d hd hzero
  obtain ⟨C, hC, hupper⟩ := hupper
  refine ⟨c, max C c, hc, le_max_right _ _, ?_⟩
  filter_upwards [hlower, hupper] with i hli hhi
  exact ⟨hli, hhi.trans (le_max_left _ _)⟩

omit [SigmaCompactSpace W] in
theorem exists_tendsto_curvature_radial_scale
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Ioc 0 ray.length) (hzero : Tendsto d atTop (𝓝 0))
    {B : ℝ} (hupper : ∀ᶠ i in atTop,
      metricScalarAt g (ray.point (d i)) * d i ^ 2 ≤ B) :
    ∃ (rho : ℕ → ℕ) (lambda : ℝ), StrictMono rho ∧ 0 < lambda ∧ lambda ≤ Real.sqrt B ∧
      Tendsto (fun i => Real.sqrt
        (metricScalarAt g (ray.point (d (rho i))) * d (rho i) ^ 2)) atTop (𝓝 lambda) := by
  obtain ⟨c, hc, hlower⟩ := twoScale_lower_bound H ray d hd hzero
  have hmem : ∀ᶠ i in atTop,
      metricScalarAt g (ray.point (d i)) * d i ^ 2 ∈ Icc c B := hlower.and hupper
  obtain ⟨q, hq, rho, hrho, hlim⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  exact ⟨rho, Real.sqrt q, hrho, Real.sqrt_pos.mpr (hc.trans_le hq.1),
    Real.sqrt_le_sqrt hq.2, Real.continuous_sqrt.continuousAt.tendsto.comp hlim⟩

omit [SigmaCompactSpace W] in
theorem metricScalarAt_tendsto_atTop_of_tendsto_endpoint
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g)
    {α : Type v} {l : Filter α} {w : α → W}
    (hw : Filter.Tendsto (fun i => (w i : UniformSpace.Completion W)) l (nhds H.endpoint)) :
    Filter.Tendsto (fun i => metricScalarAt g (w i)) l Filter.atTop := by
  refine Filter.tendsto_atTop.2 ?_
  intro C
  obtain ⟨j, hj⟩ := H.curvature_diverges C
  obtain ⟨δ, hδ, hball⟩ := finiteHorn_ball_subset_subend g H j
  filter_upwards [hw.eventually (Metric.ball_mem_nhds H.endpoint hδ)] with i hi
  exact (hj _ (hball _ hi)).le

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.EndRay.metricScalarAt_tendsto_atTop
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g) (a : EndRay H.endpoint)
    {α : Type v} {l : Filter α} {d : α → ℝ}
    (hd : ∀ᶠ i in l, d i ∈ Set.Ioc 0 a.length)
    (hzero : Filter.Tendsto d l (nhds 0)) :
    Filter.Tendsto (fun i => metricScalarAt g (a.point (d i))) l Filter.atTop := by
  apply metricScalarAt_tendsto_atTop_of_tendsto_endpoint H
  apply Metric.tendsto_nhds.2
  intro δ hδ
  filter_upwards [hd, hzero.eventually (eventually_lt_nhds hδ)] with i hi hsmall
  rw [a.radial (d i) hi]
  exact hsmall

attribute [local instance] FiniteHorn.ambientMetric

omit [SigmaCompactSpace W] in
theorem not_continuousAt_ambient_scalar_extension
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g)
    (f : H.ambient → ℝ) (j : ℕ)
    (hscalar : ∀ w ∈ H.subend j, f (H.inclusion w) = metricScalarAt g w) :
    ¬ ContinuousAt f H.ambientEnd := by
  intro hcont
  let d : ℕ → ℝ := fun i => H.axial.length / ((i : ℝ) + 1)
  have hd : ∀ i, d i ∈ Set.Ioc 0 H.axial.length := by
    intro i
    dsimp [d]
    constructor
    · exact div_pos H.axial.length_pos (by positivity)
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
      nlinarith [H.axial.length_pos, (show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i)]
  have hzero : Filter.Tendsto d Filter.atTop (nhds 0) := by
    simpa [d, div_eq_mul_inv, mul_comm, mul_left_comm] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul H.axial.length
  have hpoint : Filter.Tendsto
      (fun i => H.inclusion (H.axial.point (d i)))
      Filter.atTop (nhds H.ambientEnd) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [hzero.eventually (eventually_lt_nhds hδ)] with i hi
    rw [H.ambient_axial (d i) (hd i)]
    exact hi
  have hmem : ∀ᶠ i in Filter.atTop, H.axial.point (d i) ∈ H.subend j := by
    obtain ⟨δ, hδ, _, htail⟩ := H.cofinal_axial j
    filter_upwards [hzero.eventually (eventually_lt_nhds hδ)] with i hi
    exact htail _ ⟨(hd i).1, hi.le⟩
  have hlarge := (H.axial.metricScalarAt_tendsto_atTop H (Filter.Eventually.of_forall hd)
    hzero).eventually_gt_atTop (f H.ambientEnd + 1)
  have hsmall := (hcont.tendsto.comp hpoint).eventually
    (eventually_lt_nhds (show f H.ambientEnd < f H.ambientEnd + 1 by linarith))
  obtain ⟨i, hi, hsc, hmemi⟩ := (hlarge.and (hsmall.and hmem)).exists
  change f (H.inclusion (H.axial.point (d i))) < f H.ambientEnd + 1 at hsc
  rw [hscalar _ hmemi] at hsc
  exact (not_lt_of_ge hi.le) hsc

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornIntrinsicRays
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRadial
public import DifferentialGeometry.Geometry.Comparison.Ends.Shortcut
public import DifferentialGeometry.Geometry.Comparison.Ends.Rays
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Neck.FiniteHornLimitPoint
public import DifferentialGeometry.Topology.MetricSpace.MinimizingHull
public import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
public import DifferentialGeometry.Geometry.Metric.Distance.PathLength

public section

set_option autoImplicit false
noncomputable section
open Filter Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem pathELength_add_metricPathELength (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (gamma : ℝ → W) {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    metricPathELength g gamma a s + metricPathELength g gamma s b =
      metricPathELength g gamma a b := by
  let : RiemannianBundle (fun x : W => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_add has hsb

private theorem FiniteHorn.finiteHorn_mem_range_of_mem_closure_subend (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (H : Comparison.Ends.FiniteHorn g) (i : ℕ) {z : UniformSpace.Completion W}
    (hz : z ∈ closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i))
    (hne : z ≠ H.endpoint) : z ∈ range (fun x : W => (x : UniformSpace.Completion W)) := by
  have hd : 0 < dist z H.endpoint := dist_pos.mpr hne
  obtain ⟨j, hsmall⟩ := Comparison.Ends.FiniteHorn.finiteHorn_subend_radial_small g H (half_pos hd)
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

private theorem FiniteHorn.finiteHorn_isCompact_radial_annulus (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (H : Comparison.Ends.FiniteHorn g) (i : ℕ) {a : ℝ} (ha : 0 < a) :
    IsCompact {x : W |
      (x : UniformSpace.Completion W) ∈
        closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) ∧
      a ≤ dist (x : UniformSpace.Completion W) H.endpoint} := by
  let A : Set (UniformSpace.Completion W) :=
    closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) ∩
      {z | a ≤ dist z H.endpoint}
  have hclosed : IsClosed {z : UniformSpace.Completion W | a ≤ dist z H.endpoint} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hA : IsCompact A := (Comparison.Ends.FiniteHorn.finiteHorn_isCompact_closure_subend g H i).inter_right hclosed
  have hArange : A ⊆ range (fun x : W => (x : UniformSpace.Completion W)) := by
    intro z hz
    apply _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finiteHorn_mem_range_of_mem_closure_subend g H i hz.1
    intro heq
    have hlow : a ≤ dist z H.endpoint := hz.2
    rw [heq, dist_self] at hlow
    exact (not_le_of_gt ha) hlow
  change IsCompact ((fun x : W => (x : UniformSpace.Completion W)) ⁻¹' A)
  exact ((UniformSpace.Completion.isUniformInducing_coe W).isInducing.isCompact_preimage_iff
    hArange).mpr hA

variable [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem FiniteHorn.exists_compact_near_minimizing_hull
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g) (i : ℕ)
    {A B : Set W} (hA : IsCompact A) (hB : IsCompact B)
    (hgap : ∀ x ∈ A, ∀ y ∈ B,
      dist x y < dist (x : UniformSpace.Completion W) H.endpoint +
        dist (y : UniformSpace.Completion W) H.endpoint) :
    ∃ eps : ℝ, 0 < eps ∧ ∃ K : Set W, IsCompact K ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ H.subend i,
        dist x z + dist z y ≤ dist x y + eps → z ∈ K := by
  exact DifferentialGeometry.Topology.exists_compact_near_minimizing_hull
    H.endpoint (H.subend i) (fun a ha => by
      simpa only [DifferentialGeometry.Topology.completion_coe_mem_closure_image_iff]
        using Comparison.Ends.FiniteHorn.finiteHorn_isCompact_radial_annulus g H i ha)
    hA hB hgap

theorem exists_finiteHorn_deep_minimizer_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ i : ℕ, ∃ j : ℕ, closure (H.subend j) ⊆ H.subend i ∧
        ∀ x ∈ H.subend j, ∀ y ∈ H.subend j,
        ∃ gamma : ℝ → W, gamma 0 = x ∧ gamma 1 = y ∧
          ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ gamma ∧
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend i) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist (gamma s) (gamma t) = |s - t| * dist x y := by
  obtain ⟨H₀, hH₀, hsave⟩ := DifferentialGeometry.Geometry.Comparison.exists_no_endpoint_shortcut_depth (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth i
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 W := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) := inferInstance
  obtain ⟨d, hd, hrays⟩ := _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.exists_intrinsic_endRay_near_endpoint g H
  obtain ⟨delta, hdelta, hball⟩ := Comparison.Ends.FiniteHorn.finiteHorn_ball_subset_subend g H i
  obtain ⟨j, hj⟩ := Comparison.Ends.FiniteHorn.finiteHorn_subend_radial_small g H (lt_min hd (by positivity : 0 < delta / 8))
  obtain ⟨k, hk⟩ := ((tendsto_order.1 H.cut_height_zero).2 _ (H.cut_height_mem i).1).exists
  have hkbuffer : closure (H.subend k) ⊆ H.subend i := by
    have hclosed : IsClosed {z : W | H.tube.height z ≤ H.cutHeight k} :=
      isClosed_le H.tube.continuous_height continuous_const
    have hsub : H.subend k ⊆ {z : W | H.tube.height z ≤ H.cutHeight k} := by
      intro z hz
      rw [H.subend_eq k] at hz
      change H.tube.height z < H.cutHeight k at hz
      exact hz.le
    intro z hz
    rw [H.subend_eq i]
    exact (closure_minimal hsub hclosed hz).trans_lt hk
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max j k, (closure_mono (hmono (le_max_right j k))).trans hkbuffer, ?_⟩
  intro x hx y hy
  replace hx := hmono (le_max_left j k) hx
  replace hy := hmono (le_max_left j k) hy
  have hxd := (hj x hx).trans_le (min_le_left _ _)
  have hyd := (hj y hy).trans_le (min_le_left _ _)
  have hxdelta : dist (x : UniformSpace.Completion W) H.endpoint < delta / 8 :=
    (hj x hx).trans_le (min_le_right _ _)
  have hydelta : dist (y : UniformSpace.Completion W) H.endpoint < delta / 8 :=
    (hj y hy).trans_le (min_le_right _ _)
  obtain ⟨a, ha⟩ := hrays x hxd
  obtain ⟨b, hb⟩ := hrays y hyd
  have haRad := a.radial a.length ⟨a.length_pos, le_rfl⟩
  have hbRad := b.radial b.length ⟨b.length_pos, le_rfl⟩
  rw [ha] at haRad
  rw [hb] at hbRad
  have hstrict := hsave g H hdepth a b
  rw [ha, hb, ← haRad, ← hbRad] at hstrict
  let rx : ℝ := dist (x : UniformSpace.Completion W) H.endpoint
  let ry : ℝ := dist (y : UniformSpace.Completion W) H.endpoint
  change dist x y < rx + ry at hstrict
  let eta : ℝ := (rx + ry - dist x y) / 2
  have heta : 0 < eta := half_pos (sub_pos.mpr hstrict)
  let low : ℝ := (rx + ry - dist x y - eta) / 2
  have hlow : 0 < low := by dsimp [low, eta]; linarith
  let K : Set W := {z | (z : UniformSpace.Completion W) ∈
    closure ((fun w : W => (w : UniformSpace.Completion W)) '' H.subend i) ∧
    low ≤ dist (z : UniformSpace.Completion W) H.endpoint}
  have hK : IsCompact K := Comparison.Ends.FiniteHorn.finiteHorn_isCompact_radial_annulus g H i hlow
  have hfinite : riemannianEDistOf g x y ≠ ⊤ := by
    rw [H.edist_eq_ofReal_dist]
    exact ENNReal.ofReal_ne_top
  have htrap : ∀ gamma : ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) → gamma 0 = x → gamma 1 = y →
      metricPathELength g gamma 0 1 ≤ riemannianEDistOf g x y + ENNReal.ofReal eta →
      ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ K := by
    intro gamma hsmooth hstart hend hnear s hs
    have hleft := edistOf_le_metricPathELength g hs.1
      (hsmooth.mono (Icc_subset_Icc le_rfl hs.2))
    have hright := edistOf_le_metricPathELength g hs.2
      (hsmooth.mono (Icc_subset_Icc hs.1 le_rfl))
    rw [hstart, H.edist_eq_ofReal_dist] at hleft
    rw [hend, H.edist_eq_ofReal_dist] at hright
    have hsum := ((add_le_add hleft hright).trans_eq
      (pathELength_add_metricPathELength g gamma hs.1 hs.2)).trans hnear
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, H.edist_eq_ofReal_dist,
      ← ENNReal.ofReal_add dist_nonneg heta.le] at hsum
    have hlength : dist x (gamma s) + dist (gamma s) y ≤ dist x y + eta :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
    have htriX := dist_triangle (x : UniformSpace.Completion W)
      (gamma s : UniformSpace.Completion W) H.endpoint
    have htriY := dist_triangle (y : UniformSpace.Completion W)
      (gamma s : UniformSpace.Completion W) H.endpoint
    have htriOut := dist_triangle (gamma s : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq] at htriX htriY htriOut
    rw [dist_comm y (gamma s)] at htriY
    rw [dist_comm (gamma s) x] at htriOut
    change rx ≤ dist x (gamma s) + dist (gamma s : UniformSpace.Completion W) H.endpoint at htriX
    change ry ≤ dist (gamma s) y + dist (gamma s : UniformSpace.Completion W) H.endpoint at htriY
    change dist (gamma s : UniformSpace.Completion W) H.endpoint ≤ dist x (gamma s) + rx at htriOut
    have hradlow : low ≤ dist (gamma s : UniformSpace.Completion W) H.endpoint := by
      dsimp [low]
      linarith
    have hradup : dist (gamma s : UniformSpace.Completion W) H.endpoint < delta := by
      change rx < delta / 8 at hxdelta
      change ry < delta / 8 at hydelta
      dsimp [eta] at hlength
      linarith [dist_nonneg (x := gamma s) (y := y)]
    exact ⟨subset_closure ⟨gamma s, hball _ hradup, rfl⟩, hradlow⟩
  obtain ⟨gamma, hstart, hend, hsmooth, _hmem, _hlength, hsub⟩ :=
    Geometry.exists_smooth_minimizer_with_subinterval_lengths g hK heta hfinite htrap
  let L : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
  have hLip : LipschitzOnWith L gamma (Icc (0 : ℝ) 1) := by
    apply Geometry.lipschitzOnWith_of_subinterval_lengths (L := L) g
      (fun x y => (edist_dist x y).trans (Comparison.Ends.FiniteHorn.edist_eq_ofReal_dist g H x y).symm)
      (hsmooth.of_le (by decide)).contMDiffOn dist_nonneg le_rfl
    intro s hs t ht
    simpa only [H.edist_eq_ofReal_dist] using hsub s hs t ht
  have hfLip : LipschitzWith L (fun s : Icc (0 : ℝ) 1 => gamma s) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (lipschitzOnWith_iff_dist_le_mul.mp hLip) s s.property t t.property
  have hmetric : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (gamma s) (gamma t) = |s - t| * dist x y := by
    have hfull : dist (gamma 0) (gamma 1) = L := by rw [hstart, hend]; rfl
    have heq := Metric.dist_eq_mul_of_lipschitz_interval
      (fun s : Icc (0 : ℝ) 1 => gamma s) hfLip hfull
    intro s hs t ht
    have h := heq ⟨s, hs⟩ ⟨t, ht⟩
    change dist (gamma s) (gamma t) = dist x y * |s - t| at h
    simpa only [mul_comm] using h
  refine ⟨gamma, hstart, hend, hsmooth, ?_, hmetric⟩
  intro s hs
  apply hball
  have hdist : dist (gamma s) x ≤ dist x y := by
    have h := hmetric s hs 0 (by norm_num)
    rw [hstart, sub_zero, abs_of_nonneg hs.1] at h
    rw [h]
    exact mul_le_of_le_one_left dist_nonneg hs.2
  have htri := dist_triangle (gamma s : UniformSpace.Completion W)
    (x : UniformSpace.Completion W) H.endpoint
  rw [UniformSpace.Completion.dist_eq] at htri
  change rx < delta / 8 at hxdelta
  change ry < delta / 8 at hydelta
  change dist (gamma s : UniformSpace.Completion W) H.endpoint ≤ dist (gamma s) x + rx at htri
  linarith

omit [SigmaCompactSpace W] in
theorem FiniteHorn.deep_minimizers_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g)
    (hsave : ∀ a b : Geometry.EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∀ i : ℕ, ∃ j : ℕ, closure (H.subend j) ⊆ H.subend i ∧
        ∀ x ∈ H.subend j, ∀ y ∈ H.subend j,
        ∃ gamma : ℝ → W, gamma 0 = x ∧ gamma 1 = y ∧
          ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ gamma ∧
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend i) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist (gamma s) (gamma t) = |s - t| * dist x y := by
  let : LocallyCompactSpace H.tube.map.source := H.tube.map.open_source.locallyCompactSpace
  have hsource : IsSigmaCompact H.tube.map.source :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have himage := hsource.image_of_continuousOn H.tube.map.contMDiffOn_toFun.continuousOn
  rw [H.tube.map.toPartialEquiv.image_source_eq_target, H.tube.target_eq] at himage
  let : SigmaCompactSpace W := isSigmaCompact_univ_iff.mp himage
  intro i
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 W := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) := inferInstance
  obtain ⟨d, hd, hrays⟩ := _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.exists_intrinsic_endRay_near_endpoint g H
  obtain ⟨delta, hdelta, hball⟩ := Comparison.Ends.FiniteHorn.finiteHorn_ball_subset_subend g H i
  obtain ⟨j, hj⟩ := Comparison.Ends.FiniteHorn.finiteHorn_subend_radial_small g H (lt_min hd (by positivity : 0 < delta / 8))
  obtain ⟨k, hk⟩ := ((tendsto_order.1 H.cut_height_zero).2 _ (H.cut_height_mem i).1).exists
  have hkbuffer : closure (H.subend k) ⊆ H.subend i := by
    have hclosed : IsClosed {z : W | H.tube.height z ≤ H.cutHeight k} :=
      isClosed_le H.tube.continuous_height continuous_const
    have hsub : H.subend k ⊆ {z : W | H.tube.height z ≤ H.cutHeight k} := by
      intro z hz
      rw [H.subend_eq k] at hz
      change H.tube.height z < H.cutHeight k at hz
      exact hz.le
    intro z hz
    rw [H.subend_eq i]
    exact (closure_minimal hsub hclosed hz).trans_lt hk
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max j k, (closure_mono (hmono (le_max_right j k))).trans hkbuffer, ?_⟩
  intro x hx y hy
  replace hx := hmono (le_max_left j k) hx
  replace hy := hmono (le_max_left j k) hy
  have hxd := (hj x hx).trans_le (min_le_left _ _)
  have hyd := (hj y hy).trans_le (min_le_left _ _)
  have hxdelta : dist (x : UniformSpace.Completion W) H.endpoint < delta / 8 :=
    (hj x hx).trans_le (min_le_right _ _)
  have hydelta : dist (y : UniformSpace.Completion W) H.endpoint < delta / 8 :=
    (hj y hy).trans_le (min_le_right _ _)
  obtain ⟨a, ha⟩ := hrays x hxd
  obtain ⟨b, hb⟩ := hrays y hyd
  have haRad := a.radial a.length ⟨a.length_pos, le_rfl⟩
  have hbRad := b.radial b.length ⟨b.length_pos, le_rfl⟩
  rw [ha] at haRad
  rw [hb] at hbRad
  have hstrict := hsave a b
  rw [ha, hb, ← haRad, ← hbRad] at hstrict
  let rx : ℝ := dist (x : UniformSpace.Completion W) H.endpoint
  let ry : ℝ := dist (y : UniformSpace.Completion W) H.endpoint
  change dist x y < rx + ry at hstrict
  let eta : ℝ := (rx + ry - dist x y) / 2
  have heta : 0 < eta := half_pos (sub_pos.mpr hstrict)
  let low : ℝ := (rx + ry - dist x y - eta) / 2
  have hlow : 0 < low := by dsimp [low, eta]; linarith
  let K : Set W := {z | (z : UniformSpace.Completion W) ∈
    closure ((fun w : W => (w : UniformSpace.Completion W)) '' H.subend i) ∧
    low ≤ dist (z : UniformSpace.Completion W) H.endpoint}
  have hK : IsCompact K := Comparison.Ends.FiniteHorn.finiteHorn_isCompact_radial_annulus g H i hlow
  have hfinite : riemannianEDistOf g x y ≠ ⊤ := by
    rw [H.edist_eq_ofReal_dist]
    exact ENNReal.ofReal_ne_top
  have htrap : ∀ gamma : ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) → gamma 0 = x → gamma 1 = y →
      metricPathELength g gamma 0 1 ≤ riemannianEDistOf g x y + ENNReal.ofReal eta →
      ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ K := by
    intro gamma hsmooth hstart hend hnear s hs
    have hleft := edistOf_le_metricPathELength g hs.1
      (hsmooth.mono (Icc_subset_Icc le_rfl hs.2))
    have hright := edistOf_le_metricPathELength g hs.2
      (hsmooth.mono (Icc_subset_Icc hs.1 le_rfl))
    rw [hstart, H.edist_eq_ofReal_dist] at hleft
    rw [hend, H.edist_eq_ofReal_dist] at hright
    have hsum := ((add_le_add hleft hright).trans_eq
      (pathELength_add_metricPathELength g gamma hs.1 hs.2)).trans hnear
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, H.edist_eq_ofReal_dist,
      ← ENNReal.ofReal_add dist_nonneg heta.le] at hsum
    have hlength : dist x (gamma s) + dist (gamma s) y ≤ dist x y + eta :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
    have htriX := dist_triangle (x : UniformSpace.Completion W)
      (gamma s : UniformSpace.Completion W) H.endpoint
    have htriY := dist_triangle (y : UniformSpace.Completion W)
      (gamma s : UniformSpace.Completion W) H.endpoint
    have htriOut := dist_triangle (gamma s : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq] at htriX htriY htriOut
    rw [dist_comm y (gamma s)] at htriY
    rw [dist_comm (gamma s) x] at htriOut
    change rx ≤ dist x (gamma s) + dist (gamma s : UniformSpace.Completion W) H.endpoint at htriX
    change ry ≤ dist (gamma s) y + dist (gamma s : UniformSpace.Completion W) H.endpoint at htriY
    change dist (gamma s : UniformSpace.Completion W) H.endpoint ≤ dist x (gamma s) + rx at htriOut
    have hradlow : low ≤ dist (gamma s : UniformSpace.Completion W) H.endpoint := by
      dsimp [low]
      linarith
    have hradup : dist (gamma s : UniformSpace.Completion W) H.endpoint < delta := by
      change rx < delta / 8 at hxdelta
      change ry < delta / 8 at hydelta
      dsimp [eta] at hlength
      linarith [dist_nonneg (x := gamma s) (y := y)]
    exact ⟨subset_closure ⟨gamma s, hball _ hradup, rfl⟩, hradlow⟩
  obtain ⟨gamma, hstart, hend, hsmooth, _hmem, _hlength, hsub⟩ :=
    Geometry.exists_smooth_minimizer_with_subinterval_lengths g hK heta hfinite htrap
  let L : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
  have hLip : LipschitzOnWith L gamma (Icc (0 : ℝ) 1) := by
    apply Geometry.lipschitzOnWith_of_subinterval_lengths (L := L) g
      (fun x y => (edist_dist x y).trans (Comparison.Ends.FiniteHorn.edist_eq_ofReal_dist g H x y).symm)
      (hsmooth.of_le (by decide)).contMDiffOn dist_nonneg le_rfl
    intro s hs t ht
    simpa only [H.edist_eq_ofReal_dist] using hsub s hs t ht
  have hfLip : LipschitzWith L (fun s : Icc (0 : ℝ) 1 => gamma s) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (lipschitzOnWith_iff_dist_le_mul.mp hLip) s s.property t t.property
  have hmetric : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (gamma s) (gamma t) = |s - t| * dist x y := by
    have hfull : dist (gamma 0) (gamma 1) = L := by rw [hstart, hend]; rfl
    have heq := Metric.dist_eq_mul_of_lipschitz_interval
      (fun s : Icc (0 : ℝ) 1 => gamma s) hfLip hfull
    intro s hs t ht
    have h := heq ⟨s, hs⟩ ⟨t, ht⟩
    change dist (gamma s) (gamma t) = dist x y * |s - t| at h
    simpa only [mul_comm] using h
  refine ⟨gamma, hstart, hend, hsmooth, ?_, hmetric⟩
  intro s hs
  apply hball
  have hdist : dist (gamma s) x ≤ dist x y := by
    have h := hmetric s hs 0 (by norm_num)
    rw [hstart, sub_zero, abs_of_nonneg hs.1] at h
    rw [h]
    exact mul_le_of_le_one_left dist_nonneg hs.2
  have htri := dist_triangle (gamma s : UniformSpace.Completion W)
    (x : UniformSpace.Completion W) H.endpoint
  rw [UniformSpace.Completion.dist_eq] at htri
  change rx < delta / 8 at hxdelta
  change ry < delta / 8 at hydelta
  change dist (gamma s : UniformSpace.Completion W) H.endpoint ≤ dist (gamma s) x + rx at htri
  linarith

end DifferentialGeometry.Geometry.Comparison.Ends

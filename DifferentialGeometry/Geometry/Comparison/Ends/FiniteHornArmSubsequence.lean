module

public import DifferentialGeometry.Geometry.Neck.FiniteHornLimitPoint
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRadial
public import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegmentRegularity
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRayRegularity
public import DifferentialGeometry.Geometry.Geodesic.Completion
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornBarrier
public import DifferentialGeometry.Topology.MetricSpace.GeodesicCompactness

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

theorem finiteHorn_mem_range_of_mem_closure_subend (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W)
    (H : Geometry.Neck.FiniteHorn g) (i : ℕ) {z : UniformSpace.Completion W}
    (hz : z ∈ closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i))
    (hne : z ≠ H.endpoint) : z ∈ range (fun x : W => (x : UniformSpace.Completion W)) := by
  have hd : 0 < dist z H.endpoint := dist_pos.mpr hne
  obtain ⟨j, hsmall⟩ := Geometry.Neck.FiniteHorn.finiteHorn_subend_radial_small g H (half_pos hd)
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

theorem finiteHorn_isCompact_radial_annulus (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W)
    (H : Geometry.Neck.FiniteHorn g) (i : ℕ) {a : ℝ} (ha : 0 < a) :
    IsCompact {x : W |
      (x : UniformSpace.Completion W) ∈
        closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) ∧
      a ≤ dist (x : UniformSpace.Completion W) H.endpoint} := by
  let A : Set (UniformSpace.Completion W) :=
    closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) ∩
      {z | a ≤ dist z H.endpoint}
  have hclosed : IsClosed {z : UniformSpace.Completion W | a ≤ dist z H.endpoint} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hA : IsCompact A := (Geometry.Neck.FiniteHorn.finiteHorn_isCompact_closure_subend g H i).inter_right hclosed
  have hArange : A ⊆ range (fun x : W => (x : UniformSpace.Completion W)) := by
    intro z hz
    apply finiteHorn_mem_range_of_mem_closure_subend g H i hz.1
    intro heq
    have hlow : a ≤ dist z H.endpoint := hz.2
    rw [heq, dist_self] at hlow
    exact (not_le_of_gt ha) hlow
  change IsCompact ((fun x : W => (x : UniformSpace.Completion W)) ⁻¹' A)
  exact ((UniformSpace.Completion.isUniformInducing_coe W).isInducing.isCompact_preimage_iff
    hArange).mpr hA

theorem finiteHorn_exists_isCompact_closedBall_endpoint (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W)
    (H : Geometry.Neck.FiniteHorn g) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (Metric.closedBall H.endpoint r) := by
  obtain ⟨delta, hdelta, hball⟩ := Geometry.Neck.FiniteHorn.finiteHorn_ball_subset_subend g H 0
  refine ⟨delta / 2, half_pos hdelta, ?_⟩
  apply (Geometry.Neck.FiniteHorn.finiteHorn_isCompact_closure_subend g H 0).of_isClosed_subset Metric.isClosed_closedBall
  intro z hz
  change dist z H.endpoint ≤ delta / 2 at hz
  apply Metric.mem_closure_iff.mpr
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

theorem finiteHorn_lift_completion_segment
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) (i : ℕ)
    {r : ℝ} (hr : 0 < r) (x : W)
    (f : Icc (0 : ℝ) 1 → UniformSpace.Completion W)
    (hf0 : f ⟨0, by norm_num⟩ = H.endpoint) (hf1 : f ⟨1, by norm_num⟩ = x)
    (hfK : ∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i))
    (hfDist : ∀ s t, dist (f s) (f t) = r * dist s t) :
    ∃ a : DifferentialGeometry.Geometry.EndRay H.endpoint, a.length = r ∧ a.point r = x ∧
      ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) →
        (a.point (r * s) : UniformSpace.Completion W) = f s := by
  have hU : ∀ z, z ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) →
      z ≠ H.endpoint → ∃ y : W, (y : UniformSpace.Completion W) = z := by
    intro z hz hne
    obtain ⟨y, hy⟩ := Geometry.Neck.FiniteHorn.finiteHorn_mem_range_of_mem_closure_subend g H i hz hne
    exact ⟨y, hy⟩
  obtain ⟨a, haLength, haEnd, haPoint⟩ :=
    DifferentialGeometry.Geometry.EndRay.of_isometric_completionSegment
      (U := H.subend i) (e := H.endpoint) hU hr f hf0 hf1 hfK hfDist
  refine ⟨a, haLength, haEnd, ?_⟩
  intro s hs
  exact haPoint s hs

variable [SigmaCompactSpace W]

theorem finiteHorn_completion_segment_eq_endRay
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : DifferentialGeometry.Geometry.EndRay H.endpoint, ∀ r : ℝ,
      0 < r → r < min a.length d → ∀ i : ℕ,
      ∀ f : Icc (0 : ℝ) 1 → UniformSpace.Completion W,
        f ⟨0, by norm_num⟩ = H.endpoint → f ⟨1, by norm_num⟩ = a.point r →
        (∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i)) →
        (∀ s t, dist (f s) (f t) = r * dist s t) →
        ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) → f s = (a.point (r * s) : UniformSpace.Completion W) := by
  obtain ⟨d, hd, hunique⟩ := Geometry.Neck.FiniteHorn.endRay_unique_inward g H
  refine ⟨d, hd, ?_⟩
  intro a r hr hrd i f hf0 hf1 hfK hfDist
  obtain ⟨b, hbLength, hbEnd, hbPoint⟩ :=
    DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_lift_completion_segment g H i hr (a.point r) f hf0 hf1 hfK hfDist
  have hagree := hunique a b r hr hrd (by rw [hbLength]) hbEnd.symm
  intro s hs
  have hparam : r * s ∈ Ioc (0 : ℝ) r :=
    ⟨mul_pos hr hs, by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 hr.le⟩
  exact (hbPoint s hs).symm.trans (congrArg
    (fun x : W => (x : UniformSpace.Completion W)) (hagree (r * s) hparam).symm)

theorem finiteHorn_arm_subsequence_eq_endRay
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : Geometry.EndRay H.endpoint, ∀ r : ℝ,
      0 < r → r < min a.length d → ∀ i : ℕ,
      ∀ (length : ℕ → ℝ) (c : ℕ → Icc (0 : ℝ) 1 → W),
        (∀ n, 0 ≤ length n) → Tendsto length atTop (𝓝 r) →
        (∀ n s, c n s ∈ H.subend i) →
        (∀ n s t, dist (c n s) (c n t) = length n * dist s t) →
        Tendsto (fun n => (c n ⟨0, by norm_num⟩ : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) →
        (∀ n, c n ⟨1, by norm_num⟩ = a.point r) →
        ∃ phi : ℕ → ℕ, StrictMono phi ∧
          TendstoUniformly (fun n s => (c (phi n) s : UniformSpace.Completion W))
            (fun s : Icc (0 : ℝ) 1 => if (s : ℝ) = 0 then H.endpoint
              else (a.point (r * s) : UniformSpace.Completion W)) atTop := by
  obtain ⟨d, hd, hidentify⟩ := Geometry.Neck.FiniteHorn.finiteHorn_completion_segment_eq_endRay g H
  refine ⟨d, hd, ?_⟩
  intro a r hr hrd i length c hlength hlengthT hmem hdist hbase hend
  let C (n : ℕ) (s : Icc (0 : ℝ) 1) : UniformSpace.Completion W := c n s
  have hK := Geometry.Neck.FiniteHorn.finiteHorn_isCompact_closure_subend g H i
  have hCK (n : ℕ) (s : Icc (0 : ℝ) 1) :
      C n s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) :=
    subset_closure ⟨c n s, hmem n s, rfl⟩
  have hCDist (n : ℕ) (s t : Icc (0 : ℝ) 1) :
      dist (C n s) (C n t) = length n * dist s t := by
    simpa only [C, UniformSpace.Completion.dist_eq] using hdist n s t
  have hCend : Tendsto (fun n => C n ⟨1, by norm_num⟩) atTop
      (𝓝 (a.point r : UniformSpace.Completion W)) := by
    simpa only [C, hend] using
      (tendsto_const_nhds (x := (a.point r : UniformSpace.Completion W)))
  obtain ⟨f, phi, hphi, _hfcont, huniform, hf0, hf1, hfK, hfDist⟩ :=
    _root_.DifferentialGeometry.Topology.exists_uniform_limit_of_compact_lipschitz_segments
      hK hlength hlengthT C hCK hCDist hbase hCend
  have hfRay := hidentify a r hr hrd i f hf0 hf1 hfK hfDist
  have heq : f = fun s : Icc (0 : ℝ) 1 => if (s : ℝ) = 0 then H.endpoint
      else (a.point (r * s) : UniformSpace.Completion W) := by
    funext s
    by_cases hs : (s : ℝ) = 0
    · have hsz : s = ⟨0, by norm_num⟩ := Subtype.ext hs
      rw [ite_eq_left hs]
      exact (congrArg f hsz).trans hf0
    · rw [ite_eq_right hs]
      exact hfRay s (lt_of_le_of_ne s.property.1 (Ne.symm hs))
  rw [heq] at huniform
  exact ⟨phi, hphi, huniform⟩

theorem finiteHorn_two_arm_subsequence_eq_endRay
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ (a : Fin 2 → Geometry.EndRay H.endpoint) (r : Fin 2 → ℝ),
      (∀ k, 0 < r k) → (∀ k, r k < min (a k).length d) → ∀ i : ℕ,
      ∀ (length : Fin 2 → ℕ → ℝ) (c : Fin 2 → ℕ → Icc (0 : ℝ) 1 → W),
        (∀ k n, 0 ≤ length k n) → (∀ k, Tendsto (length k) atTop (𝓝 (r k))) →
        (∀ k n s, c k n s ∈ H.subend i) →
        (∀ k n s t, dist (c k n s) (c k n t) = length k n * dist s t) →
        (∀ k, Tendsto (fun n => (c k n ⟨0, by norm_num⟩ : UniformSpace.Completion W))
          atTop (𝓝 H.endpoint)) →
        (∀ k n, c k n ⟨1, by norm_num⟩ = (a k).point (r k)) →
        ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∀ k,
          TendstoUniformly (fun n s => (c k (phi n) s : UniformSpace.Completion W))
            (fun s : Icc (0 : ℝ) 1 => if (s : ℝ) = 0 then H.endpoint
              else ((a k).point (r k * s) : UniformSpace.Completion W)) atTop := by
  obtain ⟨d, hd, hsub⟩ := finiteHorn_arm_subsequence_eq_endRay g H
  refine ⟨d, hd, ?_⟩
  intro a r hr hrd i length c hlength hlengthT hmem hdist hbase hend
  obtain ⟨phi, hphi, hfirst⟩ := hsub (a 0) (r 0) (hr 0) (hrd 0) i
    (length 0) (c 0) (hlength 0) (hlengthT 0) (hmem 0) (hdist 0) (hbase 0) (hend 0)
  obtain ⟨psi, hpsi, hsecond⟩ := hsub (a 1) (r 1) (hr 1) (hrd 1) i
    (fun n => length 1 (phi n)) (fun n s => c 1 (phi n) s)
    (fun n => hlength 1 (phi n)) ((hlengthT 1).comp hphi.tendsto_atTop)
    (fun n s => hmem 1 (phi n) s) (fun n s t => hdist 1 (phi n) s t)
    ((hbase 1).comp hphi.tendsto_atTop) (fun n => hend 1 (phi n))
  refine ⟨phi ∘ psi, hphi.comp hpsi, ?_⟩
  intro k
  fin_cases k
  · exact (tendstoUniformly_iff_seq_tendstoUniformly.mp hfirst) psi hpsi.tendsto_atTop
  · exact hsecond

end DifferentialGeometry.Geometry.Neck.FiniteHorn

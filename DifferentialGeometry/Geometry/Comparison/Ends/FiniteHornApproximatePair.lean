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
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornDeepMinimizers

public section

section FiniteHornArmSubsequence

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]

theorem finiteHorn_mem_range_of_mem_closure_subend (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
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

theorem finiteHorn_isCompact_radial_annulus (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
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
    apply finiteHorn_mem_range_of_mem_closure_subend g H i hz.1
    intro heq
    have hlow : a ≤ dist z H.endpoint := hz.2
    rw [heq, dist_self] at hlow
    exact (not_le_of_gt ha) hlow
  change IsCompact ((fun x : W => (x : UniformSpace.Completion W)) ⁻¹' A)
  exact ((UniformSpace.Completion.isUniformInducing_coe W).isInducing.isCompact_preimage_iff
    hArange).mpr hA

theorem finiteHorn_exists_isCompact_closedBall_endpoint (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (H : Comparison.Ends.FiniteHorn g) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (Metric.closedBall H.endpoint r) := by
  obtain ⟨delta, hdelta, hball⟩ := Comparison.Ends.FiniteHorn.finiteHorn_ball_subset_subend g H 0
  refine ⟨delta / 2, half_pos hdelta, ?_⟩
  apply (Comparison.Ends.FiniteHorn.finiteHorn_isCompact_closure_subend g H 0).of_isClosed_subset Metric.isClosed_closedBall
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
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g) (i : ℕ)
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
    obtain ⟨y, hy⟩ := Comparison.Ends.FiniteHorn.finiteHorn_mem_range_of_mem_closure_subend g H i hz hne
    exact ⟨y, hy⟩
  obtain ⟨a, haLength, haEnd, haPoint⟩ :=
    DifferentialGeometry.Geometry.EndRay.of_isometric_completionSegment
      (U := H.subend i) (e := H.endpoint) hU hr f hf0 hf1 hfK hfDist
  refine ⟨a, haLength, haEnd, ?_⟩
  intro s hs
  exact haPoint s hs

variable [SigmaCompactSpace W]

theorem finiteHorn_completion_segment_eq_endRay
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : DifferentialGeometry.Geometry.EndRay H.endpoint, ∀ r : ℝ,
      0 < r → r < min a.length d → ∀ i : ℕ,
      ∀ f : Icc (0 : ℝ) 1 → UniformSpace.Completion W,
        f ⟨0, by norm_num⟩ = H.endpoint → f ⟨1, by norm_num⟩ = a.point r →
        (∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i)) →
        (∀ s t, dist (f s) (f t) = r * dist s t) →
        ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) → f s = (a.point (r * s) : UniformSpace.Completion W) := by
  obtain ⟨d, hd, hunique⟩ := Comparison.Ends.FiniteHorn.endRay_unique_inward g H
  refine ⟨d, hd, ?_⟩
  intro a r hr hrd i f hf0 hf1 hfK hfDist
  obtain ⟨b, hbLength, hbEnd, hbPoint⟩ :=
    DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finiteHorn_lift_completion_segment g H i hr (a.point r) f hf0 hf1 hfK hfDist
  have hagree := hunique a b r hr hrd (by rw [hbLength]) hbEnd.symm
  intro s hs
  have hparam : r * s ∈ Ioc (0 : ℝ) r :=
    ⟨mul_pos hr hs, by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 hr.le⟩
  exact (hbPoint s hs).symm.trans (congrArg
    (fun x : W => (x : UniformSpace.Completion W)) (hagree (r * s) hparam).symm)

theorem finiteHorn_arm_subsequence_eq_endRay
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g) :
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
  obtain ⟨d, hd, hidentify⟩ := Comparison.Ends.FiniteHorn.finiteHorn_completion_segment_eq_endRay g H
  refine ⟨d, hd, ?_⟩
  intro a r hr hrd i length c hlength hlengthT hmem hdist hbase hend
  let C (n : ℕ) (s : Icc (0 : ℝ) 1) : UniformSpace.Completion W := c n s
  have hK := Comparison.Ends.FiniteHorn.finiteHorn_isCompact_closure_subend g H i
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
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g) :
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

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
end

end FiniteHornArmSubsequence


section FiniteHornCommonArms

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.exists_finiteHorn_common_arms_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ outer : ℕ, ∃ target middle : ℕ,
        closure (H.subend target) ⊆ H.subend middle ∧
        closure (H.subend middle) ⊆ H.subend outer ∧
        ∀ p : Fin 2 → W, (∀ k, p k ∈ H.subend target) →
        ∃ (base : ℕ → W) (arm : Fin 2 → ℕ → ℝ → W) (length : Fin 2 → ℕ → ℝ),
          Tendsto (fun n => (base n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) ∧
          (∀ n, base n ∈ H.subend target) ∧
          (∀ k n, 0 < length k n) ∧
          (∀ k n, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (arm k n)) ∧
          (∀ k n, arm k n 0 = base n) ∧ (∀ k n, arm k n (length k n) = p k) ∧
          (∀ k n s, s ∈ Icc 0 (length k n) → arm k n s ∈ H.subend middle) ∧
          (∀ k n s, s ∈ Icc 0 (length k n) → ∀ t ∈ Icc 0 (length k n),
            dist (arm k n s) (arm k n t) = |s - t|) ∧
          (∀ k, Tendsto (length k) atTop
            (𝓝 (dist (p k : UniformSpace.Completion W) H.endpoint))) ∧
          ∀ n s, s ∈ Icc 0 (length 0 n) → ∀ t ∈ Icc 0 (length 1 n),
            ∃ c : ℝ → W, c 0 = arm 0 n s ∧ c 1 = arm 1 n t ∧
              ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ c ∧
              (∀ u ∈ Icc (0 : ℝ) 1, c u ∈ H.subend outer) ∧
              ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
                dist (c u) (c v) = |u - v| * dist (arm 0 n s) (arm 1 n t) := by
  classical
  obtain ⟨H₀, hH₀, hmin⟩ := _root_.DifferentialGeometry.Geometry.Comparison.Ends.exists_finiteHorn_deep_minimizer_depth (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth outer
  obtain ⟨middle, hmiddle, hconnect⟩ := hmin g H hdepth outer
  obtain ⟨target, htarget, harmpair⟩ := hmin g H hdepth middle
  refine ⟨target, middle, htarget, hmiddle, ?_⟩
  intro p hp
  obtain ⟨d, hd, hdL, htail⟩ := H.cofinal_axial target
  let r (k : Fin 2) : ℝ := dist (p k : UniformSpace.Completion W) H.endpoint
  have hr (k : Fin 2) : 0 < r k := dist_pos.mpr (H.endpoint_missing (p k))
  let m : ℝ := min (r 0) (r 1)
  have hm : 0 < m := lt_min (hr 0) (hr 1)
  have hmk (k : Fin 2) : m ≤ r k := by
    fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  let radius : ℝ := min d m / 2
  have hrad : 0 < radius := half_pos (lt_min hd hm)
  have hradd : radius ≤ d := by
    have h := min_le_left d m
    dsimp [radius]
    linarith
  have hradr (k : Fin 2) : radius < r k := by
    have h := min_le_right d m
    have h' := hmk k
    dsimp [radius]
    linarith
  let rho (n : ℕ) : ℝ := radius / ((n : ℝ) + 1)
  have hrho (n : ℕ) : 0 < rho n := by positivity
  have hrho_le (n : ℕ) : rho n ≤ radius := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    apply (div_le_iff₀ hden).mpr
    nlinarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hdom (n : ℕ) : rho n ∈ Ioc (0 : ℝ) H.axial.length :=
    ⟨hrho n, ((hrho_le n).trans hradd).trans hdL⟩
  let base (n : ℕ) : W := H.axial.point (rho n)
  have hbaseMem (n : ℕ) : base n ∈ H.subend target :=
    htail (rho n) ⟨hrho n, (hrho_le n).trans hradd⟩
  have hbaseRad (n : ℕ) : dist (base n : UniformSpace.Completion W) H.endpoint = rho n :=
    H.axial.radial (rho n) (hdom n)
  have hrhoT : Tendsto rho atTop (𝓝 (0 : ℝ)) := by
    simpa only [rho, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul radius
  have hbaseT : Tendsto (fun n => (base n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [hbaseRad] using hrhoT
  have hbaseNe (k : Fin 2) (n : ℕ) : base n ≠ p k := by
    intro heq
    have h := hbaseRad n
    rw [heq] at h
    have hlt := (hrho_le n).trans_lt (hradr k)
    change rho n < dist (p k : UniformSpace.Completion W) H.endpoint at hlt
    exact (ne_of_lt hlt) h.symm
  have hcurves (k : Fin 2) (n : ℕ) := harmpair (base n) (hbaseMem n) (p k) (hp k)
  choose gamma hg0 hg1 hgSmooth hgMem hgDist using hcurves
  let length (k : Fin 2) (n : ℕ) : ℝ := dist (base n) (p k)
  have hlength (k : Fin 2) (n : ℕ) : 0 < length k n := dist_pos.mpr (hbaseNe k n)
  let arm (k : Fin 2) (n : ℕ) (s : ℝ) : W := gamma k n (s / length k n)
  have hparam (k : Fin 2) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (length k n)) :
      s / length k n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 (hlength k n).le, (div_le_one (hlength k n)).mpr hs.2⟩
  have harmMem (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 (length k n)) :
      arm k n s ∈ H.subend middle := hgMem k n _ (hparam k n hs)
  have harmSmooth (k : Fin 2) (n : ℕ) : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (arm k n) :=
    (hgSmooth k n).comp (contMDiff_id.div_const (length k n))
  have harm0 (k : Fin 2) (n : ℕ) : arm k n 0 = base n := by
    simpa only [arm, zero_div] using hg0 k n
  have harmEnd (k : Fin 2) (n : ℕ) : arm k n (length k n) = p k := by
    simpa only [arm, div_self (hlength k n).ne'] using hg1 k n
  have harmDist (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 (length k n))
      (t : ℝ) (ht : t ∈ Icc 0 (length k n)) : dist (arm k n s) (arm k n t) = |s - t| := by
    change dist (gamma k n (s / length k n)) (gamma k n (t / length k n)) = |s - t|
    rw [hgDist k n _ (hparam k n hs) _ (hparam k n ht), ← sub_div]
    change |(s - t) / length k n| * length k n = |s - t|
    rw [abs_div, abs_of_pos (hlength k n), div_mul_cancel₀ _ (hlength k n).ne']
  have hlengthT (k : Fin 2) : Tendsto (length k) atTop
      (𝓝 (dist (p k : UniformSpace.Completion W) H.endpoint)) := by
    simpa only [length, UniformSpace.Completion.dist_eq, dist_comm H.endpoint] using
      hbaseT.dist (tendsto_const_nhds (x := (p k : UniformSpace.Completion W)))
  refine ⟨base, arm, length, hbaseT, hbaseMem, hlength, harmSmooth, harm0,
    harmEnd, harmMem, harmDist, hlengthT, ?_⟩
  intro n s hs t ht
  exact hconnect (arm 0 n s) (harmMem 0 n s hs) (arm 1 n t) (harmMem 1 n t ht)

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.common_arms_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (hsave : ∀ a b : Geometry.EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∀ outer : ℕ, ∃ target middle : ℕ,
        closure (H.subend target) ⊆ H.subend middle ∧
        closure (H.subend middle) ⊆ H.subend outer ∧
        ∀ p : Fin 2 → W, (∀ k, p k ∈ H.subend target) →
        ∃ (base : ℕ → W) (arm : Fin 2 → ℕ → ℝ → W) (length : Fin 2 → ℕ → ℝ),
          Tendsto (fun n => (base n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) ∧
          (∀ n, base n ∈ H.subend target) ∧
          (∀ k n, 0 < length k n) ∧
          (∀ k n, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (arm k n)) ∧
          (∀ k n, arm k n 0 = base n) ∧ (∀ k n, arm k n (length k n) = p k) ∧
          (∀ k n s, s ∈ Icc 0 (length k n) → arm k n s ∈ H.subend middle) ∧
          (∀ k n s, s ∈ Icc 0 (length k n) → ∀ t ∈ Icc 0 (length k n),
            dist (arm k n s) (arm k n t) = |s - t|) ∧
          (∀ k, Tendsto (length k) atTop
            (𝓝 (dist (p k : UniformSpace.Completion W) H.endpoint))) ∧
          ∀ n s, s ∈ Icc 0 (length 0 n) → ∀ t ∈ Icc 0 (length 1 n),
            ∃ c : ℝ → W, c 0 = arm 0 n s ∧ c 1 = arm 1 n t ∧
              ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ c ∧
              (∀ u ∈ Icc (0 : ℝ) 1, c u ∈ H.subend outer) ∧
              ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
                dist (c u) (c v) = |u - v| * dist (arm 0 n s) (arm 1 n t) := by
  classical
  intro outer
  obtain ⟨middle, hmiddle, hconnect⟩ := _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.deep_minimizers_of_endRay_dist_lt_sum g H hsave outer
  obtain ⟨target, htarget, harmpair⟩ := _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.deep_minimizers_of_endRay_dist_lt_sum g H hsave middle
  refine ⟨target, middle, htarget, hmiddle, ?_⟩
  intro p hp
  obtain ⟨d, hd, hdL, htail⟩ := H.cofinal_axial target
  let r (k : Fin 2) : ℝ := dist (p k : UniformSpace.Completion W) H.endpoint
  have hr (k : Fin 2) : 0 < r k := dist_pos.mpr (H.endpoint_missing (p k))
  let m : ℝ := min (r 0) (r 1)
  have hm : 0 < m := lt_min (hr 0) (hr 1)
  have hmk (k : Fin 2) : m ≤ r k := by
    fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  let radius : ℝ := min d m / 2
  have hrad : 0 < radius := half_pos (lt_min hd hm)
  have hradd : radius ≤ d := by
    have h := min_le_left d m
    dsimp [radius]
    linarith
  have hradr (k : Fin 2) : radius < r k := by
    have h := min_le_right d m
    have h' := hmk k
    dsimp [radius]
    linarith
  let rho (n : ℕ) : ℝ := radius / ((n : ℝ) + 1)
  have hrho (n : ℕ) : 0 < rho n := by positivity
  have hrho_le (n : ℕ) : rho n ≤ radius := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    apply (div_le_iff₀ hden).mpr
    nlinarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hdom (n : ℕ) : rho n ∈ Ioc (0 : ℝ) H.axial.length :=
    ⟨hrho n, ((hrho_le n).trans hradd).trans hdL⟩
  let base (n : ℕ) : W := H.axial.point (rho n)
  have hbaseMem (n : ℕ) : base n ∈ H.subend target :=
    htail (rho n) ⟨hrho n, (hrho_le n).trans hradd⟩
  have hbaseRad (n : ℕ) : dist (base n : UniformSpace.Completion W) H.endpoint = rho n :=
    H.axial.radial (rho n) (hdom n)
  have hrhoT : Tendsto rho atTop (𝓝 (0 : ℝ)) := by
    simpa only [rho, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul radius
  have hbaseT : Tendsto (fun n => (base n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [hbaseRad] using hrhoT
  have hbaseNe (k : Fin 2) (n : ℕ) : base n ≠ p k := by
    intro heq
    have h := hbaseRad n
    rw [heq] at h
    have hlt := (hrho_le n).trans_lt (hradr k)
    change rho n < dist (p k : UniformSpace.Completion W) H.endpoint at hlt
    exact (ne_of_lt hlt) h.symm
  have hcurves (k : Fin 2) (n : ℕ) := harmpair (base n) (hbaseMem n) (p k) (hp k)
  choose gamma hg0 hg1 hgSmooth hgMem hgDist using hcurves
  let length (k : Fin 2) (n : ℕ) : ℝ := dist (base n) (p k)
  have hlength (k : Fin 2) (n : ℕ) : 0 < length k n := dist_pos.mpr (hbaseNe k n)
  let arm (k : Fin 2) (n : ℕ) (s : ℝ) : W := gamma k n (s / length k n)
  have hparam (k : Fin 2) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (length k n)) :
      s / length k n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 (hlength k n).le, (div_le_one (hlength k n)).mpr hs.2⟩
  have harmMem (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 (length k n)) :
      arm k n s ∈ H.subend middle := hgMem k n _ (hparam k n hs)
  have harmSmooth (k : Fin 2) (n : ℕ) : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (arm k n) :=
    (hgSmooth k n).comp (contMDiff_id.div_const (length k n))
  have harm0 (k : Fin 2) (n : ℕ) : arm k n 0 = base n := by
    simpa only [arm, zero_div] using hg0 k n
  have harmEnd (k : Fin 2) (n : ℕ) : arm k n (length k n) = p k := by
    simpa only [arm, div_self (hlength k n).ne'] using hg1 k n
  have harmDist (k : Fin 2) (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 (length k n))
      (t : ℝ) (ht : t ∈ Icc 0 (length k n)) : dist (arm k n s) (arm k n t) = |s - t| := by
    change dist (gamma k n (s / length k n)) (gamma k n (t / length k n)) = |s - t|
    rw [hgDist k n _ (hparam k n hs) _ (hparam k n ht), ← sub_div]
    change |(s - t) / length k n| * length k n = |s - t|
    rw [abs_div, abs_of_pos (hlength k n), div_mul_cancel₀ _ (hlength k n).ne']
  have hlengthT (k : Fin 2) : Tendsto (length k) atTop
      (𝓝 (dist (p k : UniformSpace.Completion W) H.endpoint)) := by
    simpa only [length, UniformSpace.Completion.dist_eq, dist_comm H.endpoint] using
      hbaseT.dist (tendsto_const_nhds (x := (p k : UniformSpace.Completion W)))
  refine ⟨base, arm, length, hbaseT, hbaseMem, hlength, harmSmooth, harm0,
    harmEnd, harmMem, harmDist, hlengthT, ?_⟩
  intro n s hs t ht
  exact hconnect (arm 0 n s) (harmMem 0 n s hs) (arm 1 n t) (harmMem 1 n t ht)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end FiniteHornCommonArms


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem exists_finiteHorn_approximate_pair_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ outer : ℕ, ∃ (target middle : ℕ) (D : ℝ),
        0 < D ∧ closure (H.subend target) ⊆ H.subend middle ∧
        closure (H.subend middle) ⊆ H.subend outer ∧
        (∀ x : W, dist (x : UniformSpace.Completion W) H.endpoint < D → x ∈ H.subend target) ∧
        ∀ (a : Fin 2 → Geometry.EndRay H.endpoint) (r : Fin 2 → ℝ),
          (∀ k, 0 < r k) → (∀ k, r k < min (a k).length D) → ∀ eps : ℝ, 0 < eps →
          ∃ (p : W) (arm : Fin 2 → ℝ → W) (length : Fin 2 → ℝ),
            dist (p : UniformSpace.Completion W) H.endpoint < eps ∧ p ∈ H.subend target ∧
            (∀ k, 0 < length k) ∧ (∀ k, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (arm k)) ∧
            (∀ k, arm k 0 = p) ∧ (∀ k, arm k (length k) = (a k).point (r k)) ∧
            (∀ k s, s ∈ Icc 0 (length k) → arm k s ∈ H.subend middle) ∧
            (∀ k s, s ∈ Icc 0 (length k) → ∀ t ∈ Icc 0 (length k),
              dist (arm k s) (arm k t) = |s - t|) ∧
            (∀ k, |length k - r k| < eps) ∧
            (∀ k s, s ∈ Ioc 0 (r k) → dist (arm k (length k * (s / r k))) ((a k).point s) < eps) ∧
            ∀ s ∈ Icc 0 (length 0), ∀ t ∈ Icc 0 (length 1),
              ∃ c : ℝ → W, c 0 = arm 0 s ∧ c 1 = arm 1 t ∧
                ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ c ∧
                (∀ u ∈ Icc (0 : ℝ) 1, c u ∈ H.subend outer) ∧
                ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
                  dist (c u) (c v) = |u - v| * dist (arm 0 s) (arm 1 t) := by
  obtain ⟨H₀, hH₀, harmpairs⟩ := Comparison.Ends.exists_finiteHorn_common_arms_depth (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth outer
  obtain ⟨target, middle, htarget, hmiddle, harmpair⟩ := harmpairs g H hdepth outer
  obtain ⟨d, hd, hsub⟩ := Comparison.Ends.FiniteHorn.finiteHorn_two_arm_subsequence_eq_endRay g H
  obtain ⟨delta, hdelta, hball⟩ := Comparison.Ends.FiniteHorn.finiteHorn_ball_subset_subend g H target
  let D : ℝ := min d delta
  have hD : 0 < D := lt_min hd hdelta
  have hcapture (x : W) (hx : dist (x : UniformSpace.Completion W) H.endpoint < D) :
      x ∈ H.subend target := hball x (hx.trans_le (min_le_right _ _))
  refine ⟨target, middle, D, hD, htarget, hmiddle, hcapture, ?_⟩
  intro a r hr hrd eps heps
  have hrlen (k : Fin 2) : r k < (a k).length := (hrd k).trans_le (min_le_left _ _)
  have hrD (k : Fin 2) : r k < D := (hrd k).trans_le (min_le_right _ _)
  have hrd' (k : Fin 2) : r k < min (a k).length d :=
    lt_min (hrlen k) ((hrD k).trans_le (min_le_left _ _))
  have hp (k : Fin 2) : (a k).point (r k) ∈ H.subend target := by
    apply hcapture
    rw [(a k).radial (r k) ⟨hr k, (hrlen k).le⟩]
    exact hrD k
  obtain ⟨base, arm, length, hbaseT, hbaseMem, hlength, hsmooth, hstart, hend,
      harmMem, harmDist, hlengthT, hconnect⟩ := harmpair (fun k => (a k).point (r k)) hp
  let C (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) : W := arm k n (length k n * s)
  have hparam (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) :
      length k n * s ∈ Icc (0 : ℝ) (length k n) :=
    ⟨mul_nonneg (hlength k n).le s.property.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 (hlength k n).le⟩
  have hCMem (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) : C k n s ∈ H.subend middle :=
    harmMem k n _ (hparam k n s)
  have hCDist (k : Fin 2) (n : ℕ) (s t : Icc (0 : ℝ) 1) :
      dist (C k n s) (C k n t) = length k n * dist s t := by
    change dist (arm k n (length k n * s)) (arm k n (length k n * t)) = length k n * dist s t
    rw [harmDist k n _ (hparam k n s) _ (hparam k n t)]
    change |length k n * (s : ℝ) - length k n * (t : ℝ)| = length k n * |(s : ℝ) - t|
    rw [← mul_sub, abs_mul, abs_of_pos (hlength k n)]
  have hlengthR (k : Fin 2) : Tendsto (length k) atTop (𝓝 (r k)) := by
    simpa only [(a k).radial (r k) ⟨hr k, (hrlen k).le⟩] using hlengthT k
  have hCbase (k : Fin 2) : Tendsto
      (fun n => (C k n ⟨0, by norm_num⟩ : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    simpa only [C, mul_zero, hstart] using hbaseT
  have hCend (k : Fin 2) (n : ℕ) : C k n ⟨1, by norm_num⟩ = (a k).point (r k) := by
    simpa only [C, mul_one] using hend k n
  obtain ⟨phi, hphi, huniform⟩ := hsub a r hr hrd' middle length C
    (fun k n => (hlength k n).le) hlengthR hCMem hCDist hCbase hCend
  have hbaseSmall : ∀ᶠ n in atTop,
      dist (base (phi n) : UniformSpace.Completion W) H.endpoint < eps :=
    (hbaseT.comp hphi.tendsto_atTop).eventually (Metric.ball_mem_nhds H.endpoint heps)
  have hlengthSmall : ∀ᶠ n in atTop, ∀ k : Fin 2, |length k (phi n) - r k| < eps := by
    rw [Filter.eventually_all]
    intro k
    simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using
      ((hlengthR k).comp hphi.tendsto_atTop).eventually (Metric.ball_mem_nhds (r k) heps)
  have hclose : ∀ᶠ n in atTop, ∀ k : Fin 2, ∀ s : Icc (0 : ℝ) 1,
      dist (if (s : ℝ) = 0 then H.endpoint else ((a k).point (r k * s) : UniformSpace.Completion W))
        (C k (phi n) s : UniformSpace.Completion W) < eps := by
    rw [Filter.eventually_all]
    intro k
    exact Metric.tendstoUniformly_iff.mp (huniform k) eps heps
  obtain ⟨n, hbaseSmall, hlengthSmall, hclose⟩ := (hbaseSmall.and (hlengthSmall.and hclose)).exists
  refine ⟨base (phi n), fun k => arm k (phi n), fun k => length k (phi n),
    hbaseSmall, hbaseMem (phi n), fun k => hlength k (phi n), fun k => hsmooth k (phi n),
    fun k => hstart k (phi n), fun k => hend k (phi n),
    fun k s hs => harmMem k (phi n) s hs, fun k s hs t ht => harmDist k (phi n) s hs t ht,
    hlengthSmall, ?_, hconnect (phi n)⟩
  intro k s hs
  let z : Icc (0 : ℝ) 1 := ⟨s / r k,
    ⟨div_nonneg hs.1.le (hr k).le, (div_le_one (hr k)).mpr hs.2⟩⟩
  have hz : (z : ℝ) ≠ 0 := (div_pos hs.1 (hr k)).ne'
  have h := hclose k z
  rw [ite_eq_right hz] at h
  simpa only [C, z, mul_div_cancel₀ _ (hr k).ne', UniformSpace.Completion.dist_eq, dist_comm] using h

omit [SigmaCompactSpace W] in
theorem FiniteHorn.approximate_pair_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g)
    (hsave : ∀ a b : Geometry.EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∀ outer : ℕ, ∃ (target middle : ℕ) (D : ℝ),
        0 < D ∧ closure (H.subend target) ⊆ H.subend middle ∧
        closure (H.subend middle) ⊆ H.subend outer ∧
        (∀ x : W, dist (x : UniformSpace.Completion W) H.endpoint < D → x ∈ H.subend target) ∧
        ∀ (a : Fin 2 → Geometry.EndRay H.endpoint) (r : Fin 2 → ℝ),
          (∀ k, 0 < r k) → (∀ k, r k < min (a k).length D) → ∀ eps : ℝ, 0 < eps →
          ∃ (p : W) (arm : Fin 2 → ℝ → W) (length : Fin 2 → ℝ),
            dist (p : UniformSpace.Completion W) H.endpoint < eps ∧ p ∈ H.subend target ∧
            (∀ k, 0 < length k) ∧ (∀ k, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (arm k)) ∧
            (∀ k, arm k 0 = p) ∧ (∀ k, arm k (length k) = (a k).point (r k)) ∧
            (∀ k s, s ∈ Icc 0 (length k) → arm k s ∈ H.subend middle) ∧
            (∀ k s, s ∈ Icc 0 (length k) → ∀ t ∈ Icc 0 (length k),
              dist (arm k s) (arm k t) = |s - t|) ∧
            (∀ k, |length k - r k| < eps) ∧
            (∀ k s, s ∈ Ioc 0 (r k) → dist (arm k (length k * (s / r k))) ((a k).point s) < eps) ∧
            ∀ s ∈ Icc 0 (length 0), ∀ t ∈ Icc 0 (length 1),
              ∃ c : ℝ → W, c 0 = arm 0 s ∧ c 1 = arm 1 t ∧
                ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ c ∧
                (∀ u ∈ Icc (0 : ℝ) 1, c u ∈ H.subend outer) ∧
                ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
                  dist (c u) (c v) = |u - v| * dist (arm 0 s) (arm 1 t) := by
  let : LocallyCompactSpace H.tube.map.source := H.tube.map.open_source.locallyCompactSpace
  have hsource : IsSigmaCompact H.tube.map.source :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have himage := hsource.image_of_continuousOn H.tube.map.contMDiffOn_toFun.continuousOn
  rw [H.tube.map.toPartialEquiv.image_source_eq_target, H.tube.target_eq] at himage
  let : SigmaCompactSpace W := isSigmaCompact_univ_iff.mp himage
  intro outer
  obtain ⟨target, middle, htarget, hmiddle, harmpair⟩ :=
    Comparison.Ends.common_arms_of_endRay_dist_lt_sum g H hsave outer
  obtain ⟨d, hd, hsub⟩ := Comparison.Ends.FiniteHorn.finiteHorn_two_arm_subsequence_eq_endRay g H
  obtain ⟨delta, hdelta, hball⟩ := Comparison.Ends.FiniteHorn.finiteHorn_ball_subset_subend g H target
  let D : ℝ := min d delta
  have hD : 0 < D := lt_min hd hdelta
  have hcapture (x : W) (hx : dist (x : UniformSpace.Completion W) H.endpoint < D) :
      x ∈ H.subend target := hball x (hx.trans_le (min_le_right _ _))
  refine ⟨target, middle, D, hD, htarget, hmiddle, hcapture, ?_⟩
  intro a r hr hrd eps heps
  have hrlen (k : Fin 2) : r k < (a k).length := (hrd k).trans_le (min_le_left _ _)
  have hrD (k : Fin 2) : r k < D := (hrd k).trans_le (min_le_right _ _)
  have hrd' (k : Fin 2) : r k < min (a k).length d :=
    lt_min (hrlen k) ((hrD k).trans_le (min_le_left _ _))
  have hp (k : Fin 2) : (a k).point (r k) ∈ H.subend target := by
    apply hcapture
    rw [(a k).radial (r k) ⟨hr k, (hrlen k).le⟩]
    exact hrD k
  obtain ⟨base, arm, length, hbaseT, hbaseMem, hlength, hsmooth, hstart, hend,
      harmMem, harmDist, hlengthT, hconnect⟩ := harmpair (fun k => (a k).point (r k)) hp
  let C (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) : W := arm k n (length k n * s)
  have hparam (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) :
      length k n * s ∈ Icc (0 : ℝ) (length k n) :=
    ⟨mul_nonneg (hlength k n).le s.property.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 (hlength k n).le⟩
  have hCMem (k : Fin 2) (n : ℕ) (s : Icc (0 : ℝ) 1) : C k n s ∈ H.subend middle :=
    harmMem k n _ (hparam k n s)
  have hCDist (k : Fin 2) (n : ℕ) (s t : Icc (0 : ℝ) 1) :
      dist (C k n s) (C k n t) = length k n * dist s t := by
    change dist (arm k n (length k n * s)) (arm k n (length k n * t)) = length k n * dist s t
    rw [harmDist k n _ (hparam k n s) _ (hparam k n t)]
    change |length k n * (s : ℝ) - length k n * (t : ℝ)| = length k n * |(s : ℝ) - t|
    rw [← mul_sub, abs_mul, abs_of_pos (hlength k n)]
  have hlengthR (k : Fin 2) : Tendsto (length k) atTop (𝓝 (r k)) := by
    simpa only [(a k).radial (r k) ⟨hr k, (hrlen k).le⟩] using hlengthT k
  have hCbase (k : Fin 2) : Tendsto
      (fun n => (C k n ⟨0, by norm_num⟩ : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    simpa only [C, mul_zero, hstart] using hbaseT
  have hCend (k : Fin 2) (n : ℕ) : C k n ⟨1, by norm_num⟩ = (a k).point (r k) := by
    simpa only [C, mul_one] using hend k n
  obtain ⟨phi, hphi, huniform⟩ := hsub a r hr hrd' middle length C
    (fun k n => (hlength k n).le) hlengthR hCMem hCDist hCbase hCend
  have hbaseSmall : ∀ᶠ n in atTop,
      dist (base (phi n) : UniformSpace.Completion W) H.endpoint < eps :=
    (hbaseT.comp hphi.tendsto_atTop).eventually (Metric.ball_mem_nhds H.endpoint heps)
  have hlengthSmall : ∀ᶠ n in atTop, ∀ k : Fin 2, |length k (phi n) - r k| < eps := by
    rw [Filter.eventually_all]
    intro k
    simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using
      ((hlengthR k).comp hphi.tendsto_atTop).eventually (Metric.ball_mem_nhds (r k) heps)
  have hclose : ∀ᶠ n in atTop, ∀ k : Fin 2, ∀ s : Icc (0 : ℝ) 1,
      dist (if (s : ℝ) = 0 then H.endpoint else ((a k).point (r k * s) : UniformSpace.Completion W))
        (C k (phi n) s : UniformSpace.Completion W) < eps := by
    rw [Filter.eventually_all]
    intro k
    exact Metric.tendstoUniformly_iff.mp (huniform k) eps heps
  obtain ⟨n, hbaseSmall, hlengthSmall, hclose⟩ := (hbaseSmall.and (hlengthSmall.and hclose)).exists
  refine ⟨base (phi n), fun k => arm k (phi n), fun k => length k (phi n),
    hbaseSmall, hbaseMem (phi n), fun k => hlength k (phi n), fun k => hsmooth k (phi n),
    fun k => hstart k (phi n), fun k => hend k (phi n),
    fun k s hs => harmMem k (phi n) s hs, fun k s hs t ht => harmDist k (phi n) s hs t ht,
    hlengthSmall, ?_, hconnect (phi n)⟩
  intro k s hs
  let z : Icc (0 : ℝ) 1 := ⟨s / r k,
    ⟨div_nonneg hs.1.le (hr k).le, (div_le_one (hr k)).mpr hs.2⟩⟩
  have hz : (z : ℝ) ≠ 0 := (div_pos hs.1 (hr k)).ne'
  have h := hclose k z
  rw [ite_eq_right hz] at h
  simpa only [C, z, mul_div_cancel₀ _ (hr k).ne', UniformSpace.Completion.dist_eq, dist_comm] using h

end DifferentialGeometry.Geometry.Comparison.Ends

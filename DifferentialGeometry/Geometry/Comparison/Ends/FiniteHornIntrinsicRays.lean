module

public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRadial
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Metric.Distance.PathLength
public import DifferentialGeometry.Geometry.Metric.Distance.Completion

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

private theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_mem_range_of_mem_closure_subend
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) (i : ℕ)
    {z : UniformSpace.Completion W}
    (hz : z ∈ closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i))
    (hne : z ≠ H.endpoint) :
    z ∈ range (fun x : W => (x : UniformSpace.Completion W)) := by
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

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.lipschitzOnWith_of_subinterval_lengths
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g)
    {gamma : ℝ → W} (hsmooth : ContMDiff 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel ∞ gamma)
    {rho : ℝ} (hrho : 0 ≤ rho) {L : ℝ≥0} (hL : rho ≤ L)
    (hsub : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      metricPathELength g gamma a b = ENNReal.ofReal (b - a) * ENNReal.ofReal rho) :
    LipschitzOnWith L gamma (Icc (0 : ℝ) 1) := by
  exact Geometry.lipschitzOnWith_of_subinterval_lengths g
    (fun x y => (edist_dist x y).trans (Geometry.Neck.FiniteHorn.edist_eq_ofReal_dist g H x y).symm)
    (hsmooth.of_le (by decide)).contMDiffOn hrho hL hsub

variable [SigmaCompactSpace W]

private theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_exists_completion_segment
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < d →
      ∃ f : Icc (0 : ℝ) 1 → UniformSpace.Completion W,
        f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = H.endpoint ∧
        (∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend 0)) ∧
        ∀ s t, dist (f s) (f t) =
          dist (x : UniformSpace.Completion W) H.endpoint * dist s t := by
  classical
  let : IsManifold Topology.Manifold.ThreeSpaceModel 1 W := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : T2Space (TangentBundle Topology.Manifold.ThreeSpaceModel W) := inferInstance
  obtain ⟨d, hd, hmin⟩ := Geometry.Neck.FiniteHorn.exists_subradial_minimizer g H
  obtain ⟨delta, hdelta, htail⟩ := Geometry.Neck.FiniteHorn.finiteHorn_ball_subset_subend g H 0
  refine ⟨min d (delta / 4), lt_min hd (by positivity), ?_⟩
  intro x hx
  let r : ℝ := dist (x : UniformSpace.Completion W) H.endpoint
  have hr : 0 < r := dist_pos.mpr (H.endpoint_missing x)
  have hrd : r < d := hx.trans_le (min_le_left _ _)
  have hrdelta : r < delta / 4 := hx.trans_le (min_le_right _ _)
  let rho (n : ℕ) : ℝ := r * (n : ℝ) / ((n : ℝ) + 1)
  have hrho (n : ℕ) : 0 ≤ rho n := by positivity
  have hrhol (n : ℕ) : rho n < r := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    exact (div_lt_iff₀ hden).mpr (by nlinarith)
  have hrhot : Tendsto rho atTop (𝓝 r) := by
    simpa only [rho, mul_div_assoc, mul_one] using
      (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul r
  have hspheres (n : ℕ) : ∃ y : W, dist x y = rho n ∧
      dist (y : UniformSpace.Completion W) H.endpoint < 2 * (r - rho n) :=
    Geometry.Neck.FiniteHorn.exists_sphere_point_near_endpoint g H x (hrho n) (hrhol n)
  choose y hyDist hyEnd using hspheres
  have hcurves (n : ℕ) := hmin x hrd (y n) (by rw [hyDist n]; exact hrhol n)
  choose R hRl hRh hRc gamma hg0 hg1 hgSmooth hgMem hgLength hgSub using hcurves
  let L : ℝ≥0 := ⟨r, hr.le⟩
  have hLip (n : ℕ) : LipschitzOnWith L (gamma n) (Icc (0 : ℝ) 1) := by
    apply _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.lipschitzOnWith_of_subinterval_lengths (L := L) g H
      (hgSmooth n) (hrho n) (hrhol n).le
    intro a ha b hb
    simpa only [hyDist n] using hgSub n a ha b hb
  let c (n : ℕ) (s : ℝ) : UniformSpace.Completion W := gamma n s
  let K : Set (UniformSpace.Completion W) :=
    closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend 0)
  have hK : IsCompact K := Geometry.Neck.FiniteHorn.finiteHorn_isCompact_closure_subend g H 0
  have hc (n : ℕ) : ContinuousOn (c n) (Icc (0 : ℝ) 1) :=
    ((UniformSpace.Completion.continuous_coe W).comp (hgSmooth n).continuous).continuousOn
  have hcK (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : c n s ∈ K := by
    have hball : dist (gamma n s) x ≤ R n := hgMem n s hs
    have hnear : dist (gamma n s : UniformSpace.Completion W) H.endpoint < delta := by
      have htri := dist_triangle (gamma n s : UniformSpace.Completion W)
        (x : UniformSpace.Completion W) H.endpoint
      rw [UniformSpace.Completion.dist_eq] at htri
      change dist (gamma n s : UniformSpace.Completion W) H.endpoint ≤ dist (gamma n s) x + r at htri
      have hR : R n < r := hRh n
      linarith
    exact subset_closure ⟨gamma n s, htail _ hnear, rfl⟩
  have hcLip (n : ℕ) : LipschitzOnWith L (c n) (Icc (0 : ℝ) 1) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    simpa only [c, UniformSpace.Completion.dist_eq] using
      (lipschitzOnWith_iff_dist_le_mul.mp (hLip n)) a ha b hb
  have hc0 : Tendsto (fun n => c n 0) atTop (𝓝 (x : UniformSpace.Completion W)) := by
    simpa only [c, hg0] using (tendsto_const_nhds (x := (x : UniformSpace.Completion W)))
  have hyT : Tendsto (fun n => (y n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hgap : Tendsto (fun n => 2 * (r - rho n)) atTop (𝓝 (0 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := r)).sub hrhot).const_mul 2
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hyEnd n).le) hgap
  have hc1 : Tendsto (fun n => c n 1) atTop (𝓝 H.endpoint) := by
    simpa only [c, hg1] using hyT
  obtain ⟨f, _hf, hf0, hf1, hfK, hfDist⟩ :=
    Metric.exists_metric_segment_of_compact_lipschitz_curves hK
      (L := L) (p := (x : UniformSpace.Completion W)) (q := H.endpoint) rfl
      c hc hcK hcLip hc0 hc1
  exact ⟨f, hf0, hf1, hfK, hfDist⟩

omit [SigmaCompactSpace W] in
private theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.endRay_of_completion_segment
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) (x : W)
    (f : Icc (0 : ℝ) 1 → UniformSpace.Completion W)
    (hf0 : f ⟨0, by norm_num⟩ = x) (hf1 : f ⟨1, by norm_num⟩ = H.endpoint)
    (hfK : ∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend 0))
    (hfDist : ∀ s t, dist (f s) (f t) =
      dist (x : UniformSpace.Completion W) H.endpoint * dist s t) :
    ∃ a : Geometry.EndRay H.endpoint, a.point a.length = x := by
  classical
  let r : ℝ := dist (x : UniformSpace.Completion W) H.endpoint
  have hr : 0 < r := dist_pos.mpr (H.endpoint_missing x)
  let tau (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) : Icc (0 : ℝ) 1 :=
    ⟨1 - s / r, by
      constructor
      · exact sub_nonneg.mpr ((div_le_one hr).mpr hs.2)
      · exact sub_le_self _ (div_nonneg hs.1.le hr.le)⟩
  have htau (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      dist (f (tau s hs)) H.endpoint = s := by
    have h := hfDist (tau s hs) ⟨1, by norm_num⟩
    rw [hf1] at h
    change dist (f (tau s hs)) H.endpoint = r * |(1 - s / r) - 1| at h
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (div_nonneg hs.1.le hr.le)] at h
    simpa only [mul_div_cancel₀ _ hr.ne'] using h
  have hrealized (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      ∃ z : W, (z : UniformSpace.Completion W) = f (tau s hs) := by
    apply Geometry.Neck.FiniteHorn.finiteHorn_mem_range_of_mem_closure_subend g H 0 (hfK (tau s hs))
    intro heq
    have hd := htau s hs
    rw [heq, dist_self] at hd
    exact hs.1.ne' hd.symm
  let point (s : ℝ) : W := if hs : s ∈ Ioc (0 : ℝ) r then
      Classical.choose (hrealized s hs) else x
  have hpoint (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      (point s : UniformSpace.Completion W) = f (tau s hs) := by
    dsimp only [point]
    rw [dite_eq_left hs]
    exact Classical.choose_spec (hrealized s hs)
  let a : Geometry.EndRay H.endpoint := {
    length := r
    length_pos := hr
    point := point
    radial := by
      intro s hs
      rw [hpoint s hs]
      exact htau s hs
    minimizing := by
      intro s hs t ht
      calc
        dist (point s) (point t) =
            dist (point s : UniformSpace.Completion W) (point t : UniformSpace.Completion W) := by
              rw [UniformSpace.Completion.dist_eq]
        _ = dist (f (tau s hs)) (f (tau t ht)) := by rw [hpoint s hs, hpoint t ht]
        _ = r * |(1 - s / r) - (1 - t / r)| := hfDist _ _
        _ = |s - t| := by
          have heq : (1 - s / r) - (1 - t / r) = -(s - t) / r := by ring
          rw [heq, abs_div, abs_neg, abs_of_pos hr]
          exact mul_div_cancel₀ _ hr.ne'
  }
  refine ⟨a, ?_⟩
  have hrmem : r ∈ Ioc (0 : ℝ) r := ⟨hr, le_rfl⟩
  have htauEnd : tau r hrmem = ⟨0, by norm_num⟩ := by
    apply Subtype.ext
    simp [tau, hr.ne']
  have heq : (point r : UniformSpace.Completion W) = x := by
    rw [hpoint r hrmem, htauEnd, hf0]
  change point r = x
  exact (UniformSpace.Completion.coe_injective W) heq

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.exists_intrinsic_endRay_near_endpoint
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < d →
      ∃ a : Geometry.EndRay H.endpoint, a.point a.length = x := by
  obtain ⟨d, hd, hsegment⟩ := _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_exists_completion_segment g H
  refine ⟨d, hd, ?_⟩
  intro x hx
  obtain ⟨f, hf0, hf1, hfK, hfDist⟩ := hsegment x hx
  exact _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.endRay_of_completion_segment g H x f hf0 hf1 hfK hfDist

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood


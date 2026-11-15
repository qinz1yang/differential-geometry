module

public import Mathlib.Topology.MetricSpace.Completion
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.Rays
public import DifferentialGeometry.Geometry.Metric.Collar.TransverseShortcuts
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Comparison

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]
theorem exists_no_endpoint_shortcut_depth_uniform_in_manifold :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W]
      [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W], ∀ (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Neck.FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ a b : Geometry.EndRay H.endpoint,
        dist (a.point a.length) (b.point b.length) < a.length + b.length := by
  obtain ⟨D, hD, hshortcuts⟩ := Metric.exists_transverse_shortcuts_uniform_in_manifold.{u}
  refine ⟨4 * (D + 1), by positivity, ?_⟩
  intro W _ _ _ g H hdepth a b
  obtain ⟨w, C, F, p, G, _hcenter, hsource, hQ, ⟨cmp⟩, _hnear, haout, hbout⟩ :=
    Neck.FiniteHorn.finiteHorn_exists_inner_collar g H (a.point a.length) (b.point b.length)
      (eta := 1) (by norm_num)
  obtain ⟨s, hs, q, hq⟩ := G.endRay_meets_center g H a haout
  obtain ⟨t, ht, r, hr⟩ := G.endRay_meets_center g H b hbout
  have hlevel : ∀ z : Sphere 2, (z, (0 : ℝ)) ∈
      (univ ×ˢ Icc (-H.collarDepth) H.collarDepth : Set Neck.Cylinder) := by
    intro z
    exact ⟨mem_univ _, by constructor <;> linarith [H.collar_depth_pos]⟩
  obtain ⟨gamma, hstart, hend, hsmooth, _hmem, hlength⟩ :=
    hshortcuts W C (fun _ => C.metric 0)
      (fun _ => scaleMetric (metricScalarAt g w) hQ g) F
      (univ ×ˢ Icc (-H.collarDepth) H.collarDepth) {0}
      (⌈H.neckPrecision⁻¹⌉₊) H.neckPrecision 0 cmp rfl H.neck_precision_pos.le
      (by linarith [H.neck_precision_small]) (by simp) hsource hlevel q r
  have hdist := (edistOf_le_metricPathELength (scaleMetric (metricScalarAt g w) hQ g)
    (by norm_num : (0 : ℝ) ≤ 1) hsmooth).trans hlength
  rw [hstart, hend, edistOf_scale, H.edist_eq_ofReal_dist,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hdist
  have hreal := (ENNReal.ofReal_le_ofReal_iff hD.le).mp hdist
  have hsbound := Neck.FiniteHorn.collar_endpoint_distance_lower_bound g H hQ C F cmp
    (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos
    hsource (fun _ hz => hz) q
  have htbound := Neck.FiniteHorn.collar_endpoint_distance_lower_bound g H hQ C F cmp
    (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos
    hsource (fun _ hz => hz) r
  rw [hq, a.radial s hs] at hsbound
  rw [hr, b.radial t ht] at htbound
  have hsave : dist (F (q, 0)) (F (r, 0)) < s + t := by
    have hsqrt := Real.sqrt_pos.mpr hQ
    apply (mul_lt_mul_iff_right₀ hsqrt).mp
    nlinarith
  have hleft : dist (a.point a.length) (F (q, 0)) = a.length - s := by
    rw [hq, a.minimizing a.length ⟨a.length_pos, le_rfl⟩ s hs,
      abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have hright : dist (F (r, 0)) (b.point b.length) = b.length - t := by
    rw [hr, b.minimizing t ht b.length ⟨b.length_pos, le_rfl⟩,
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring
  have htri₁ := dist_triangle (a.point a.length) (F (q, 0)) (b.point b.length)
  have htri₂ := dist_triangle (F (q, 0)) (F (r, 0)) (b.point b.length)
  rw [hleft] at htri₁
  rw [hright] at htri₂
  linarith

theorem exists_no_endpoint_shortcut_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Neck.FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ a b : Geometry.EndRay H.endpoint,
        dist (a.point a.length) (b.point b.length) < a.length + b.length := by
  obtain ⟨H₀, hH₀, hsave⟩ := exists_no_endpoint_shortcut_depth_uniform_in_manifold
  exact ⟨H₀, hH₀, hsave W⟩


end DifferentialGeometry.Geometry.Comparison

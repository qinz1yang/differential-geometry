module

public import Mathlib.Topology.MetricSpace.Completion
public import DifferentialGeometry.Geometry.Neck.SpatialRegionBall
public import DifferentialGeometry.Topology.MetricSpace.GeodesicSeparator
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Analysis.Metric.WeightedDistance
public import DifferentialGeometry.Topology.Connected.Antipodal

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {eps : ℝ} {x : M}

theorem SpatialNeck.scalar_distance_lower_bound (nk : SpatialNeck g eps x)
    (hsmall : eps ≤ 1 / 4323) (q : UniformSpace.Completion M)
    {c : ℝ}
    (hquant : c ^ 2 ≤ metricScalarAt g x * dist q (x : UniformSpace.Completion M) ^ 2)
    {y : M} (hy : y ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hnear : dist x y ≤ c / (2 * Real.sqrt (metricScalarAt g x))) :
    (1 - 4323 * eps) * c ^ 2 / 4 ≤
      metricScalarAt g y * dist q (y : UniformSpace.Completion M) ^ 2 := by
  have hfactor : 0 ≤ 1 - 4323 * eps := by linarith only [hsmall]
  have hlow := (nk.scalar_bounds_on_image_window hy).1
  have hball : (y : UniformSpace.Completion M) ∈
      Metric.closedBall (x : UniformSpace.Completion M)
        (c / (2 * Real.sqrt (metricScalarAt g x))) := by
    rw [Metric.mem_closedBall, UniformSpace.Completion.dist_eq, dist_comm]
    exact hnear
  exact DifferentialGeometry.Analysis.Metric.mul_dist_sq_lower_of_le_on_ball
    (w := fun _ => metricScalarAt g y) (x := (x : UniformSpace.Completion M))
    (y := (y : UniformSpace.Completion M)) (q := q) (lam := metricScalarAt g x)
    (c := c) (δ := 4323 * eps) nk.Q_pos hfactor hlow hquant hball

theorem SpatialNeck.central_sphere_dist_lt_endpoint_sum (nk : SpatialNeck g eps x)
    (hmetric : ∀ y z : M, edist y z = riemannianEDistOf g y z)
    (q : UniformSpace.Completion M)
    (hquant : 196 < metricScalarAt g x * dist q (x : UniformSpace.Completion M) ^ 2)
    {y z : M} (hy : y ∈ nk.map '' (univ ×ˢ {(0 : ℝ)}))
    (hz : z ∈ nk.map '' (univ ×ˢ {(0 : ℝ)})) :
    dist (y : UniformSpace.Completion M) (z : UniformSpace.Completion M) <
      dist (y : UniformSpace.Completion M) q + dist q (z : UniformSpace.Completion M) := by
  have hQ := Real.sqrt_pos.mpr nk.Q_pos
  have hroot : 14 < Real.sqrt (metricScalarAt g x) * dist q (x : UniformSpace.Completion M) := by
    apply (sq_lt_sq₀ (by norm_num) (mul_nonneg hQ.le dist_nonneg)).mp
    rw [mul_pow, Real.sq_sqrt nk.Q_pos.le]
    norm_num only [show (14 : ℝ) ^ 2 = 196 by norm_num]
    exact hquant
  have hfar : 2 * (7 / Real.sqrt (metricScalarAt g x)) < dist (x : UniformSpace.Completion M) q := by
    rw [dist_comm, ← mul_div_assoc]
    apply (div_lt_iff₀ hQ).mpr
    linarith only [hroot]
  have hball (w : M) (hw : w ∈ nk.map '' (univ ×ˢ {(0 : ℝ)})) :
      (w : UniformSpace.Completion M) ∈ Metric.closedBall (x : UniformSpace.Completion M)
        (7 / Real.sqrt (metricScalarAt g x)) := by
    have hb := nk.central_sphere_subset_closedBall hw
    change riemannianEDistOf g x w ≤ ENNReal.ofReal (7 / Real.sqrt (metricScalarAt g x)) at hb
    rw [← hmetric, edist_dist] at hb
    rw [Metric.mem_closedBall, UniformSpace.Completion.dist_eq, dist_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  exact Metric.dist_lt_dist_add_dist_of_mem_closedBall (hball y hy) (hball z hz) hfar

theorem SpatialNeck.exists_distinct_central_sphere_points_same_radius
    (nk : SpatialNeck g eps x) (q : UniformSpace.Completion M) :
    ∃ y z : M, y ∈ nk.map '' (univ ×ˢ {(0 : ℝ)}) ∧
      z ∈ nk.map '' (univ ×ˢ {(0 : ℝ)}) ∧ y ≠ z ∧
        dist (y : UniformSpace.Completion M) q = dist (z : UniformSpace.Completion M) q := by
  have hsource (p : Sphere 2) : (p, (0 : ℝ)) ∈ nk.map.source :=
    nk.domain ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos), inv_pos.mpr nk.eps_pos⟩
  have hmap : Continuous (fun p : Sphere 2 => nk.map (p, (0 : ℝ))) :=
    nk.map.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) hsource
  have hf : Continuous (fun p : Sphere 2 =>
      dist (nk.map (p, (0 : ℝ)) : UniformSpace.Completion M) q) :=
    ((UniformSpace.Completion.continuous_coe M).comp hmap).dist continuous_const
  obtain ⟨p, hpne, hp⟩ :=
    DifferentialGeometry.Topology.Continuous.exists_eq_neg (f := fun p : Sphere 2 =>
      dist (nk.map (p, (0 : ℝ)) : UniformSpace.Completion M) q) hf
  refine ⟨nk.map (p, 0), nk.map (-p, 0), ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩,
    ⟨(-p, 0), ⟨mem_univ _, rfl⟩, rfl⟩, ?_, hp⟩
  intro heq
  exact hpne (congrArg Prod.fst
    (nk.map.toPartialEquiv.injOn (hsource p) (hsource (-p)) heq))

end DifferentialGeometry.Geometry.Neck

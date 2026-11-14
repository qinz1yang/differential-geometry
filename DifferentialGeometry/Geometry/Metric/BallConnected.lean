module

public import DifferentialGeometry.Geometry.Comparison.Geodesic.DistanceBound
public import DifferentialGeometry.Geometry.Comparison.Toponogov.EscapingRadialArms
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set _root_.Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Comparison.Toponogov
  (exists_unit_intrinsic_vector_of_pos_distance)
open DifferentialGeometry.Geometry.Collapse
  (dist_intrinsicGeodesic_le_mul riemannianEDist_toReal_eq_dist_of_isRiemannian)

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem isPreconnected_ball_of_complete (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (L : ℝ) : IsPreconnected (ball p L) := by
  refine isPreconnected_of_forall p fun y hy => ?_
  have hpL : p ∈ ball p L := mem_ball_self ((dist_nonneg).trans_lt (mem_ball'.mp hy))
  by_cases hyp : y = p
  · subst hyp
    exact ⟨{y}, singleton_subset_iff.mpr hy, rfl, rfl, isPreconnected_singleton⟩
  have hd : 0 < dist p y := dist_pos.mpr (Ne.symm hyp)
  obtain ⟨w, hw, hwend⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm p y
    (by rw [riemannianEDist_toReal_eq_dist_of_isRiemannian]; exact hd)
  rw [riemannianEDist_toReal_eq_dist_of_isRiemannian] at hwend
  set γ := intrinsicGeodesic g hEnorm p w with hγ
  have hγc : Continuous γ := intrinsicGeodesic_continuous g hEnorm p w
  refine ⟨γ '' Icc 0 (dist p y), ?_, ⟨0, ⟨le_rfl, hd.le⟩, intrinsicGeodesic_zero g hEnorm p w⟩,
    ⟨dist p y, ⟨hd.le, le_rfl⟩, hwend⟩, isPreconnected_Icc.image _ hγc.continuousOn⟩
  rintro _ ⟨t, ht, rfl⟩
  have h := dist_intrinsicGeodesic_le_mul g hEnorm p w ht.1
  rw [intrinsicGeodesic_zero, hw, Real.sqrt_one, one_mul, sub_zero] at h
  rw [mem_ball, dist_comm]
  exact h.trans_lt ((ht.2.trans_eq (dist_comm p y)).trans_lt (mem_ball.mp hy))

end DifferentialGeometry.Geometry

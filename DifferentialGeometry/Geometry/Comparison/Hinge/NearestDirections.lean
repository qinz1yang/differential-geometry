module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal
public import DifferentialGeometry.Geometry.Geodesic.DistanceBound
public import DifferentialGeometry.Geometry.Comparison.Toponogov.LowerCurvatureHinge
public import DifferentialGeometry.Geometry.Comparison.TriangleExcessAngle
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

public section

noncomputable section
open Bundle Manifold Set Real Metric
open scoped ContDiff
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Geodesic (dist_intrinsicGeodesic_le_mul)
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing (riemannianEDist_toReal_eq_dist_of_isRiemannian)

namespace DifferentialGeometry.Geometry.Comparison.Hinge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem one_add_inner_le_of_nearest_direction (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) {p x y : M} {A : Set M} {k R : ℝ} (hk : 0 < k)
    (hsec : ∀ z ∈ ball p R, SectionalBoundedBelowAt g z (-k ^ 2))
    (ha : 0 < infDist x A) (hℓ : 0 < dist x y)
    (hR : dist x p + 2 * infDist x A + dist x y < R)
    {v w : TangentSpace I x} (hvu : g.inner x v v = 1)
    (hvA : intrinsicGeodesic g hEnorm x v (infDist x A) ∈ A) (hwu : g.inner x w w = 1)
    (hwy : intrinsicGeodesic g hEnorm x w (dist x y) = y) :
    1 + g.inner x v w ≤ cosh (k * (infDist x A + dist x y)) *
      (infDist x A + dist x y - infDist y A) * (infDist x A + dist x y) /
        (infDist x A * dist x y) := by
  set a := infDist x A with ha_def
  set ℓ := dist x y with hℓ_def
  set z := intrinsicGeodesic g hEnorm x v a with hz_def
  have hxz : dist x z = a := by
    refine le_antisymm ?_ (infDist_le_dist_of_mem hvA)
    have h := dist_intrinsicGeodesic_le_mul g hEnorm x v (s := 0) (t := a) ha.le
    rwa [intrinsicGeodesic_zero, hvu, Real.sqrt_one, one_mul, sub_zero] at h
  have hminA : (riemannianEDist I x (intrinsicGeodesic g hEnorm x v a)).toReal = a := by
    rw [riemannianEDist_toReal_eq_dist_of_isRiemannian]
    exact hxz
  have hminB : (riemannianEDist I x (intrinsicGeodesic g hEnorm x w ℓ)).toReal = ℓ := by
    rw [hwy, riemannianEDist_toReal_eq_dist_of_isRiemannian]
  have hlens : ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) ℓ, ∀ y' : M,
      riemannianEDist I (intrinsicGeodesic g hEnorm x v s) y' +
        riemannianEDist I y' (intrinsicGeodesic g hEnorm x w t) =
        riemannianEDist I (intrinsicGeodesic g hEnorm x v s)
          (intrinsicGeodesic g hEnorm x w t) →
      SectionalBoundedBelowAt g y' (-k ^ 2) := by
    intro s hs t ht y' hy
    rw [← IsRiemannianManifold.out (I := I), ← IsRiemannianManifold.out (I := I),
      ← IsRiemannianManifold.out (I := I), edist_dist, edist_dist, edist_dist,
      ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ENNReal.ofReal_eq_ofReal_iff (add_nonneg dist_nonneg dist_nonneg) dist_nonneg] at hy
    have hP : dist x (intrinsicGeodesic g hEnorm x v s) ≤ s := by
      simpa only [intrinsicGeodesic_zero, hvu, Real.sqrt_one, one_mul, sub_zero] using
        dist_intrinsicGeodesic_le_mul g hEnorm x v hs.1
    have hQ : dist x (intrinsicGeodesic g hEnorm x w t) ≤ t := by
      simpa only [intrinsicGeodesic_zero, hwu, Real.sqrt_one, one_mul, sub_zero] using
        dist_intrinsicGeodesic_le_mul g hEnorm x w ht.1
    apply hsec y'
    rw [Metric.mem_ball, dist_comm]
    have h1 := dist_triangle p x (intrinsicGeodesic g hEnorm x v s)
    have h2 := dist_triangle p (intrinsicGeodesic g hEnorm x v s) y'
    have h3 := dist_triangle (intrinsicGeodesic g hEnorm x v s) x
      (intrinsicGeodesic g hEnorm x w t)
    rw [dist_comm (intrinsicGeodesic g hEnorm x v s) x] at h3
    have hy0 := dist_nonneg (x := y') (y := intrinsicGeodesic g hEnorm x w t)
    rw [dist_comm p x] at h1
    nlinarith [hs.2, ht.2]
  have hhinge :=
    hyperbolicComparisonAngle_le_arccos_inner_of_sectional_lower_bound_on_minimizing_lenses
      g hEnorm x v w hk ha hℓ hvu hwu hminA hminB hlens
  rw [hwy, riemannianEDist_toReal_eq_dist_of_isRiemannian] at hhinge
  set c := dist z y with hc_def
  have hhi : c ≤ a + ℓ := by
    have h := dist_triangle z x y
    rw [dist_comm z x, hxz] at h
    exact h
  have hlo : |a - ℓ| ≤ c := by
    have h := abs_dist_sub_le z y x
    rw [dist_comm z x, hxz, dist_comm y x] at h
    exact h
  have hrel : hyperbolicComparisonAngle k a ℓ c = comparisonAngleNegCurvature (k ^ 2) a ℓ c := by
    rw [comparisonAngleNegCurvature, ite_eq_right (pow_ne_zero 2 hk.ne'), Real.sqrt_sq hk.le]
    rfl
  rw [hrel] at hhinge
  have hcs := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt g x v w
  rw [hvu, hwu, Real.sqrt_one, mul_one] at hcs
  have hcos : g.inner x v w ≤ cos (comparisonAngleNegCurvature (k ^ 2) a ℓ c) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi
      (comparisonAngleNegCurvature_mem_Icc (k ^ 2) a ℓ c).1 (Real.arccos_le_pi _) hhinge
    rwa [Real.cos_arccos (abs_le.mp hcs).1 (abs_le.mp hcs).2] at h
  have hmodel := one_add_cos_comparisonAngle_le_excess hk.le ha hℓ hlo hhi
  have hdy : infDist y A ≤ c := by
    rw [hc_def, dist_comm]
    exact infDist_le_dist_of_mem hvA
  have hcpos : 0 < cosh (k * (a + ℓ)) := Real.cosh_pos _
  calc 1 + g.inner x v w ≤ 1 + cos (comparisonAngleNegCurvature (k ^ 2) a ℓ c) := by linarith
    _ ≤ cosh (k * (a + ℓ)) * (a + ℓ - c) * (a + ℓ) / (a * ℓ) := hmodel
    _ ≤ cosh (k * (a + ℓ)) * (a + ℓ - infDist y A) * (a + ℓ) / (a * ℓ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hcpos.le

end DifferentialGeometry.Geometry.Comparison.Hinge

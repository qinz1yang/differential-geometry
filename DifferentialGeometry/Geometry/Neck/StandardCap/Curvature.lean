module

public import DifferentialGeometry.Geometry.Curvature.Nonnegative
public import DifferentialGeometry.Geometry.Neck.ProfileEstimates
public import DifferentialGeometry.Geometry.Neck.TipCurvature
public import DifferentialGeometry.Geometry.Metric.RadialCurvature
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalLowerBounds
public import DifferentialGeometry.Geometry.Neck.PositiveComponent
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature

@[expose] public section



set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
open Set
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff InnerProductSpace Topology
namespace DifferentialGeometry.Geometry.Neck
abbrev StandardCap.Curvature.E3 := EuclideanSpace ℝ (Fin 3)

theorem metric_eventually_radial {x : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0) :
    (fun y => tangentBilinearFormToModel y (Neck.metric.inner y)) =ᶠ[𝓝 x]
      DifferentialGeometry.Geometry.Metric.radialBilinearField warpingFunction := by
  filter_upwards [eventually_ne_nhds hx] with y hy
  ext u v
  exact Neck.metric_inner_of_ne_zero hy u v

theorem metricRm04_radial {x v : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0) (hv : ⟪x, v⟫_ℝ = 0) :
    metricRm04StandardAt Neck.metric x x v v x =
      -warpingFunction ‖x‖ * deriv (deriv warpingFunction) ‖x‖ * ‖v‖ ^ 2 := by
  exact DifferentialGeometry.Geometry.Metric.metricRm04StdAt_radialBilinearField_radial Neck.metric (metric_eventually_radial hx)
    contDiff_warpingFunction hx (warpingFunction_pos (norm_pos_iff.mpr hx)).ne' hv

theorem metricRm04_tangential {x v w : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0)
    (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0) :
    metricRm04StandardAt Neck.metric x v w w v =
      warpingFunction ‖x‖ ^ 2 * (1 - deriv warpingFunction ‖x‖ ^ 2) / ‖x‖ ^ 4 *
        (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) := by
  exact DifferentialGeometry.Geometry.Metric.metricRm04StdAt_radialBilinearField_tangential Neck.metric (metric_eventually_radial hx)
    contDiff_warpingFunction hx (warpingFunction_pos (norm_pos_iff.mpr hx)).ne' hv hw

theorem metric_inner_tangential {x v : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0) (hv : ⟪x, v⟫_ℝ = 0) (w : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3) :
    Neck.metric.inner x v w = (warpingFunction ‖x‖ / ‖x‖) ^ 2 * ⟪v, w⟫_ℝ :=
  (Neck.metric_inner_of_ne_zero hx v w).trans (DifferentialGeometry.Geometry.Metric.radialBilinearField_tangential _ x w hv)

theorem sectionalCurvature_radial {x v : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0)
    (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    sectionalCurvature Neck.metric x x v = -deriv (deriv warpingFunction) ‖x‖ / warpingFunction ‖x‖ := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have ha : warpingFunction ‖x‖ ≠ 0 := (warpingFunction_pos (norm_pos_iff.mpr hx)).ne'
  calc
    _ = metricRm04StandardAt Neck.metric x x v v x /
        (Neck.metric.inner x x x * Neck.metric.inner x v v - (Neck.metric.inner x x v) ^ 2) :=
      Riemann.sectionalCurvature_eq_metricRm04StandardAt_div Neck.metric x x v
    _ = _ := by
      rw [metricRm04_radial hx hxv, Neck.metric_inner_radial, Neck.metric_inner_radial,
        metric_inner_tangential hx hxv, hxv, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      field_simp
      ring

theorem sectionalCurvature_tangential {x v w : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0)
    (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0)
    (hvw : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 ≠ 0) :
    sectionalCurvature Neck.metric x v w =
      (1 - deriv warpingFunction ‖x‖ ^ 2) / warpingFunction ‖x‖ ^ 2 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have ha : warpingFunction ‖x‖ ≠ 0 := (warpingFunction_pos (norm_pos_iff.mpr hx)).ne'
  calc
    _ = metricRm04StandardAt Neck.metric x v w w v /
        (Neck.metric.inner x v v * Neck.metric.inner x w w - (Neck.metric.inner x v w) ^ 2) :=
      Riemann.sectionalCurvature_eq_metricRm04StandardAt_div Neck.metric x v w
    _ = _ := by
      rw [metricRm04_tangential hx hv hw, metric_inner_tangential hx hv,
        metric_inner_tangential hx hw, metric_inner_tangential hx hv,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hg : (warpingFunction ‖x‖ / ‖x‖) ^ 2 * ‖v‖ ^ 2 *
          ((warpingFunction ‖x‖ / ‖x‖) ^ 2 * ‖w‖ ^ 2) -
          ((warpingFunction ‖x‖ / ‖x‖) ^ 2 * ⟪v, w⟫_ℝ) ^ 2 =
          (warpingFunction ‖x‖ / ‖x‖) ^ 4 * (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) := by ring
      rw [hg]
      field_simp

theorem sectionalCurvature_radial_nonneg {x v : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0)
    (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    0 ≤ sectionalCurvature Neck.metric x x v := by
  rw [sectionalCurvature_radial hx hv hxv]
  exact Neck.neg_deriv_deriv_warpingFunction_div_nonneg (norm_pos_iff.mpr hx)

theorem half_le_sectionalCurvature_tangential {x v w : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0)
    (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0)
    (hvw : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 ≠ 0) :
    1 / 2 ≤ sectionalCurvature Neck.metric x v w := by
  rw [sectionalCurvature_tangential hx hv hw hvw]
  exact Neck.half_le_one_sub_deriv_warpingFunction_sq_div (norm_pos_iff.mpr hx)

theorem sectionalCurvature_radial_cylindrical {x v : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3}
    (hx : transitionEnd ≤ ‖x‖) (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    sectionalCurvature Neck.metric x x v = 0 :=
  (sectionalCurvature_radial (norm_pos_iff.mp (transitionEnd_pos.trans_le hx)) hv hxv).trans
    (Neck.neg_deriv_deriv_warpingFunction_div_eq_zero_of_transitionEnd_le hx)

theorem sectionalCurvature_tangential_cylindrical {x v w : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3}
    (hx : transitionEnd ≤ ‖x‖) (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0)
    (hvw : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 ≠ 0) :
    sectionalCurvature Neck.metric x v w = 1 / 2 :=
  (sectionalCurvature_tangential (norm_pos_iff.mp (transitionEnd_pos.trans_le hx)) hv hw hvw).trans
    (Neck.one_sub_deriv_warpingFunction_sq_div_eq_half_of_transitionEnd_le hx)

theorem sectionalCurvature_radial_eq_angle {x v : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0)
    (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    sectionalCurvature Neck.metric x x v = (deriv angle ‖x‖) ^ 2 -
      Real.cot (angle ‖x‖) * deriv (deriv angle) ‖x‖ :=
  (sectionalCurvature_radial hx hv hxv).trans
    (Neck.neg_deriv_deriv_warpingFunction_div_eq_angle (norm_pos_iff.mpr hx))

theorem sectionalCurvature_tangential_eq_angle {x v w : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3} (hx : x ≠ 0)
    (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0)
    (hvw : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 ≠ 0) :
    sectionalCurvature Neck.metric x v w =
      (1 - 2 * (Real.cos (angle ‖x‖)) ^ 2 * (deriv angle ‖x‖) ^ 2) /
        (2 * (Real.sin (angle ‖x‖)) ^ 2) :=
  (sectionalCurvature_tangential hx hv hw hvw).trans
    (Neck.one_sub_deriv_warpingFunction_sq_div_eq_angle ‖x‖)

theorem metricRm04_nonneg (x u v : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3) : 0 ≤ metricRm04StandardAt Neck.metric x u v v u := by
  by_cases hx : x = 0
  · subst x
    rw [Neck.metricRm04_zero]
    apply mul_nonneg (by norm_num)
    simpa only [← pow_two, sub_nonneg] using real_inner_mul_inner_self_le u v
  · have hslope : |deriv warpingFunction ‖x‖| ≤ 1 := by
      rw [abs_of_nonneg (deriv_warpingFunction_nonneg (norm_nonneg x))]
      exact deriv_warpingFunction_le_one ‖x‖
    exact DifferentialGeometry.Geometry.Metric.metricRm04StdAt_radialBilinearField_nonneg Neck.metric (metric_eventually_radial hx)
      contDiff_warpingFunction hx (warpingFunction_pos (norm_pos_iff.mpr hx))
      (deriv_deriv_warpingFunction_nonpos (norm_nonneg x)) hslope u v

theorem hasNonnegativeSectionalCurvature_metric :
    DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature Neck.metric :=
  (DifferentialGeometry.Geometry.hasNonnegativeSectionalCurvature_iff Neck.metric).mpr metricRm04_nonneg

theorem sectionalCurvature_nonneg (x u v : DifferentialGeometry.Geometry.Neck.StandardCap.Curvature.E3) : 0 ≤ sectionalCurvature Neck.metric x u v := by
  have hd : 0 ≤ Neck.metric.inner x u u * Neck.metric.inner x v v - (Neck.metric.inner x u v) ^ 2 :=
    Riemann.sectionalCurvatureDenominator_nonneg Neck.metric x u v
  exact (div_nonneg (metricRm04_nonneg x u v) hd).trans_eq
    (Riemann.sectionalCurvature_eq_metricRm04StandardAt_div Neck.metric x u v).symm

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck.StandardCap

theorem secLower_zero_of_nonnegCone {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (h : ∀ z : M, metricAlgebraicCurvatureTensorAt g z ∈
      algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)) :
    SecLower g 0 univ := by
  intro z _ v w
  have hz := (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
    g z (by simp [ThreeSpace])).mp (h z) v w
  have hslots : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) v w w v := by
    funext i
    fin_cases i <;> rfl
  simpa only [zero_mul, metricRm04StandardAt_apply, hslots] using hz

theorem secLower_zero_of_nonnegCone_flow {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
    {tau : ℝ} (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (h : ∀ t ∈ Icc (-tau) 0, ∀ y : M, metricAlgebraicCurvatureTensorAt (g t) y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)) :
    ∀ t ∈ Icc (-tau) 0, SecLower (g t) 0 univ :=
  fun t ht => secLower_zero_of_nonnegCone (g t) (h t ht)

theorem secLower_zero_euclideanMetric (U : Set ThreeSpace) :
    SecLower (euclideanMetric (E := ThreeSpace)) 0 U := by
  intro x _ v w
  rw [DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero x]
  simp

theorem secLower_zero_scaleMetric_euclideanMetric (c : ℝ) (hc : 0 < c)
    (U : Set ThreeSpace) :
    SecLower
      (DifferentialGeometry.scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) c hc (euclideanMetric (E := ThreeSpace)))
      0 U :=
  (DifferentialGeometry.Geometry.Curvature.DimensionThree.secLower_scaleMetric_iff hc
    (euclideanMetric (E := ThreeSpace)) U).mpr
    (by simpa using secLower_zero_euclideanMetric U)

theorem secLower_scaleMetric_roundMetricSphereThree {a : ℝ} (ha : 0 < a) :
    SecLower (M := Sphere 3)
      (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ha
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))) a⁻¹ Set.univ :=
  (DimensionThree.secLower_scaleMetric_iff ha (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
    Set.univ).mpr (by
      rw [inv_mul_cancel₀ ha.ne']
      exact DifferentialGeometry.Geometry.Neck.secLower_roundMetricSphereThree)

end DifferentialGeometry.Geometry.Neck.StandardCap

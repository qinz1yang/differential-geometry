module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances
public import DifferentialGeometry.Geometry.Exponential.GaussLemma.RadialMinimizer

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Comparison.NormalCoordinates



open _root_.Metric _root_.Bundle _root_.Manifold
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Exponential.GaussLemma
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem normalChart_image_closedBall_subset_ball
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) [MetricSpace Y.M] :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : RiemannianBundle (fun x : Y.M => TangentSpace I x) :=
      ⟨Y.metric.toRiemannianMetric⟩
    letI : (x : Y.M) → InnerProductSpace ℝ (TangentSpace I x) :=
      Y.riemInner (I := I)
    ∀ (_hreal : ∀ x y : Y.M, dist x y = (riemannianEDist I x y).toReal)
      {c : Y.M} {R σ : ℝ},
      R < metricCoerciveExpRadius (I := I) Y.metric c →
      R / Real.sqrt (metricCoerciveConst (I := I) Y.metric c) < σ →
      (NormalCoordinates.normalChartAt (I := I) Y.metric c) ''
          Metric.closedBall c R ⊆ Metric.ball (0 : E) σ := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hreal c R σ hR hσ
  let : RiemannianBundle (fun x : Y.M => TangentSpace I x) :=
    ⟨Y.metric.toRiemannianMetric⟩
  let : (x : Y.M) → InnerProductSpace ℝ (TangentSpace I x) :=
    Y.riemInner (I := I)
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) Y.metric := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  rintro a ⟨q, hq, rfl⟩
  have hdist_le : dist c q ≤ R := by
    simpa [dist_comm] using (Metric.mem_closedBall.mp hq)
  have hfin : riemannianEDist I c q ≠ (⊤ : ℝ≥0∞) := by
    intro htop
    have hd0 : dist c q = 0 := by
      rw [hreal c q, htop, ENNReal.toReal_top]
    have hcq : q = c := by
      simpa [dist_comm, eq_comm, dist_eq_zero] using hd0
    subst q
    simp [riemannianEDist_self] at htop
  have hed : riemannianEDist I c q = ENNReal.ofReal (dist c q) := by
    rw [hreal c q, ENNReal.ofReal_toReal hfin]
  have hsmall : (riemannianEDist I c q).toReal <
      metricCoerciveExpRadius (I := I) Y.metric c := by
    rw [hed, ENNReal.toReal_ofReal (dist_nonneg : 0 ≤ dist c q)]
    exact lt_of_le_of_lt hdist_le hR
  obtain ⟨v, hv_target, _hv_dom, hv_len, hy_eq⟩ :=
    metricBall_subset_normalBall_of_exp (I := I) Y.metric c hEnorm hfin hsmall
  have hchart : NormalCoordinates.normalChartAt (I := I) Y.metric c q = v := by
    have hsymm : (NormalCoordinates.normalChartAt (I := I) Y.metric c).symm v = q := by
      rw [NormalCoordinates.normalChartAt_symm_apply (I := I) Y.metric c hv_target]
      exact hy_eq.symm
    rw [← hsymm]
    exact (NormalCoordinates.normalChartAt (I := I) Y.metric c).right_inv hv_target
  rw [Metric.mem_ball, dist_zero_right, hchart]
  have hcoerc : 0 < metricCoerciveConst (I := I) Y.metric c :=
    metricCoerciveConst_pos (I := I) Y.metric c
  have hsc : 0 < Real.sqrt (metricCoerciveConst (I := I) Y.metric c) :=
    Real.sqrt_pos.mpr hcoerc
  have hcle : metricCoerciveConst (I := I) Y.metric c * ‖v‖ ^ 2 ≤
      Y.metric.inner c v v :=
    metricCoerciveConst_le (I := I) Y.metric c v
  have hsqrt_le :
      Real.sqrt (metricCoerciveConst (I := I) Y.metric c) * ‖v‖ ≤
        Real.sqrt (Y.metric.inner c v v) := by
    have hrw : Real.sqrt (metricCoerciveConst (I := I) Y.metric c) * ‖v‖
        = Real.sqrt (metricCoerciveConst (I := I) Y.metric c * ‖v‖ ^ 2) := by
      rw [Real.sqrt_mul (le_of_lt hcoerc), Real.sqrt_sq (norm_nonneg v)]
    rw [hrw]
    exact Real.sqrt_le_sqrt hcle
  have hgc_le : Real.sqrt (Y.metric.inner c v v) ≤ R := by
    rw [hv_len, hed, ENNReal.toReal_ofReal (dist_nonneg : 0 ≤ dist c q)]
    exact hdist_le
  have hbound : ‖v‖ ≤ R / Real.sqrt (metricCoerciveConst (I := I) Y.metric c) := by
    rw [le_div_iff₀ hsc]
    calc ‖v‖ * Real.sqrt (metricCoerciveConst (I := I) Y.metric c)
        = Real.sqrt (metricCoerciveConst (I := I) Y.metric c) * ‖v‖ := by ring
      _ ≤ Real.sqrt (Y.metric.inner c v v) := hsqrt_le
      _ ≤ R := hgc_le
  exact lt_of_le_of_lt hbound hσ



end DifferentialGeometry.Geometry.Comparison.NormalCoordinates

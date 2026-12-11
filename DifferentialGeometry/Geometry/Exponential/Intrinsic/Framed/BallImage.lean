module

public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.BallChart

public section

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
theorem riemannianEDist_intrinsicFramedExp_le_ofReal_norm
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p : M) (z : E) :
    riemannianEDist I p (Coordinates.intrinsicFramedExp g hEnorm p z) ≤ ENNReal.ofReal ‖z‖ := by
  have hdist := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p
    (NormalCoordinates.normalFrame (I := I) g p z) (s := (0 : Real)) (t := (1 : Real)) zero_le_one
  change riemannianEDist I p
    (expMapIntrinsic (I := I) g hEnorm p (NormalCoordinates.normalFrame (I := I) g p z)) ≤
      ENNReal.ofReal ‖z‖
  rw [intrinsicGeodesic_zero (I := I) g hEnorm p (NormalCoordinates.normalFrame (I := I) g p z),
    ← expMapIntrinsic_def (I := I) g hEnorm p (NormalCoordinates.normalFrame (I := I) g p z)] at hdist
  simpa only [intrinsicGeodesic_zero, ← expMapIntrinsic_def,
    NormalCoordinates.normalFrame_sqrt, sub_zero, mul_one] using hdist

omit [CompleteSpace E] [ConnectedSpace M] in
theorem exists_intrinsicFramedExp_eq_of_riemannianEDist_ne_top
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p q : M)
    (hfin : riemannianEDist I p q ≠ ⊤) :
    ∃ z : E, Coordinates.intrinsicFramedExp g hEnorm p z = q ∧
      ‖z‖ = (riemannianEDist I p q).toReal := by
  obtain ⟨v, hvexp, hvnorm⟩ :=
    minExp_of_ne_top g hEnorm p q hfin
  let w : E := (NormalCoordinates.normalFrame (I := I) g p).symm v
  have hw : ‖w‖ = (riemannianEDist I p q).toReal := by
    rw [← NormalCoordinates.normalFrame_sqrt (I := I) g p w]
    dsimp [w]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hvnorm
  refine ⟨w, ?_, hw⟩
  have h := intrinsicFrame_apply (I := I) g hEnorm p w
  have hn : NormalCoordinates.normalFrame (I := I) g p w = v :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  exact h.trans ((congrArg (expMapIntrinsic (I := I) g hEnorm p) hn).trans hvexp)

omit [CompleteSpace E] [ConnectedSpace M] in
theorem intrinsicFramedExp_image_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p : M) {r : ℝ} :
    Coordinates.intrinsicFramedExp g hEnorm p '' Metric.ball (0 : E) r =
      Metric.eball p (ENNReal.ofReal r) := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : ‖v‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hv
    have hle : edist (Coordinates.intrinsicFramedExp g hEnorm p v) p ≤ ENNReal.ofReal ‖v‖ := by
      rw [IsRiemannianManifold.out (I := I), riemannianEDist_comm]
      exact riemannianEDist_intrinsicFramedExp_le_ofReal_norm g hEnorm p v
    exact Metric.mem_eball.mpr
      (hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg v)).2 hv'))
  · intro hq
    have hq' : riemannianEDist I p q < ENNReal.ofReal r := by
      rw [← IsRiemannianManifold.out (I := I)]
      change edist q p < ENNReal.ofReal r at hq
      simpa only [PseudoEMetricSpace.edist_comm] using hq
    obtain ⟨z, hzexp, hz⟩ :=
      exists_intrinsicFramedExp_eq_of_riemannianEDist_ne_top g hEnorm p q
        (ne_of_lt (hq'.trans ENNReal.ofReal_lt_top))
    refine ⟨z, ?_, hzexp⟩
    rw [Metric.mem_ball, dist_zero_right, hz]
    exact ENNReal.toReal_lt_of_lt_ofReal hq'

omit [CompleteSpace E] [ConnectedSpace M] in
theorem IntrinsicBallChart.image_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p : M)
    {r R : ℝ} (c : IntrinsicBallChart g hEnorm p R) (hrR : r ≤ R) :
    c.hom '' Metric.ball (0 : E) r = Metric.eball p (ENNReal.ofReal r) := by
  rw [← intrinsicFramedExp_image_ball g hEnorm p]
  exact image_congr (fun z hz => c.hom_eq (_root_.Metric.ball_subset_ball hrR hz))

end DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed

end

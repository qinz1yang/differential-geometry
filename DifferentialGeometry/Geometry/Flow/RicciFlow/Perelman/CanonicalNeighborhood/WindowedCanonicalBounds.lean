module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic
public import DifferentialGeometry.Geometry.Neck.CompactDomainVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedSourceCurvature
public import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

public section

set_option autoImplicit false
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.curvature_bound_on_canonical_domain
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 4) (hbuffer : 2 * C1 ≤ modelRadius delta)
    {y : W.model.M} (hy : y ∈ K.domain.carrier) :
    Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq S t (W.embedding y)) ≤
      sourceCurvatureBound 3 C2 * S.scalar t x := by
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hrm : W.model.rmNormSq 0 y ≤ C2 ^ 2 := by
    have hb := K.rm_bound y hy
    rw [hbase, mul_one] at hb
    change Real.sqrt (W.model.rmNormSq 0 y) ≤ C2 at hb
    have heq := Real.sq_sqrt (pointedFlow_rmNormSq_nonneg W.model 0 y)
    nlinarith [Real.sqrt_nonneg (W.model.rmNormSq 0 y)]
  have hnorm := W.source_curvature_bound_at_of_model hdelta hC2.le
    (show (0 : ℝ) ∈ Icc (-modelDepth delta) 0 from
      ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩)
    (W.canonical_domain_subset_comparison_ball K hbuffer hy) hrm
  have hbound := (Real.sqrt_le_iff).mpr ⟨(sourceCurvatureBound_pos 3 hC2.le).le, hnorm⟩
  have hscale := DifferentialGeometry.Geometry.Metric.Tensor.sqrt_normSq0S_iterCov_metricRm04_scaleMetric_sq
    (S.metric t) (Real.sqrt (S.scalar t x)) (Real.sqrt_pos.mpr W.scalar_pos) 0 (W.embedding y)
  change Real.sqrt (normSq0S
      (scaleMetric (Real.sqrt (S.scalar t x) ^ 2) (sq_pos_of_pos (Real.sqrt_pos.mpr W.scalar_pos))
        (S.metric t)) (W.embedding y) 4
      (metricRm04At
        (scaleMetric (Real.sqrt (S.scalar t x) ^ 2) (sq_pos_of_pos (Real.sqrt_pos.mpr W.scalar_pos))
          (S.metric t)) (W.embedding y))) =
    (Real.sqrt (S.scalar t x))⁻¹ ^ 2 * Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq S t (W.embedding y)) at hscale
  simp only [inv_pow, Real.sq_sqrt W.scalar_pos.le] at hscale
  simp only [rescaledMetric, parabolicTime_zero] at hbound
  rw [hscale] at hbound
  have hh := mul_le_mul_of_nonneg_left hbound W.scalar_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ W.scalar_pos.ne', one_mul] at hh
  simpa only [mul_comm] using hh

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.canonicalBounds_volume_lower_bound_of_scale
    {a b q : ℝ} {vModel vScaled vSource : ℝ≥0∞}
    (ha : 0 ≤ a) (hq : 0 < q)
    (hmodel : ENNReal.ofReal b ≤ vModel)
    (hge : ENNReal.ofReal a * vModel ≤ vScaled)
    (hscale : vScaled = ENNReal.ofReal (Real.sqrt q) ^ 3 * vSource) :
    ENNReal.ofReal (a * b / (q * Real.sqrt q)) ≤ vSource := by
  have hpow : ENNReal.ofReal (Real.sqrt q) ^ 3 =
      ENNReal.ofReal (q * Real.sqrt q) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), pow_succ, Real.sq_sqrt hq.le]
  have hchain : ENNReal.ofReal (a * b) ≤
      vSource * ENNReal.ofReal (q * Real.sqrt q) := by
    rw [ENNReal.ofReal_mul ha]
    exact (mul_le_mul' le_rfl hmodel).trans (hge.trans_eq
      (hscale.trans ((congrArg (fun c : ℝ≥0∞ => c * vSource) hpow).trans (mul_comm _ _))))
  have hsQ : 0 < q * Real.sqrt q := mul_pos hq (Real.sqrt_pos.mpr hq)
  have hne : ENNReal.ofReal (q * Real.sqrt q) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hsQ
  rw [ENNReal.ofReal_div_of_pos hsQ, ENNReal.div_le_iff hne ENNReal.ofReal_ne_top]
  exact hchain

theorem WindowedModelWitness.volume_lower_bound_on_canonical_domain
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eps C1 C2 W.model.basepoint 0)
    (hbuffer : 2 * C1 ≤ modelRadius delta) (hv : K.alternative.requiresVolume) :
    ENNReal.ofReal (Real.sqrt ((1 - delta) ^ 3) * C2⁻¹ /
        (S.scalar t x * Real.sqrt (S.scalar t x))) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (S.metric t) (W.embedding '' K.domain.carrier) := by
  let gm := W.model.S.metric 0
  let V := riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) gm W.model.basepoint (modelRadius delta)
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hr : K.radius ≤ C1 := by
    simpa only [hbase, Real.sqrt_one, div_one] using K.radius_upper
  have hKV : K.domain.carrier ⊆ V :=
    K.inside_ball.trans (riemannianBallOf_mono gm W.model.basepoint (by linarith))
  have hVopen : IsOpen V := isOpen_lt
    (continuous_riemannianEDist gm W.model.basepoint) continuous_const
  have hVU : V ⊆ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) gm W.model.basepoint (modelRadius delta) :=
    fun _ hy => (show riemannianEDistOf gm W.model.basepoint _ <
      ENNReal.ofReal (modelRadius delta) from hy).le
  have hVsrc : V ⊆ W.embedding.source :=
    hVU.trans ((riemannianClosedBallOf_mono gm W.model.basepoint
      (le_add_of_nonneg_right zero_le_one)).trans W.buffered_ball)
  have ht0 : (0 : ℝ) ∈ Icc (-modelDepth delta) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  have hge := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.volume_image_ge W.embedding W.comparison ht0
    W.eps_pos.le W.eps_lt_one hVopen hVU hVsrc K.domain.compact hKV
  have hmodel : ENNReal.ofReal C2⁻¹ ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.model.M gm K.domain.carrier := by
    simpa only [hbase, Real.sqrt_one, mul_one, div_one] using K.volume hv
  simp only [rescaledMetric, parabolicTime_zero] at hge
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hscale := volume_scale_apply (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.scalar t x) W.scalar_pos
    (S.metric t) (W.embedding '' K.domain.carrier)
  rw [hdim] at hscale hge
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.canonicalBounds_volume_lower_bound_of_scale
    (Real.sqrt_nonneg _) W.scalar_pos hmodel hge hscale

theorem WindowedModelWitness.volume_lower_bound_on_canonical_domain_of_le_half
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 2) (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hv : K.alternative.requiresVolume) :
    ENNReal.ofReal ((4 * C2)⁻¹ / (S.scalar t x * Real.sqrt (S.scalar t x))) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (S.metric t) (W.embedding '' K.domain.carrier) := by
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) (W.volume_lower_bound_on_canonical_domain K hbuffer hv)
  apply div_le_div_of_nonneg_right _ (mul_nonneg W.scalar_pos.le (Real.sqrt_nonneg _))
  have hhalf : (1 / 2 : ℝ) ≤ 1 - delta := by linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 3
  have hsqrt : (1 / 4 : ℝ) ≤ Real.sqrt ((1 - delta) ^ 3) := by
    apply Real.le_sqrt_of_sq_le
    norm_num at hpow ⊢
    linarith
  have hC2 : 0 ≤ C2 := zero_le_one.trans K.one_le_comparison_constant
  have hbound := mul_le_mul_of_nonneg_right hsqrt (inv_nonneg.mpr hC2)
  simpa only [mul_inv, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] using hbound

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

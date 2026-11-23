module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Geometry.Neck.StandardCapMetric
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceComparison
public import DifferentialGeometry.Geometry.Metric.ScaleComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal NNReal
namespace DifferentialGeometry.Geometry.Neck.StandardCap

open DifferentialGeometry.RicciFlow.StandardCap

abbrev Distance.E3 := EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance metricBundle : RiemannianBundle (fun x : Distance.E3 => TangentSpace (𝓡 3) x) :=
  ⟨metric.toRiemannianMetric⟩

private local instance metricContinuous :
    IsContinuousRiemannianBundle Distance.E3 (fun x : Distance.E3 => TangentSpace (𝓡 3) x) :=
  ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ => rfl⟩

theorem edist_le_euclidean (x y : Distance.E3) : riemannianEDistOf metric x y ≤ edist x y :=
  DifferentialGeometry.Geometry.Metric.riemannianEDistOf_le_edist_of_inner_le
    metric (fun x v => metric_inner_le x v) x y

private theorem radial_inner_sq_le (x v : Distance.E3) :
    ⟪x, v⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * metric.inner x v v := by
  have h := real_inner_mul_inner_self_le
    (show TangentSpace (𝓡 3) x from x) (show TangentSpace (𝓡 3) x from v)
  change metric.inner x x v * metric.inner x x v ≤ metric.inner x x x * metric.inner x v v at h
  simpa only [metric_inner_radial, real_inner_self_eq_norm_sq, pow_two] using h

private theorem radial_inner_self_eq_norm_sq (x : Distance.E3) :
    metric.inner x x x = ‖x‖ ^ 2 := by
  rw [metric_inner_radial x x, real_inner_self_eq_norm_sq]

private theorem radial_inner_cauchy_schwarz (x v : Distance.E3) :
    metric.inner x x v ^ 2 ≤ metric.inner x x x * metric.inner x v v := by
  rw [metric_inner_radial x v, metric_inner_radial x x, real_inner_self_eq_norm_sq]
  exact radial_inner_sq_le x v

theorem radial_difference_le_edist (x y : Distance.E3) :
    ENNReal.ofReal |‖y‖ - ‖x‖| ≤ riemannianEDistOf metric x y :=
  DifferentialGeometry.Geometry.Metric.abs_norm_sub_le_riemannianEDistOf_of_radial_inner
    metric (fun x => by rw [metric_inner_radial, real_inner_self_eq_norm_sq])
    (fun x v => metric_inner_radial x v)
    (fun x v => by
      rw [metric_inner_radial x v, metric_inner_radial x x, real_inner_self_eq_norm_sq]
      exact radial_inner_sq_le x v) x y

@[simp] theorem edist_zero (x : Distance.E3) : riemannianEDistOf metric 0 x = ENNReal.ofReal ‖x‖ := by
  apply le_antisymm
  · simpa only [edist_dist, dist_zero_left] using edist_le_euclidean 0 x
  · simpa only [norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] using
      DifferentialGeometry.Geometry.Metric.abs_norm_sub_le_riemannianEDistOf_of_radial_inner
        metric radial_inner_self_eq_norm_sq (fun x v => metric_inner_radial x v)
        radial_inner_cauchy_schwarz 0 x

protected theorem edist_ne_top (x y : Distance.E3) : riemannianEDistOf metric x y ≠ ⊤ :=
  ne_top_of_le_ne_top (_root_.edist_ne_top x y) (edist_le_euclidean x y)

theorem distance_zero (x : Distance.E3) : (riemannianEDistOf metric 0 x).toReal = ‖x‖ := by
  rw [edist_zero, ENNReal.toReal_ofReal (norm_nonneg _)]

theorem metric_closedBall_zero (r : ℝ≥0) :
    {x : Distance.E3 | riemannianEDistOf metric 0 x ≤ r} = Metric.closedBall (0 : Distance.E3) r := by
  ext x
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, edist_zero]
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff r.coe_nonneg]

theorem edist_radial {e : Distance.E3} (he : ‖e‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    riemannianEDistOf metric (a • e) (b • e) = ENNReal.ofReal |a - b| := by
  apply le_antisymm
  · refine (edist_le_euclidean (a • e) (b • e)).trans_eq ?_
    rw [edist_dist, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  · simpa only [norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_nonneg ha,
      abs_of_nonneg hb, abs_sub_comm] using
      DifferentialGeometry.Geometry.Metric.abs_norm_sub_le_riemannianEDistOf_of_radial_inner
        metric radial_inner_self_eq_norm_sq (fun x v => metric_inner_radial x v)
        radial_inner_cauchy_schwarz (a • e) (b • e)

private abbrev intrinsicMetricSpace : MetricSpace Distance.E3 :=
  letI : EMetricSpace Distance.E3 := EMetricSpace.ofRiemannianMetric (𝓡 3) Distance.E3
  EMetricSpace.toMetricSpace (fun x y => StandardCap.edist_ne_top x y)

private theorem intrinsicMetricSpace_dist_zero (x : Distance.E3) :
    @dist Distance.E3 intrinsicMetricSpace.toDist 0 x = ‖x‖ := distance_zero x

private theorem intrinsicMetricSpace_proper :
    @ProperSpace Distance.E3 intrinsicMetricSpace.toPseudoMetricSpace := by
  let globalMetric : PseudoMetricSpace Distance.E3 := inferInstance
  let globalProper : ProperSpace Distance.E3 := inferInstance
  let : PseudoMetricSpace Distance.E3 := intrinsicMetricSpace.toPseudoMetricSpace
  let : Dist Distance.E3 := intrinsicMetricSpace.toDist
  apply ProperSpace.of_seq_closedBall (x := (0 : Distance.E3)) (r := fun r : ℝ => r) Filter.tendsto_id
  apply Filter.Eventually.of_forall
  intro r
  convert (by
    simpa only [Metric.closedBall, dist_zero_right] using
      (@isCompact_closedBall Distance.E3 globalMetric globalProper 0 r) :
      IsCompact {x : Distance.E3 | ‖x‖ ≤ r}) using 1
  ext x
  change dist x 0 ≤ r ↔ ‖x‖ ≤ r
  rw [dist_comm]
  exact Iff.of_eq (congrArg (fun s => s ≤ r) (intrinsicMetricSpace_dist_zero x))

theorem metric_complete : RiemannianMetricComplete metric :=
  ⟨@complete_of_proper Distance.E3 intrinsicMetricSpace.toPseudoMetricSpace intrinsicMetricSpace_proper⟩

theorem isCompact_metric_closedBall (x : Distance.E3) (r : ℝ≥0) :
    IsCompact {y : Distance.E3 | riemannianEDistOf metric x y ≤ r} := by
  have h := @isCompact_closedBall Distance.E3 intrinsicMetricSpace.toPseudoMetricSpace
    intrinsicMetricSpace_proper x (r : ℝ)
  rw [← @Metric.closedEBall_coe Distance.E3 intrinsicMetricSpace.toPseudoMetricSpace x r] at h
  have hset : @Metric.closedEBall Distance.E3 intrinsicMetricSpace.toEDist x r =
      {y : Distance.E3 | riemannianEDistOf metric x y ≤ r} := by
    ext y
    change riemannianEDistOf metric y x ≤ r ↔ _
    rw [show riemannianEDistOf metric y x = riemannianEDistOf metric x y from
      riemannianEDist_comm]
    rfl
  rw [hset] at h
  exact h

def core : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | riemannianEDistOf metric 0 x ≤ ENNReal.ofReal transitionEnd}

theorem core_eq_radial : core = {x : Distance.E3 | ‖x‖ ≤ transitionEnd} := by
  ext x
  simp only [core, Set.mem_ofPred_eq, edist_zero,
    ENNReal.ofReal_le_ofReal_iff transitionEnd_pos.le]

theorem core_eq_closedBall : core = Metric.closedBall (0 : Distance.E3) transitionEnd := by
  rw [core_eq_radial]
  ext x
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]

theorem isCompact_core : IsCompact core := by
  rw [core_eq_radial]
  exact (by simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : Distance.E3) transitionEnd)

end DifferentialGeometry.Geometry.Neck.StandardCap

namespace DifferentialGeometry.Geometry.Metric

theorem ratio_of_common_point {X : Type*} [MetricSpace X] {ρ : X → ℝ} {Λ Ca Ct : ℝ}
    (hρL : LipschitzWith (Real.toNNReal Λ) ρ) (hΛ : 0 ≤ Λ) {a t q : X}
    (hqa : dist q a < Ca * ρ a) (hqt : dist q t < Ct * ρ t) :
    (1 - Λ * Ca) * ρ a ≤ (1 + Λ * Ct) * ρ t := by
  have h1 := hρL.dist_le_mul q a
  have h2 := hρL.dist_le_mul q t
  rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h1 h2
  have h1' : Λ * dist q a ≤ Λ * (Ca * ρ a) := mul_le_mul_of_nonneg_left hqa.le hΛ
  have h2' : Λ * dist q t ≤ Λ * (Ct * ρ t) := mul_le_mul_of_nonneg_left hqt.le hΛ
  have ha := (abs_le.mp (h1.trans h1')).1
  have ht := (abs_le.mp (h2.trans h2')).2
  nlinarith

theorem buffer_ratio_of_support_meet {Y : Type*} [PseudoMetricSpace Y] {ρ : Y → ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hρL : LipschitzWith (Real.toNNReal Λ) ρ) {i x : Y} (hx : 0 < ρ x)
    {C : ℝ} (hC : 0 ≤ C) (hd : dist i x < 10 * ρ x + C * ρ i)
    (hsmall : Λ * (10 + 2 * C) < 1 / 100) :
    ρ i / ρ x ∈ Ioo (99 / 100 : ℝ) (101 / 100) ∧ dist i x < (10 + 101 / 100 * C) * ρ x := by
  have hl := hρL.dist_le_mul i x
  rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at hl
  have hle : ρ i - ρ x ≤ Λ * dist i x := (le_abs_self _).trans hl
  have hΛd : Λ * dist i x ≤ Λ * (10 * ρ x + C * ρ i) := mul_le_mul_of_nonneg_left hd.le hΛ
  have h10 : Λ * 10 < 1 / 100 := by nlinarith
  have hρi : ρ i ≤ 2 * ρ x := by nlinarith
  have hd2 : dist i x ≤ (10 + 2 * C) * ρ x := by nlinarith
  have hratio := DifferentialGeometry.Geometry.Metric.ratio_mem_Ioo_of_lipschitz hΛ hρL hx hd2 hsmall
  refine ⟨hratio, ?_⟩
  have hρi' : ρ i < 101 / 100 * ρ x := by
    have := hratio.2
    rwa [div_lt_iff₀ hx] at this
  nlinarith

end DifferentialGeometry.Geometry.Metric

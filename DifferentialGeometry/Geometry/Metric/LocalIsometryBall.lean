module

public import DifferentialGeometry.Geometry.Metric.DistancePullback
public import DifferentialGeometry.Geometry.Metric.RestrictionDistance

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

theorem riemannianEDistOf_eq_of_localPullMetric_of_ball_subset
    (gM : SmoothRiemannianMetric I M) (gQ : SmoothRiemannianMetric J N)
    (jm : PartialDiffeomorph I J M N ∞)
    (hjm : IsLocalDiffeomorph I J ∞ (jm : M → N))
    (hmetric : localPullMetric gQ jm hjm = gM)
    (n x y : M) (r : ℝ) (hr : 0 < r)
    (hsource : {z : M | riemannianEDistOf gM n z < ENNReal.ofReal (3 * r)} ⊆ jm.source)
    (htarget : {q : N | riemannianEDistOf gQ (jm n) q < ENNReal.ofReal (3 * r)} ⊆
      (jm : M → N) '' jm.source)
    (hx : riemannianEDistOf gM n x < ENNReal.ofReal r)
    (hy : riemannianEDistOf gM n y < ENNReal.ofReal r) :
    riemannianEDistOf gM x y = riemannianEDistOf gQ (jm x) (jm y) := by
  classical
  let U : TopologicalSpace.Opens M := ⟨jm.source, jm.open_source⟩
  let V : TopologicalSpace.Opens N :=
    ⟨(jm : M → N) '' (U : Set M),
      DifferentialGeometry.image_opens_isOpen jm (U := U) subset_rfl⟩
  let D := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo jm (U := U) subset_rfl
  have hmet : gM.restrictOpen U = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gQ.restrictOpen V) D := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [SmoothRiemannianMetric.restrictOpen_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    have hm := congrArg (fun g : SmoothRiemannianMetric I M => g.inner (z : M) v w) hmetric
    rw [localPullMetric_inner (I := I) (J := J) gQ jm hjm (z : M) v w] at hm
    rw [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo jm Subset.rfl z v,
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo jm Subset.rfl z w]
    exact hm.symm
  have hxU : x ∈ U := hsource (hx.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (by linarith)))
  have hyU : y ∈ U := hsource (hy.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (by linarith)))
  let xu : U := ⟨x, hxU⟩
  let yu : U := ⟨y, hyU⟩
  have hfwd (z w : M) : riemannianEDistOf gQ (jm z) (jm w) ≤ riemannianEDistOf gM z w := by
    have h := edistOf_le_of_quad_of_localDiffeomorph gM gQ jm hjm (c := 1) zero_lt_one
      (fun p v => by
        rw [← localPullMetric_inner (I := I) (J := J) gQ jm hjm p v v, hmetric, one_mul]) z w
    simpa using h
  have hqx : riemannianEDistOf gQ (jm n) (jm x) < ENNReal.ofReal r :=
    (hfwd n x).trans_lt hx
  have hqy : riemannianEDistOf gQ (jm n) (jm y) < ENNReal.ofReal r :=
    (hfwd n y).trans_lt hy
  let c : ℝ≥0 := ⟨3 * r, le_of_lt (by positivity)⟩
  have hc3 : ((c : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (3 * r) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  have hcdiv : ((c / 3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    have hc : (c : ℝ) = 3 * r := rfl
    rw [NNReal.coe_div, hc]
    field_simp
    norm_num
  have hsrc : {z : M | riemannianEDistOf gM n z < ((c : ℝ≥0) : ℝ≥0∞)} ⊆ (U : Set M) := by
    change {z : M | riemannianEDistOf gM n z < ((c : ℝ≥0) : ℝ≥0∞)} ⊆ jm.source
    simpa only [hc3] using hsource
  have htgt : {q : N | riemannianEDistOf gQ (jm n) q < ((c : ℝ≥0) : ℝ≥0∞)} ⊆ (V : Set N) := by
    change {q : N | riemannianEDistOf gQ (jm n) q < ((c : ℝ≥0) : ℝ≥0∞)} ⊆
      (jm : M → N) '' jm.source
    simpa only [hc3] using htarget
  have hx3 : riemannianEDistOf gM n x < (c / 3 : ℝ≥0) := by
    rw [hcdiv]
    exact hx
  have hy3 : riemannianEDistOf gM n y < (c / 3 : ℝ≥0) := by
    rw [hcdiv]
    exact hy
  have hqx3 : riemannianEDistOf gQ (jm n) (D xu) < (c / 3 : ℝ≥0) := by
    rw [hcdiv]
    change riemannianEDistOf gQ (jm n) (jm x) < ENNReal.ofReal r
    exact hqx
  have hqy3 : riemannianEDistOf gQ (jm n) (D yu) < (c / 3 : ℝ≥0) := by
    rw [hcdiv]
    change riemannianEDistOf gQ (jm n) (jm y) < ENNReal.ofReal r
    exact hqy
  calc
    riemannianEDistOf gM x y =
        riemannianEDistOf (gM.restrictOpen U) xu yu :=
      (riemannianEDistOf_restrictOpen_eq_of_ball_subset gM U n c hsrc xu yu hx3 hy3).symm
    _ = riemannianEDistOf (gQ.restrictOpen V) (D xu) (D yu) := by
      rw [hmet, edistOf_pullbackMetricCross]
    _ = riemannianEDistOf gQ (jm x) (jm y) :=
      riemannianEDistOf_restrictOpen_eq_of_ball_subset gQ V (jm n) c htgt (D xu) (D yu)
        hqx3 hqy3

end DifferentialGeometry.Geometry.Metric

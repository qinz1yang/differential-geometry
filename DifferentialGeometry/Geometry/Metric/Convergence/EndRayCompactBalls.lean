import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BasepointDistance
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactSubradius
import DifferentialGeometry.Geometry.Metric.Distance.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace DifferentialGeometry.Geometry.Metric.RiemannianLimit

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

structure LimitRay (P : PointedRiemannianManifold.{u, uE, uH} I) where
  length : ℝ
  length_pos : 0 < length
  point : ℝ → P.M

def IsLimitRay
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P f)
    (gamma : (i : ℕ) → ℝ → (X.obj (f i)).M) (length start : ℕ → ℝ)
    (ray : LimitRay P) (ell : ℝ) : Prop :=
  ray.length = ell ∧
  ∀ s : ℝ, s ∈ Ioo 0 ell → Tendsto
    (fun i => (F.partialDiffeomorph i).symm
      (gamma i (start i + (length i - start i) * (ell - s) / ell)))
    atTop (𝓝 (ray.point s))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
theorem endRay_basepoint_distance_and_compact_ball
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} [ConnectedSpace P.M]
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P f)
    (C : MetricConvergenceData F)
    (href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric)
    (hconnected : ∀ i, ConnectedSpace (X.obj (f i)).M)
    (gamma : (i : ℕ) → ℝ → (X.obj (f i)).M) (length start : ℕ → ℝ)
    {L ell s : ℝ} (ray : LimitRay P)
    (hstart : ∀ i, start i ∈ Icc 0 (length i))
    (hzero : ∀ i, gamma i 0 = (X.obj (f i)).basepoint)
    (hsegment : ∀ i, ∀ t ∈ Icc 0 (length i), ∀ u ∈ Icc 0 (length i),
      (riemannianEDistOf (X.obj (f i)).metric (gamma i t) (gamma i u)).toReal = |t - u|)
    (hlen : Tendsto length atTop (𝓝 L))
    (htail : Tendsto (fun i => length i - start i) atTop (𝓝 ell))
    (hray : IsLimitRay F gamma length start ray ell)
    (hcapture : ∀ A : ℝ, A < L → ∃ K : Set P.M, IsCompact K ∧ ∀ᶠ i in atTop,
      riemannianBallOf ((X.obj (f i)).metric) (X.obj (f i)).basepoint A ⊆ F.map i '' K)
    (hs : s ∈ Ioo 0 ell) :
    (riemannianEDistOf P.metric P.basepoint (ray.point s)).toReal = L - s ∧
      ∀ r : ℝ, r < s → IsCompact (riemannianClosedBallOf P.metric (ray.point s) r) := by
  let : RiemannianBundle (fun x : P.M => TangentSpace I x) := P.riemBundle
  let : ∀ x : P.M, InnerProductSpace ℝ (TangentSpace I x) :=
    fun x => Bundle.instInnerProductSpaceReal (E := fun y : P.M => TangentSpace I y) x
  let : IsContinuousRiemannianBundle E (fun x : P.M => TangentSpace I x) := P.riemBundle_cont
  let : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  let : T3Space P.M := inferInstance
  let : MetricSpace P.M := Geometry.Riemannian.HopfRinow.riemMetricSpace (I := I)
  have hEnorm : Geometry.Riemannian.IsMetricNorm (I := I) P.metric :=
    Geometry.Riemannian.isMetricNorm_of_riemannianBundle P.metric
  let : IsRiemannianManifold I P.M := ⟨fun a b => by
    rw [edist_dist, Geometry.Riemannian.HopfRinow.riemMetric_dist_eq (I := I)]
    exact ENNReal.ofReal_toReal
      (Geometry.Riemannian.Exponential.riemannianEDist_ne_top (I := I) a b)⟩
  have hell : 0 < ell := by rw [← hray.1]; exact ray.length_pos
  have hellL : ell ≤ L := le_of_tendsto_of_tendsto htail hlen
    (Eventually.of_forall fun i => by linarith [(hstart i).1])
  have hd : 0 < L - s := by linarith [hellL, hs.2]
  obtain ⟨A, hdA, hAL⟩ := exists_between (show L - s < L by linarith [hs.1])
  let b := fun i => start i + (length i - start i) * (ell - s) / ell
  have hb : ∀ i, b i ∈ Icc 0 (length i) := by
    intro i
    have hpos : 0 ≤ (length i - start i) * (ell - s) / ell :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr (hstart i).2) (by linarith [hs.2])) hell.le
    have hle : (length i - start i) * (ell - s) / ell ≤ length i - start i := by
      apply (div_le_iff₀ hell).mpr
      exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) (sub_nonneg.mpr (hstart i).2)
    dsimp only [b]
    constructor <;> linarith [(hstart i).1]
  have hbLim : Tendsto b atTop (𝓝 (L - s)) := by
    have hstartLim := hlen.sub htail
    simp only [sub_sub_cancel] at hstartLim
    have hfrac := (htail.mul_const (ell - s)).div_const ell
    have hfracEq : ell * (ell - s) / ell = ell - s := by field_simp
    rw [hfracEq] at hfrac
    have hh := hstartLim.add hfrac
    have heq : L - ell + (ell - s) = L - s := by ring
    simpa only [b, heq] using hh
  have hq : Tendsto (fun i => (F.partialDiffeomorph i).symm (gamma i (b i))) atTop
      (𝓝 (ray.point s)) := by
    simpa only [b] using hray.2 s hs
  have hbase := F.basepoint_distance_eq_of_tendsto_inverse_segment C href hconnected hd hdA
    (hcapture A hAL) gamma length b hzero hsegment (Eventually.of_forall hb) hbLim
    (ray.point s) hq
  refine ⟨hbase, ?_⟩
  intro r hrs
  by_cases hrneg : r < 0
  · have heq : riemannianClosedBallOf P.metric (ray.point s) r = {ray.point s} := by
      ext x
      change riemannianEDistOf P.metric (ray.point s) x ≤ ENNReal.ofReal r ↔ x = ray.point s
      rw [ENNReal.ofReal_eq_zero.mpr hrneg.le]
      change edist (ray.point s) x ≤ 0 ↔ x = ray.point s
      rw [le_zero_iff, edist_eq_zero]
      exact eq_comm
    rw [heq]
    exact isCompact_singleton
  have hr : 0 ≤ r := le_of_not_gt hrneg
  obtain ⟨B, hB, hBL⟩ := exists_between (show L-s+r<L by linarith)
  have hBpos : 0 < B := by linarith
  have hcompact := F.isCompact_closedBall_of_compact_source_ball_capture C href hBpos
    (show L-s+r<B from hB) (hcapture B hBL)
  apply hcompact.of_isClosed_subset
    (isClosed_le (Geometry.Riemannian.continuous_riemannianEDist P.metric (ray.point s)) continuous_const)
  intro x hx
  have hbDist : riemannianEDistOf P.metric P.basepoint (ray.point s) = ENNReal.ofReal (L-s) := by
    rw [← hbase, ENNReal.ofReal_toReal (riemannianEDistOf_ne_top P.metric _ _)]
  calc
    riemannianEDistOf P.metric P.basepoint x ≤
        riemannianEDistOf P.metric P.basepoint (ray.point s) +
          riemannianEDistOf P.metric (ray.point s) x :=
      riemannianEDistOf_triangle P.metric _ _ _
    _ ≤ ENNReal.ofReal (L-s) + ENNReal.ofReal r := by rw [hbDist]; exact add_le_add le_rfl hx
    _ = ENNReal.ofReal (L-s+r) := (ENNReal.ofReal_add hd.le hr).symm

end DifferentialGeometry.Geometry.Metric.RiemannianLimit

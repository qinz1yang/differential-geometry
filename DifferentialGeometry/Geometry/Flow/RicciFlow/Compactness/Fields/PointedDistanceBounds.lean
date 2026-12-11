module

public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackMetricEquivalence
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.CompactEquivalence
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphLocalDistance
public import Mathlib.Topology.UniformSpace.Uniformizable

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData

open _root_.Bundle Filter _root_.Manifold Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted Foundations.PointedFlowData.smooth
  Foundations.PointedFlowData.sigmaCompact Foundations.PointedFlowData.t2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_eventually_edist_map_le_on_ball
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ)
    {a b r : ℝ} (co : FlowMetricConvergenceData Φ R bf hsrc a b)
    (hG : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) 2 (Icc a b)
      (fun t x ↦ Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (co.gInf t) x))
    (hK : IsCompact {x : P.M | riemannianEDistOf R P.basepoint x ≤ ENNReal.ofReal r}) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc a b, ∀ x : P.M,
      riemannianEDistOf R P.basepoint x < ENNReal.ofReal r →
      riemannianEDistOf ((X.term (subseq (co.φ k))).S.metric t)
        (X.term (subseq (co.φ k))).basepoint (Φ.map (co.φ k) x) ≤ ENNReal.ofReal B := by
  let : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  let : T3Space P.M := inferInstance
  let K : Set P.M := {x | riemannianEDistOf R P.basepoint x ≤ ENNReal.ofReal r}
  obtain ⟨L, hL, hlimit⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.exists_metric_uniform_equivalent_on_compact
      co.gInf R isCompact_Icc hK hG
  obtain ⟨N₁, hN₁⟩ :=
    FlowMetricConvergenceData.exists_eventually_metricUniformEquivalentOn
      Φ R bf hsrc co hK hL hlimit
  have hevent := co.strictMono.tendsto_atTop.eventually
    (DifferentialGeometry.RicciFlow.Compactness.Fields.eventually_gSeqExt_eq_pullback
      Φ R bf hsrc K hK)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hevent
  have hLpos : 0 < 2 * L := by linarith
  refine ⟨max 1 (Real.sqrt (2 * L) * r), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max N₁ N₂, ?_⟩
  intro k hk t ht x hx
  have hk₁ : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : N₂ ≤ k := (le_max_right _ _).trans hk
  obtain ⟨U, _hU, hKU, hUsrc, hmetric⟩ := hN₂ k hk₂
  let : TopologicalSpace.MetrizableSpace (X.term (subseq (co.φ k))).M :=
    Manifold.metrizableSpace I (X.term (subseq (co.φ k))).M
  let : T3Space (X.term (subseq (co.φ k))).M := inferInstance
  let g := (X.term (subseq (co.φ k))).S.metric t
  let : RiemannianBundle (fun y : P.M ↦ TangentSpace I y) := ⟨R.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : P.M ↦ TangentSpace I y) :=
    ⟨R.inner, R.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : EMetricSpace P.M := EMetricSpace.ofRiemannianMetric I P.M
  let : RiemannianBundle
      (fun y : (X.term (subseq (co.φ k))).M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun y : (X.term (subseq (co.φ k))).M ↦ TangentSpace I y) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : EMetricSpace (X.term (subseq (co.φ k))).M :=
    EMetricSpace.ofRiemannianMetric I (X.term (subseq (co.φ k))).M
  have hsrcBall : Metric.closedEBall P.basepoint (ENNReal.ofReal r) ⊆
      (Φ.partialDiffeomorph (co.φ k)).source := by
    intro y hy
    apply hUsrc (hKU ?_)
    rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I)] at hy
    exact hy
  have hquad : ∀ y ∈ Metric.closedEBall P.basepoint (ENNReal.ofReal r),
      ∀ v : TangentSpace I y,
        g.inner (Φ.map (co.φ k) y)
          (mfderiv I I (Φ.map (co.φ k)) y v) (mfderiv I I (Φ.map (co.φ k)) y v) ≤
          (2 * L) * R.inner y v v := by
    intro y hy v
    have hyK : y ∈ K := by
      rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I)] at hy
      exact hy
    rw [← hmetric t y (hKU hyK)]
    exact (hN₁ k hk₁ t ht).2 y hyK v |>.2
  have hlocal := DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.edist_map_le_mul_of_quad_le_on_closedEBall
    (Φ.partialDiffeomorph (co.φ k)) (by exact_mod_cast le_top)
    (g := R) (h := g) (x := P.basepoint) (y := x) (rho := r) (C := 2 * L)
    (fun z v ↦ by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl)
    (fun z v ↦ by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl)
    hLpos.le hsrcBall hquad (by
      rw [IsRiemannianManifold.out (I := I)]
      exact hx)
  rw [IsRiemannianManifold.out (I := I), IsRiemannianManifold.out (I := I),
    Φ.basepoint_map (co.φ k)] at hlocal
  refine hlocal.trans ?_
  have hxle : riemannianEDist I P.basepoint x ≤ ENNReal.ofReal r := by
    change riemannianEDistOf R P.basepoint x ≤ ENNReal.ofReal r
    exact hx.le
  calc
    ENNReal.ofReal (Real.sqrt (2 * L)) * riemannianEDist I P.basepoint x
        ≤ ENNReal.ofReal (Real.sqrt (2 * L)) * ENNReal.ofReal r :=
      mul_le_mul_of_nonneg_left hxle (by positivity)
    _ = ENNReal.ofReal (Real.sqrt (2 * L) * r) :=
      (ENNReal.ofReal_mul (Real.sqrt_nonneg (2 * L))).symm
    _ ≤ ENNReal.ofReal (max 1 (Real.sqrt (2 * L) * r)) :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)

theorem exists_eventually_edist_map_le_on_ball_of_metricFamilySmoothOn
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ)
    {a b r : ℝ} (co : FlowMetricConvergenceData Φ R bf hsrc a b)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn X.D co.gInf) (hcarrier : Icc a b ⊆ X.D.carrier)
    (hK : IsCompact {x : P.M | riemannianEDistOf R P.basepoint x ≤ ENNReal.ofReal r}) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc a b, ∀ x : P.M,
      riemannianEDistOf R P.basepoint x < ENNReal.ofReal r →
      riemannianEDistOf ((X.term (subseq (co.φ k))).S.metric t)
        (X.term (subseq (co.φ k))).basepoint (Φ.map (co.φ k) x) ≤ ENNReal.ofReal B :=
  co.exists_eventually_edist_map_le_on_ball Φ R bf hsrc
    (DifferentialGeometry.Geometry.Metric.Family.metricTensor_cont_restrict_of_metricFamilySmoothOn co.gInf hG hcarrier) hK

theorem exists_eventually_edist_map_map_le_on_ball
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ)
    {a b r : ℝ} (co : FlowMetricConvergenceData Φ R bf hsrc a b)
    (hG : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) 2 (Icc a b)
      (fun t x ↦ Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (co.gInf t) x))
    (hK : IsCompact {x : P.M | riemannianEDistOf R P.basepoint x ≤ ENNReal.ofReal r}) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc a b, ∀ x y : P.M,
      riemannianEDistOf R P.basepoint x < ENNReal.ofReal r →
      riemannianEDistOf R P.basepoint y < ENNReal.ofReal r →
      riemannianEDistOf ((X.term (subseq (co.φ k))).S.metric t)
        (Φ.map (co.φ k) x) (Φ.map (co.φ k) y) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, N, hN⟩ :=
    co.exists_eventually_edist_map_le_on_ball Φ R bf hsrc hG hK
  refine ⟨2 * B, mul_pos (by norm_num) hB, N, ?_⟩
  intro k hk t ht x y hx hy
  let g := (X.term (subseq (co.φ k))).S.metric t
  let O := (X.term (subseq (co.φ k))).basepoint
  have hxB : riemannianEDistOf g O (Φ.map (co.φ k) x) ≤ ENNReal.ofReal B :=
    hN k hk t ht x hx
  have hyB : riemannianEDistOf g O (Φ.map (co.φ k) y) ≤ ENNReal.ofReal B :=
    hN k hk t ht y hy
  calc
    riemannianEDistOf g (Φ.map (co.φ k) x) (Φ.map (co.φ k) y)
        ≤ riemannianEDistOf g (Φ.map (co.φ k) x) O +
            riemannianEDistOf g O (Φ.map (co.φ k) y) :=
      riemannianEDistOf_triangle g _ O _
    _ = riemannianEDistOf g O (Φ.map (co.φ k) x) +
        riemannianEDistOf g O (Φ.map (co.φ k) y) := by
      rw [riemannianEDistOf_comm g (Φ.map (co.φ k) x) O]
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add hxB hyB
    _ = ENNReal.ofReal (2 * B) := by
      rw [← ENNReal.ofReal_add hB.le hB.le, two_mul]

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_eventually_edist_map_le_on_compact
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace P.M]
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ)
    {a b : ℝ} (co : FlowMetricConvergenceData Φ R bf hsrc a b)
    (hG : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) 2 (Icc a b)
      (fun t x ↦ Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (co.gInf t) x))
    {K : Set P.M} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc a b, ∀ x ∈ K,
      riemannianEDistOf ((X.term (subseq (co.φ k))).S.metric t)
        (X.term (subseq (co.φ k))).basepoint (Φ.map (co.φ k) x) ≤ ENNReal.ofReal B := by
  let : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  let : T3Space P.M := inferInstance
  let : RiemannianBundle (fun x : P.M ↦ TangentSpace I x) := ⟨R.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : P.M ↦ TangentSpace I x) :=
    ⟨R.inner, R.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : MetricSpace P.M := DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetricSpace (I := I) (M := P.M)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball P.basepoint).mp hK.isBounded
  obtain ⟨B, hB, N, hN⟩ := co.exists_eventually_edist_map_le_on_ball Φ R bf hsrc hG
    (hR.closedEBall_isCompact P.basepoint r)
  refine ⟨B, hB, N, ?_⟩
  intro k hk t ht x hx
  apply hN k hk t ht x
  have hdist : dist P.basepoint x < r := by
    simpa only [Metric.mem_ball, dist_comm] using hr hx
  have hrpos : 0 < r := dist_nonneg.trans_lt hdist
  have hed : edist P.basepoint x < ENNReal.ofReal r := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hrpos]
    exact hdist
  rw [IsRiemannianManifold.out (I := I)] at hed
  exact hed

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData

end

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BasepointDistance
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactSubradius
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.Algebra.Order.Field
public import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
public import DifferentialGeometry.Geometry.Geodesic.Completion
public import DifferentialGeometry.Geometry.Metric.Segment

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal Bundle NNReal

namespace DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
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
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps X P f)
    (gamma : (i : ℕ) → ℝ → (X.obj (f i)).M) (length start : ℕ → ℝ)
    (ray : LimitRay P) (ell : ℝ) : Prop :=
  ray.length = ell ∧
  ∀ s : ℝ, s ∈ Ioo 0 ell → Tendsto
    (fun i => (F.partialDiffeomorph i).symm
      (gamma i (start i + (length i - start i) * (ell - s) / ell)))
    atTop (𝓝 (ray.point s))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
theorem endRay_basepoint_distance_and_compact_ball
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} [ConnectedSpace P.M]
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps X P f)
    (C : Convergence.MetricConvergenceData F)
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
  let : MetricSpace P.M := DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetricSpace (I := I)
  have hEnorm : TensorInner.Tangent.IsMetricNorm (I := I) P.metric :=
    TensorInner.Tangent.isMetricNorm_of_riemannianBundle P.metric
  let : IsRiemannianManifold I P.M := ⟨fun a b => by
    rw [edist_dist, DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetric_dist_eq (I := I)]
    exact ENNReal.ofReal_toReal
      (DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top (I := I) a b)⟩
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
    (isClosed_le (Comparison.Distance.continuous_riemannianEDist P.metric (ray.point s)) continuous_const)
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

variable {W : Type*} [MetricSpace W]

theorem exists_endRay_of_isometry_Ico {L : ℝ} (hL : 0 < L) {γ : ℝ → W}
    (hγ : Isometry (fun s : Ico 0 L => γ s)) {f : W → ℝ} (hf : Continuous f)
    (hdiv : Tendsto (f ∘ γ) (𝓝[<] L) atTop) :
    ∃ (E : UniformSpace.Completion W) (a : Geometry.EndRay E),
      a.length = L ∧ (∀ s, a.point s = γ (L - s)) ∧
      (∀ x : W, (x : UniformSpace.Completion W) ≠ E) := by
  have hcomp : Isometry (fun s : Ico 0 L => (γ s : UniformSpace.Completion W)) :=
    UniformSpace.Completion.coe_isometry.comp hγ
  obtain ⟨E, ⟨hE, hdist⟩, _⟩ := Isometry.exists_endpoint_Ico (X := UniformSpace.Completion W) (γ := fun s => (γ s : UniformSpace.Completion W)) hL hcomp
  have hmem {s : ℝ} (hs : s ∈ Ioc 0 L) : L - s ∈ Ico 0 L := by
    constructor <;> linarith [hs.1, hs.2]
  let a : Geometry.EndRay E :=
    { length := L
      length_pos := hL
      point := fun s => γ (L - s)
      radial := fun s hs => by simpa only [sub_sub_cancel] using hdist (L - s) (hmem hs)
      minimizing := fun s hs t ht => by
        have h := hγ.dist_eq ⟨L - s, hmem hs⟩ ⟨L - t, hmem ht⟩
        simpa only [Subtype.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using h }
  refine ⟨E, a, rfl, fun _ => rfl, ?_⟩
  intro x
  exact (UniformSpace.Completion.ne_coe_of_tendsto_atTop hE hdiv x hf.continuousAt).symm

private theorem tendsto_atTop_of_one_le_mul_sub_sq {ell : ℝ} (hell : 0 < ell)
    {f : ℝ → ℝ} (hf : ∀ s ∈ Ico 0 ell, 1 ≤ f s * (ell - s) ^ 2) :
    Tendsto f (𝓝[<] ell) atTop := by
  have hgap : Tendsto (fun s : ℝ => (ell - s) ^ 2) (𝓝[<] ell) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using
        ((tendsto_const_nhds (x := ell)).sub
          (show Tendsto (fun s : ℝ => s) (𝓝[<] ell) (𝓝 ell) from nhdsWithin_le_nhds)).pow 2
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < (ell - s) ^ 2
      exact sq_pos_of_pos (sub_pos.mpr hs)
  apply tendsto_atTop_mono' _ _ hgap.inv_tendsto_nhdsGT_zero
  filter_upwards [Ico_mem_nhdsLT hell] with s hs
  change ((ell - s) ^ 2)⁻¹ ≤ f s
  rw [← one_div]
  exact (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hs.2))).mpr (hf s hs)

theorem exists_endRay_of_convergent_curves {ell : ℝ} (hell : 0 < ell)
    (beta : ℕ → ℝ → W)
    (hpoints : ∀ s ∈ Ico 0 ell, ∃ w : W, Tendsto (fun i => beta i s) atTop (𝓝 w))
    (hpair : ∀ s ∈ Ico 0 ell, ∀ t ∈ Ico 0 ell,
      Tendsto (fun i => dist (beta i s) (beta i t)) atTop (𝓝 |s - t|))
    (f : W → ℝ) (hf : Continuous f)
    (hlower : ∀ s ∈ Ico 0 ell, ∀ w : W,
      Tendsto (fun i => beta i s) atTop (𝓝 w) → 1 ≤ f w * (ell - s) ^ 2) :
    ∃ (E : UniformSpace.Completion W) (a : Geometry.EndRay E),
      a.length = ell ∧
      (∀ s ∈ Ioc 0 ell, Tendsto (fun i => beta i (ell - s)) atTop (𝓝 (a.point s))) ∧
      (∀ s ∈ Ioc 0 ell, 1 ≤ f (a.point s) * s ^ 2) ∧
      (∀ x : W, (x : UniformSpace.Completion W) ≠ E) := by
  classical
  have hzero : (0 : ℝ) ∈ Ico 0 ell := ⟨le_rfl, hell⟩
  let gamma (s : ℝ) : W := if hs : s ∈ Ico 0 ell then
    (hpoints s hs).choose else (hpoints 0 hzero).choose
  have hgamma (s : ℝ) (hs : s ∈ Ico 0 ell) :
      Tendsto (fun i => beta i s) atTop (𝓝 (gamma s)) := by
    simpa only [gamma, dite_eq_left hs] using (hpoints s hs).choose_spec
  have hisom : Isometry (fun s : Ico 0 ell => gamma s) := by
    apply Isometry.of_dist_eq
    intro s t
    exact tendsto_nhds_unique ((hgamma s s.property).dist (hgamma t t.property))
      (hpair s s.property t t.property)
  have hblow : Tendsto (f ∘ gamma) (𝓝[<] ell) atTop :=
    tendsto_atTop_of_one_le_mul_sub_sq hell (fun s hs => hlower s hs (gamma s) (hgamma s hs))
  obtain ⟨E, a, ha, hagamma, hmissing⟩ := exists_endRay_of_isometry_Ico hell hisom hf hblow
  refine ⟨E, a, ha, ?_, ?_, hmissing⟩
  · intro s hs
    rw [hagamma]
    exact hgamma (ell - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · intro s hs
    rw [hagamma]
    simpa only [sub_sub_cancel] using
      hlower (ell - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (gamma (ell - s)) (hgamma (ell - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)

open scoped NNReal in
theorem exists_endRay_subseq_of_eventually_lipschitzOnWith {ell : ℝ} (hell : 0 < ell)
    (beta : ℕ → ℝ → W)
    (hcompact : ∀ s ∈ Ico 0 ell, ∃ K : Set W, IsCompact K ∧
      ∀ᶠ i in atTop, beta i s ∈ K)
    (hLip : ∀ r ∈ Ioo 0 ell, ∃ L : ℝ≥0,
      ∀ᶠ i in atTop, LipschitzOnWith L (beta i) (Icc 0 r))
    (hpair : ∀ s ∈ Ico 0 ell, ∀ t ∈ Ico 0 ell,
      Tendsto (fun i => dist (beta i s) (beta i t)) atTop (𝓝 |s - t|))
    (f : W → ℝ) (hf : Continuous f)
    (hlower : ∀ (phi : ℕ → ℕ), StrictMono phi → ∀ s ∈ Ico 0 ell, ∀ w : W,
      Tendsto (fun i => beta (phi i) s) atTop (𝓝 w) →
        1 ≤ f w * (ell - s) ^ 2) :
    ∃ (phi : ℕ → ℕ) (E : UniformSpace.Completion W) (a : Geometry.EndRay E),
      StrictMono phi ∧ a.length = ell ∧
      (∀ r : ℝ, r < ell → TendstoUniformlyOn
        (fun i (s : Ico 0 ell) => beta (phi i) s)
        (fun s : Ico 0 ell => a.point (ell - s)) atTop {s | (s : ℝ) ≤ r}) ∧
      (∀ s ∈ Ioc 0 ell, 1 ≤ f (a.point s) * s ^ 2) ∧
      (∀ x : W, (x : UniformSpace.Completion W) ≠ E) := by
  obtain ⟨phi, gamma, hphi, hconv⟩ :=
    DifferentialGeometry.Analysis.exists_subseq_tendsto_uniformlyOn_Ico_of_eventually_lipschitzOnWith
      hell beta hcompact hLip
  have heval (s : Ico 0 ell) :
      Tendsto (fun i => beta (phi i) s) atTop (𝓝 (gamma s)) :=
    (hconv s s.property.2).tendsto_at (show (s : ℝ) ≤ s from le_rfl)
  obtain ⟨E, a, ha, haconv, halower, hmissing⟩ :=
    exists_endRay_of_convergent_curves hell (fun i => beta (phi i))
      (fun s hs => ⟨gamma ⟨s, hs⟩, heval ⟨s, hs⟩⟩)
      (fun s hs t ht => (hpair s hs t ht).comp hphi.tendsto_atTop)
      f hf (hlower phi hphi)
  have hgamma : (gamma : Ico 0 ell → W) =
      fun s : Ico 0 ell => a.point (ell - s) := by
    funext s
    have hs : ell - (s : ℝ) ∈ Ioc 0 ell :=
      ⟨sub_pos.mpr s.property.2, sub_le_self _ s.property.1⟩
    apply tendsto_nhds_unique (heval s)
    simpa only [sub_sub_cancel] using haconv (ell - s) hs
  refine ⟨phi, E, a, hphi, ha, ?_, halower, hmissing⟩
  intro r hr
  rw [← hgamma]
  exact hconv r hr

end DifferentialGeometry.Geometry.Metric.Convergence

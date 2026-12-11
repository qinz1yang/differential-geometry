module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.SourceBallCapture
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
public import DifferentialGeometry.Analysis.Calculus.LocalComparison

@[expose] public section


set_option autoImplicit false
noncomputable section

open scoped Topology

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory TopologicalSpace
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology BigOperators

universe u uE uH

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

namespace Convergence

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq)

local instance pointedNoncollapseLimitTopology : TopologicalSpace L.M := L.topology
local instance pointedNoncollapseLimitCharted : ChartedSpace H L.M := L.charted
local instance pointedNoncollapseLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedNoncollapseLimitC1 : IsManifold I 1 L.M :=
  IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
local instance pointedNoncollapseLimitT2 : T2Space L.M := L.t2
local instance pointedNoncollapseLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance pointedNoncollapseSequenceTermTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance pointedNoncollapseSequenceTermCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance pointedNoncollapseSequenceTermSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
local instance pointedNoncollapseSequenceTermC1 (k : ℕ) :
    IsManifold I 1 (X.obj k).M :=
  IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
local instance pointedNoncollapseSequenceTermT2 (k : ℕ) :
    T2Space (X.obj k).M := (X.obj k).t2
local instance pointedNoncollapseSequenceTermSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

local instance pointedNoncollapseSourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Φ k) := metricSourceDomainTopology Φ k
local instance pointedNoncollapseSourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Φ k) := metricSourceDomainChartedSpace Φ k
local instance pointedNoncollapseSourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := metric_source_domain_smooth Φ k
local instance pointedNoncollapseSourceC1 (k : ℕ) :
    IsManifold I 1 (MetricSourceDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricSourceDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedNoncollapseSourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Φ k) := metric_source_domain_t2 Φ k
local instance pointedNoncollapseSourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) :=
  metric_source_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_source Φ k)

local instance pointedNoncollapseTargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Φ k) := metricTargetDomainTopology Φ k
local instance pointedNoncollapseTargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Φ k) := metricTargetDomainChartedSpace Φ k
local instance pointedNoncollapseTargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Φ k) := metric_target_domain_smooth Φ k
local instance pointedNoncollapseTargetC1 (k : ℕ) :
    IsManifold I 1 (MetricTargetDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricTargetDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedNoncollapseTargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Φ k) := metric_target_domain_t2 Φ k
local instance pointedNoncollapseTargetSigma (k : ℕ) :
    SigmaCompactSpace (MetricTargetDomain (I := I) Φ k) :=
  metric_target_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_target Φ k)

variable {Φ}

private local instance pointedNCLimitTangentT2 : T2Space (TangentBundle I L.M) :=
  L.t2TangentBundle
private local instance pointedNCLimitMeasurable : MeasurableSpace L.M := borel L.M
private local instance pointedNCLimitBorel : BorelSpace L.M := ⟨rfl⟩
private local instance pointedNCApproxMeasurable (k : ℕ) : MeasurableSpace (X.obj k).M :=
  borel (X.obj k).M
private local instance pointedNCApproxBorel (k : ℕ) : BorelSpace (X.obj k).M := ⟨rfl⟩

theorem exists_pointed_inverse_capture_at
    (C : MetricConvergenceData Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) L) (z : L.M)
    {s epsilon : ℝ} (hs : 0 ≤ s) (hepsilon : 0 < epsilon) :
    IsCompact (riemannianClosedBallOf L.metric z ((1 + epsilon) * s)) ∧
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      ∀ y ∈ riemannianClosedBallOf (X.obj (subseq k)).metric (Φ.map k z) s,
        y ∈ (Φ.partialDiffeomorph k).target ∧
          (Φ.partialDiffeomorph k).symm y ∈
            riemannianClosedBallOf L.metric z ((1 + epsilon) * s) := by
  have hc : RiemannianMetricComplete (I := I) L.metric :=
    ⟨Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) L hcomplete⟩
  have hcpt (r : ℝ) : IsCompact (riemannianClosedBallOf L.metric z r) :=
    RiemannianMetricComplete.closedEBall_isCompact hc z r
  refine ⟨hcpt _, ?_⟩
  let K := riemannianClosedBallOf L.metric z ((1 + epsilon) * (3 * s + 2))
  obtain ⟨k0, hk0⟩ := exists_pointed_full_ambient_quadratic_control
    C hreference K (hcpt _) (epsilon / (1 + epsilon)) (by positivity)
  refine ⟨k0, fun k hk => ?_⟩
  let F := Φ.partialDiffeomorph k
  have hquad (x : L.M) (hx : x ∈ K) (v : TangentSpace I x) :
      (X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) ≤
        (1 + epsilon) ^ 2 * L.metric.inner x v v ∧
      L.metric.inner x v v ≤ (1 + epsilon) ^ 2 *
        (X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) :=
    quadratic_comparison_of_relative_error
      (DifferentialGeometry.metric_inner_self_nonneg L.metric x v)
      (DifferentialGeometry.metric_inner_self_nonneg
        (X.obj (subseq k)).metric (F x) _) hepsilon ((hk0 k hk).2 x hx v)
  exact (inverse_distance_control_on_buffered_metric_ball
    L.metric (X.obj (subseq k)).metric F z (by linarith : 1 ≤ 1 + epsilon) hs
    (hcpt _) (hk0 k hk).1 (fun x hx v => (hquad x hx v).1)
    (fun x hx v => (hquad x hx v).2)).1

end Pointed

end Convergence


theorem metricSourceCapture_of_metricConvergenceData
    {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    {F : PointedRiemannianConvergenceMaps X P f}
    (C : MetricConvergenceData F)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete P) : MetricSourceCapture F := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  intro r hr
  obtain ⟨_, k₀, hk₀⟩ := Convergence.exists_pointed_inverse_capture_at
    C hreference hcomplete P.basepoint hr.le (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
  intro y hy
  have hclosed : y ∈ riemannianClosedBallOf (X.obj (f k)).metric
      (F.map k P.basepoint) r := by
    have hbase : F.map k P.basepoint = (X.obj (f k)).basepoint := F.basepoint_map k
    rw [hbase]
    change riemannianEDistOf (X.obj (f k)).metric (X.obj (f k)).basepoint y ≤ ENNReal.ofReal r
    change riemannianEDistOf (X.obj (f k)).metric (X.obj (f k)).basepoint y < ENNReal.ofReal r at hy
    exact hy.le
  have ht := (hk₀ k hk y hclosed).1
  exact ⟨(F.partialDiffeomorph k).symm y,
    (F.partialDiffeomorph k).symm.map_source ht,
    (F.partialDiffeomorph k).right_inv ht⟩

end DifferentialGeometry.Geometry.Metric

end

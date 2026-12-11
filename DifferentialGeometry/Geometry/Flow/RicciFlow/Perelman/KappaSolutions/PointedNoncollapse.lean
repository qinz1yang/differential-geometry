module

public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Curvature.MetricDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
public import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing
public import DifferentialGeometry.Geometry.Comparison.Noncollapse.Pointed

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology BigOperators

universe u uE uH

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq)

local instance pointedNoncollapseLimitTopology : TopologicalSpace L.M := L.topology
local instance pointedNoncollapseLimitCharted : ChartedSpace H L.M := L.charted
local instance pointedNoncollapseLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedNoncollapseLimitT2 : T2Space L.M := L.t2
local instance pointedNoncollapseLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance pointedNoncollapseSequenceTermTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance pointedNoncollapseSequenceTermCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance pointedNoncollapseSequenceTermSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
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

theorem tensor_noncollapsed_below_scale_of_eventually_pointed_canonical_convergence
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) L) (kappa R : ℝ)
    (hsource : ∀ (r : ℝ), 0 < r → r ≤ R → ∀ᶠ i in atTop, ∀ (p : (X.obj (subseq i)).M),
      (∀ y ∈ riemannianBallOf (X.obj (subseq i)).metric p r,
        r ^ 4 * normSq0S (X.obj (subseq i)).metric y 4
          (metricRm04At (X.obj (subseq i)).metric y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj (subseq i)).M) (X.obj (subseq i)).metric
          (riemannianBallOf (X.obj (subseq i)).metric p r)) :
    ∀ (z : L.M) (r : ℝ), 0 < r → r ≤ R →
      (∀ x ∈ riemannianBallOf L.metric z r,
        r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r) := by
  apply DifferentialGeometry.Geometry.Comparison.Noncollapse.tensor_noncollapsed_below_scale_of_pointed_canonical_convergence_at_mapped_centers
    C hcanonical hcomplete kappa R
  intro z r hr hrR
  filter_upwards [hsource r hr hrR] with i hi
  exact hi (Φ.map i z)

theorem tensor_noncollapsed_of_pointed_canonical_convergence_of_expanding_scales
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) L) (kappa : ℝ)
    (rho : ℕ → ℝ) (hscale : Tendsto (fun i => rho (subseq i)) atTop atTop)
    (hsource : ∀ (i : ℕ) (p : (X.obj i).M) (r : ℝ), 0 < r → r < rho i →
      (∀ y ∈ riemannianBallOf (X.obj i).metric p r,
        r ^ 4 * normSq0S (X.obj i).metric y 4 (metricRm04At (X.obj i).metric y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
          (riemannianBallOf (X.obj i).metric p r)) :
    ∀ (z : L.M) (r : ℝ), 0 < r →
      (∀ x ∈ riemannianBallOf L.metric z r,
        r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r) := by
  apply DifferentialGeometry.Geometry.Comparison.Noncollapse.tensor_noncollapsed_of_eventually_pointed_canonical_convergence C hcanonical
    hcomplete kappa
  intro r hr
  filter_upwards [hscale.eventually (eventually_gt_atTop r)] with i hi p
  exact hsource (subseq i) p r hr hi

end Pointed

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

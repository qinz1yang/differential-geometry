module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable [NeZero (Module.finrank ℝ E)]

namespace CanonicalMetricCompactness

@[expose] noncomputable def canonicalReferenceMetric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq) (k : Nat) :
    letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainTopology (I := I) Phi k
    letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainChartedSpace (I := I) Phi k
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
      metric_source_domain_smooth (I := I) Phi k
    SmoothRiemannianMetric I (MetricSourceDomain (I := I) Phi k) := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : T2Space L.M := L.t2
  letI : IsManifold I ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  letI : T2Space (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_t2 (I := I) Phi k
  letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  letI : SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_sigma_compact (I := I) Phi k (PointedRiemannianConvergenceMaps.isSigmaCompact_source (I := I) Phi k)
  exact L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)

@[expose] noncomputable def canonicalSourceData
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq) (k : Nat) :
    MetricSourceData (I := I) Phi k :=
  MetricSourceData.ofRestrictPullback (I := I)
    (Φ := Phi) (k := k) (PointedRiemannianConvergenceMaps.isSigmaCompact_source (I := I) Phi k)
    (canonicalReferenceMetric (I := I) Phi k)

end CanonicalMetricCompactness

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
structure CanonicalMetricCompactness
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  compactness : MetricCompactLimit (I := I) X
  domain_eq_canonical : forall k : Nat,
    compactness.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData (I := I) compactness.maps k
  reference_eq_limit : forall k : Nat,
    let D := compactness.convergence.metrics.domain k
    letI : TopologicalSpace (MetricSourceDomain (I := I) compactness.maps k) := D.topology
    letI : ChartedSpace H (MetricSourceDomain (I := I) compactness.maps k) := D.charted
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) compactness.maps k) := D.smooth
    D.referenceMetric = D.limitMetric
  uniformly_equivalent : exists Crel : Real, 1 <= Crel ∧
    forall k : Nat,
      let D := compactness.convergence.metrics.domain k
      letI : TopologicalSpace (MetricSourceDomain (I := I) compactness.maps k) := D.topology
      letI : ChartedSpace H (MetricSourceDomain (I := I) compactness.maps k) := D.charted
      letI : IsManifold I ∞ (MetricSourceDomain (I := I) compactness.maps k) := D.smooth
      MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (MetricSourceDomain (I := I) compactness.maps k))
        D.limitMetric D.pullbackMetric Crel
  covariant_derivatives_bounded : forall q : Nat, exists Cq : Real, 0 <= Cq ∧
    forall (k : Nat) (x : MetricSourceDomain (I := I) compactness.maps k),
      let D := compactness.convergence.metrics.domain k
      letI : TopologicalSpace (MetricSourceDomain (I := I) compactness.maps k) := D.topology
      letI : ChartedSpace H (MetricSourceDomain (I := I) compactness.maps k) := D.charted
      letI : T2Space (MetricSourceDomain (I := I) compactness.maps k) := D.t2
      letI : IsManifold I ∞ (MetricSourceDomain (I := I) compactness.maps k) := D.smooth
      letI : SigmaCompactSpace (MetricSourceDomain (I := I) compactness.maps k) :=
        D.sigmaCompact
      metricCovDerivNorm (I := I) q D.pullbackMetric D.limitMetric x <= Cq

structure ConnectedCanonicalMetricCompactness
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  canonical : CanonicalMetricCompactness (I := I) X
  connected :
    letI : TopologicalSpace canonical.compactness.limit.M :=
      canonical.compactness.limit.topology
    ConnectedSpace canonical.compactness.limit.M
  source_precompact :
    letI : TopologicalSpace canonical.compactness.limit.M :=
      canonical.compactness.limit.topology
    ∀ n, IsCompact (closure (canonical.compactness.maps.source n))
  source_connected :
    letI : TopologicalSpace canonical.compactness.limit.M :=
      canonical.compactness.limit.topology
    ∀ n, IsConnected (canonical.compactness.maps.source n)
  source_closure_subset :
    letI : TopologicalSpace canonical.compactness.limit.M :=
      canonical.compactness.limit.topology
    ∀ n, closure (canonical.compactness.maps.source n) ⊆
      canonical.compactness.maps.source (n + 1)
end CheegerGromovCompactness
end DifferentialGeometry

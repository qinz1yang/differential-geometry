module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed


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
    (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq) (k : Nat) :
    letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Phi k) :=
      Convergence.metricSourceDomainTopology (I := I) Phi k
    letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Phi k) :=
      Convergence.metricSourceDomainChartedSpace (I := I) Phi k
    letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Phi k) :=
      Convergence.metric_source_domain_smooth (I := I) Phi k
    SmoothRiemannianMetric I (Convergence.MetricSourceDomain (I := I) Phi k) := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : T2Space L.M := L.t2
  letI : IsManifold I ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Phi k) :=
    Convergence.metricSourceDomainTopology (I := I) Phi k
  letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Phi k) :=
    Convergence.metricSourceDomainChartedSpace (I := I) Phi k
  letI : T2Space (Convergence.MetricSourceDomain (I := I) Phi k) :=
    Convergence.metric_source_domain_t2 (I := I) Phi k
  letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Phi k) :=
    Convergence.metric_source_domain_smooth (I := I) Phi k
  letI : SigmaCompactSpace (Convergence.MetricSourceDomain (I := I) Phi k) :=
    Convergence.metric_source_domain_sigma_compact (I := I) Phi k (Convergence.PointedRiemannianConvergenceMaps.isSigmaCompact_source (I := I) Phi k)
  exact L.metric.restrictOpen (I := I) (Convergence.metricSourceOpenSubset (I := I) Phi k)

@[expose] noncomputable def canonicalSourceData
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq) (k : Nat) :
    Convergence.MetricSourceData (I := I) Phi k :=
  Convergence.MetricSourceData.ofRestrictPullback (I := I)
    (Φ := Phi) (k := k) (Convergence.PointedRiemannianConvergenceMaps.isSigmaCompact_source (I := I) Phi k)
    (canonicalReferenceMetric (I := I) Phi k)

end CanonicalMetricCompactness

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
structure CanonicalMetricCompactness
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  compactness : Convergence.MetricCompactLimit (I := I) X
  domain_eq_canonical : forall k : Nat,
    compactness.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData (I := I) compactness.maps k
  reference_eq_limit : forall k : Nat,
    let D := compactness.convergence.metrics.domain k
    letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.topology
    letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.charted
    letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.smooth
    D.referenceMetric = D.limitMetric
  uniformly_equivalent : exists Crel : Real, 1 <= Crel ∧
    forall k : Nat,
      let D := compactness.convergence.metrics.domain k
      letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.topology
      letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.charted
      letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.smooth
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (Convergence.MetricSourceDomain (I := I) compactness.maps k))
        D.limitMetric D.pullbackMetric Crel
  covariant_derivatives_bounded : forall q : Nat, exists Cq : Real, 0 <= Cq ∧
    forall (k : Nat) (x : Convergence.MetricSourceDomain (I := I) compactness.maps k),
      let D := compactness.convergence.metrics.domain k
      letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.topology
      letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.charted
      letI : T2Space (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.t2
      letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) compactness.maps k) := D.smooth
      letI : SigmaCompactSpace (Convergence.MetricSourceDomain (I := I) compactness.maps k) :=
        D.sigmaCompact
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q D.pullbackMetric D.limitMetric x <= Cq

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

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

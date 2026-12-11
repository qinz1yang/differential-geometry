module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MetricExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowConvergence

public section

open DifferentialGeometry.RicciFlow


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness


open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable [NeZero (Module.finrank Real E)]



variable {X : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}

omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)] in
theorem metric_converges_on_compact_sets
    (D : CanonicalMetricCompactness (I := I) (X.atZero (I := I))) :
    let mc := D.compactness
    let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold (I := I) X
      mc.limit mc.subseq mc.maps
    letI : TopologicalSpace mc.limit.M := mc.limit.topology
    letI : ChartedSpace H mc.limit.M := mc.limit.charted
    letI : T2Space mc.limit.M := mc.limit.t2
    letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
    letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
    forall K : Set mc.limit.M, IsCompact K -> forall eps : Real, 0 < eps ->
      exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ Phi.source k /\
        (letI : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) :=
            DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop (I := I) Phi k
         letI : ChartedSpace H (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) :=
            DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted (I := I) Phi k
         letI : T2Space (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomT2 (I := I) Phi k
         letI : IsManifold I ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) :=
            DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth (I := I) Phi k
         DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceCompactSet (I := I) Phi k K) 0
           (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Phi k 0)
           (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (I := I) Phi (k := k) mc.limit.metric)
           (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (I := I) Phi mc.limit.metric k) < eps) := by
  dsimp only
  intro K hK eps heps
  obtain ⟨k0, hk0⟩ := D.compactness.convergence.metrics.converges K hK 0 eps heps
  refine ⟨k0, fun k hk => ?_⟩
  have hk' := hk0 k hk
  rw [D.domain_eq_canonical k] at hk'
  with_unfolding_all exact hk'

omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)] in
theorem metric_uniformly_equivalent
    (D : CanonicalMetricCompactness (I := I) (X.atZero (I := I))) :
    let mc := D.compactness
    let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold (I := I) X
      mc.limit mc.subseq mc.maps
    letI : TopologicalSpace mc.limit.M := mc.limit.topology
    letI : ChartedSpace H mc.limit.M := mc.limit.charted
    letI : T2Space mc.limit.M := mc.limit.t2
    letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
    letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
    exists Crel : Real, 1 <= Crel /\ forall k : Nat,
      letI : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) :=
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop (I := I) Phi k
      letI : ChartedSpace H (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) :=
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted (I := I) Phi k
      letI : IsManifold I ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) :=
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth (I := I) Phi k
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k))
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (I := I) Phi mc.limit.metric k)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Phi k 0) Crel := by
  dsimp only
  obtain ⟨Crel, hCrel, hrel⟩ := D.uniformly_equivalent
  refine ⟨Crel, hCrel, fun k => ?_⟩
  have hk := hrel k
  rw [D.domain_eq_canonical k] at hk
  with_unfolding_all exact hk

omit [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)] in
theorem metric_covariant_derivatives_bounded
    (D : CanonicalMetricCompactness (I := I) (X.atZero (I := I))) :
    let mc := D.compactness
    let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold (I := I) X
      mc.limit mc.subseq mc.maps
    letI : TopologicalSpace mc.limit.M := mc.limit.topology
    letI : ChartedSpace H mc.limit.M := mc.limit.charted
    letI : T2Space mc.limit.M := mc.limit.t2
    letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
    letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
    forall q : Nat, exists Cq : Real, 0 <= Cq /\ forall k : Nat,
      letI : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) :=
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop (I := I) Phi k
      letI : ChartedSpace H (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) :=
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted (I := I) Phi k
      letI : T2Space (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomT2 (I := I) Phi k
      letI : IsManifold I ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k) :=
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth (I := I) Phi k
      forall y : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Phi k,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Phi k 0)
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (I := I) Phi mc.limit.metric k) y <= Cq := by
  dsimp only
  intro q
  obtain ⟨Cq, hCq, hcov⟩ := D.covariant_derivatives_bounded q
  refine ⟨Cq, hCq, fun k y => ?_⟩
  have hk := hcov k y
  rw [D.domain_eq_canonical k] at hk
  with_unfolding_all exact hk




end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness

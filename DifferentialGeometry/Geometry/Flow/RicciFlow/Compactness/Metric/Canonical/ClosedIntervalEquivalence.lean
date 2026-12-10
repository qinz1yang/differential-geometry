module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.ClosedInterval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Canonical.Compatibility

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness

open Set
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowSeq (I := I)}

theorem metric_uniformly_equivalent_on_closed_interval
    (canon : CanonicalMetricCompactness (I := I) (X.atZero (I := I)))
    (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold X
      canon.compactness.limit canon.compactness.subseq canon.compactness.maps))
    (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold X
      canon.compactness.limit canon.compactness.subseq canon.compactness.maps))
    (hcurv : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowCurvatureBoundedOnCompactWindows X)
    {a b : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ X.D.carrier)
    (hregular : Ioo a b ⊆ X.D.regular) (hzero : (0 : ℝ) ∈ Icc a b) :
    let mc := canon.compactness
    let Φ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold X mc.limit mc.subseq mc.maps
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ,
      letI : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Φ k) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Φ k) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted (I := I) Φ k
      letI : IsManifold I ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Φ k) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth (I := I) Φ k
      ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn univ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ mc.limit.metric k)
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ k t) B := by
  let mc := canon.compactness
  let Φ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold X mc.limit mc.subseq mc.maps
  let : TopologicalSpace mc.limit.M := mc.limit.topology
  let : ChartedSpace H mc.limit.M := mc.limit.charted
  let : T2Space mc.limit.M := mc.limit.t2
  let : IsManifold I ∞ mc.limit.M := mc.limit.smooth
  let : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
  let gRefT : ∀ k : ℕ,
      letI : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
      letI : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
      letI : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
      SmoothRiemannianMetric I (X.term (mc.subseq k)).M := fun k =>
    letI : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
    letI : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
    letI : T2Space (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).t2
    letI : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
    letI : SigmaCompactSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).sigmaCompact
    (X.term (mc.subseq k)).S.metric 0
  obtain ⟨Crel, hCrel, hrelZero⟩ := canon.metric_uniformly_equivalent
  obtain ⟨B, hB, hEqTarget⟩ := hcurv.metric_equiv_on_closed_interval X hab hcarrier hregular hzero
  have hrel : ∀ k : ℕ,
      letI : TopologicalSpace (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Φ k) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Φ k) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomCharted (I := I) Φ k
      letI : T2Space (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Φ k) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomT2 (I := I) Φ k
      letI : IsManifold I ∞ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomain (I := I) Φ k) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.sourceDomSmooth (I := I) Φ k
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn univ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ mc.limit.metric k)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.targetReferenceMetricPullback Φ gRefT k) Crel := fun k => hrelZero k
  have hequivT : ∀ k : ℕ,
      letI : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
      letI : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
      letI : T2Space (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).t2
      letI : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
      letI : SigmaCompactSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).sigmaCompact
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (Φ.target k) a b (gRefT k)
        (fun _ t => (X.term (mc.subseq k)).S.metric t) (fun _ => B) := by
    intro k
    let : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
    let : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
    let : T2Space (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).t2
    let : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
    let : SigmaCompactSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).sigmaCompact
    exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOnWindow_mono (subset_univ (Φ.target k)) (hEqTarget (mc.subseq k))
  refine ⟨Crel * B, one_le_mul_of_one_le_of_one_le hCrel hB, fun k t ht => ?_⟩
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceEquivOn Φ mc.limit.metric hsrc htgt a b gRefT (fun _ => B) Crel hequivT hrel k t ht

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness

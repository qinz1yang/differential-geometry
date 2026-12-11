module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.PartitionOfUnity.Integral
public import DifferentialGeometry.Analysis.Integration.Measure.IntegralConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Measure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.IntegralConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Convergence
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Real

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume

open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.RicciFlow.Perelman

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.tendsto_lintegral_mul_chartDensity_mul_redDensity
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat → Nat}
    (Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (R : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      SmoothRiemannianMetric I (L.atTime 0).M)
    (bf : Compactness.Fields.BumpFamily (I := I) Phi) (hSrc : Compactness.Fields.SourceIsSigmaCompact Phi)
    (beta psi : Real) (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hSrc beta psi)
    (T tau : Real) (x alpha : L.M) {B : Set E}
    (hTime : T - tau ∈ Icc beta psi)
    (hBChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      B ⊆ (extChartAt I alpha).target)
    (hBc : IsCompact B)
    (w : E → ENNReal)
    (hw : AEMeasurable w ((modelHaar (E := E)).restrict B))
    (hwInt : ∫⁻ z in B, w z ∂(modelHaar (E := E)) < ⊤)
    (hRedMeas : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ∀ᶠ k in atTop, AEMeasurable
        (fun z : E ↦
          let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
          let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).charted
          let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).smooth
          ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T
            (Phi.map (co.φ k) x)
            (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau))
        ((modelHaar (E := E)).restrict B))
    (hRedLim : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ∀ᵐ z ∂((modelHaar (E := E)).restrict B), Tendsto
        (fun k ↦
          let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
          let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).charted
          let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).smooth
          redDensity (X.term (subseq (co.φ k))).S T
            (Phi.map (co.φ k) x)
            (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau)
        atTop (nhds (redDensity L.S T x ((extChartAt I alpha).symm z) tau)))
    (Cred : NNReal)
    (hRedBd : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      ∀ᶠ k in atTop, ∀ᵐ z ∂((modelHaar (E := E)).restrict B),
        let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
        let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).charted
        let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).smooth
        ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T
          (Phi.map (co.φ k) x)
          (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau) ≤
            (Cred : ENNReal)) :
    let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
    let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
    let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    Tendsto
      (fun k ↦ ∫⁻ z in B,
        w z * (ENNReal.ofReal (chartDensity (I := I)
          (Compactness.Fields.gSeqExt (I := I) Phi R bf hSrc (co.φ k) (T - tau)) alpha
          ((extChartAt I alpha).symm z)) *
        (let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
         let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).charted
         let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).smooth
         ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T
           (Phi.map (co.φ k) x)
           (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau)))
        ∂(modelHaar (E := E)))
      atTop
      (nhds (∫⁻ z in B,
        w z * (ENNReal.ofReal (chartDensity (I := I) (co.gInf (T - tau)) alpha
          ((extChartAt I alpha).symm z)) *
        ENNReal.ofReal (redDensity L.S T x ((extChartAt I alpha).symm z) tau))
        ∂(modelHaar (E := E)))) := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  exact co.tendsto_lintegral_mul_chartDensity_mul_density Phi R bf hSrc
    beta psi (T - tau) alpha
    (fun k =>
      let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).topology
      let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).charted
      let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).smooth
      fun y => redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) y tau)
    (fun y => redDensity L.S T x y tau)
    hTime hBChart hBc w hw hwInt hRedMeas hRedLim Cred hRedBd

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.tendsto_lintegral_chartDensity_mul_redDensity
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat → Nat}
    (Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (R : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      SmoothRiemannianMetric I (L.atTime 0).M)
    (bf : Compactness.Fields.BumpFamily (I := I) Phi) (hSrc : Compactness.Fields.SourceIsSigmaCompact Phi)
    (beta psi : Real) (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hSrc beta psi)
    (T tau : Real) (x alpha : L.M) {B : Set E}
    (hTime : T - tau ∈ Icc beta psi)
    (hBChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      B ⊆ (extChartAt I alpha).target)
    (hBc : IsCompact B)
    (hRedMeas : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ∀ᶠ k in atTop, AEMeasurable
        (fun z : E ↦
          let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
          let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).charted
          let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).smooth
          ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T
            (Phi.map (co.φ k) x)
            (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau))
        ((modelHaar (E := E)).restrict B))
    (hRedLim : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ∀ᵐ z ∂((modelHaar (E := E)).restrict B), Tendsto
        (fun k ↦
          let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
          let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).charted
          let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).smooth
          redDensity (X.term (subseq (co.φ k))).S T
            (Phi.map (co.φ k) x)
            (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau)
        atTop (nhds (redDensity L.S T x ((extChartAt I alpha).symm z) tau)))
    (Cred : NNReal)
    (hRedBd : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      ∀ᶠ k in atTop, ∀ᵐ z ∂((modelHaar (E := E)).restrict B),
        let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
        let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).charted
        let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).smooth
        ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T
          (Phi.map (co.φ k) x)
          (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau) ≤
            (Cred : ENNReal)) :
    let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
    let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
    let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    Tendsto
      (fun k ↦ ∫⁻ z in B,
        ENNReal.ofReal (chartDensity (I := I)
          (Compactness.Fields.gSeqExt (I := I) Phi R bf hSrc (co.φ k) (T - tau)) alpha
          ((extChartAt I alpha).symm z)) *
        (let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
         let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).charted
         let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).smooth
         ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T
           (Phi.map (co.φ k) x)
           (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau))
        ∂(modelHaar (E := E)))
      atTop
      (nhds (∫⁻ z in B,
        ENNReal.ofReal (chartDensity (I := I) (co.gInf (T - tau)) alpha
          ((extChartAt I alpha).symm z)) *
        ENNReal.ofReal (redDensity L.S T x ((extChartAt I alpha).symm z) tau)
        ∂(modelHaar (E := E)))) := by
  have h := Compactness.Fields.FlowMetricConvergenceData.tendsto_lintegral_mul_chartDensity_mul_redDensity Phi R bf hSrc beta psi co
    T tau x alpha hTime hBChart hBc (fun _ => 1) aemeasurable_const
    (by simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul] using hBc.measure_lt_top)
    hRedMeas hRedLim Cred hRedBd
  simpa only [one_mul] using h

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume

open _root_.Bundle Filter Function MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology Interval

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.tendsto_redDensity_of_timeH1
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat → Nat}
    (Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (R : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      SmoothRiemannianMetric I (L.atTime 0).M)
    (bf : Compactness.Fields.BumpFamily (I := I) Phi) (hSrc : Compactness.Fields.SourceIsSigmaCompact Phi) (hTgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (beta psi cLow : Real) (hcLow : 0 < cLow)
    (hBound : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      ∀ (k : Nat) (t : Real), t ∈ Icc beta psi →
        ∀ (z : Compactness.Foundations.SourceDomain (I := I) Phi k)
          (v : let : TopologicalSpace (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomTop (I := I) Phi k
            let : ChartedSpace H (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomCharted (I := I) Phi k
            TangentSpace I z),
          cLow * R.inner (z : (L.atTime 0).M) v v ≤
            let : TopologicalSpace (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomTop (I := I) Phi k
            let : ChartedSpace H (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomCharted (I := I) Phi k
            let : IsManifold I ∞ (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomSmooth (I := I) Phi k
            (Compactness.Fields.sourceMetric (I := I) Phi k t).inner z v v)
    (hCovTail : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : T2Space (L.atTime 0).M := (L.atTime 0).t2
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
        let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
      ∀ q : Nat, q ≤ 2 → ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Icc beta psi →
        ∀ z : (L.atTime 0).M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (Compactness.Fields.gSeqExt (I := I) Phi R bf hSrc k t) R z ≤ C)
    (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hSrc beta psi)
    (hReg : Icc beta psi ⊆ X.D.regular)
    (hLMetric : let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
        let : T2Space L.M := L.t2
        let : IsManifold I ∞ L.M := L.smooth
        let : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t ∈ Icc beta psi, L.S.metric t = co.gInf t)
    (hLimPreconnected : let : TopologicalSpace L.M := L.topology
      PreconnectedSpace L.M)
    (T K0 tau : Real) (htau : 0 ≤ tau)
    (x y : L.M)
    (hTermPreconnected : ∀ k,
      let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).topology
      PreconnectedSpace (X.term (subseq (co.φ k))).M)
    (hScalar : ∀ᶠ k in atTop,
      let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).topology
      let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).charted
      let : T2Space (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).t2
      let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).smooth
      let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).sigmaCompact
      ∀ t ∈ Icc (T - tau) T, ∀ z, -K0 ≤ (X.term (subseq (co.φ k))).S.scalar t z)
    (hScalarLim : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : T2Space L.M := L.t2
      let : IsManifold I ∞ L.M := L.smooth
      let : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t ∈ Icc (T - tau) T, ∀ z, -K0 ≤ L.S.scalar t z)
    (delta : Real → L.M)
    (hDeltaC1 : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ContMDiff 𝓘(Real, Real) I 1 delta)
    (hDeltaAtt : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      let : T2Space L.M := L.t2
      let : LocallyCompactSpace L.M := Manifold.locallyCompact_of_finiteDimensional I
      let : RegularSpace L.M := inferInstance
      let : PreconnectedSpace L.M := hLimPreconnected
      isLSegmentMinimizer L.S T Set.univ 0 tau x y delta)
    (hDeltaMap : ∀ᶠ k in atTop,
      let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).topology
      let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).charted
      let : T2Space (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).t2
      let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).smooth
      let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).sigmaCompact
      let : LocallyCompactSpace (X.term (subseq (co.φ k))).M :=
        Manifold.locallyCompact_of_finiteDimensional I
      let : RegularSpace (X.term (subseq (co.φ k))).M := inferInstance
      let : PreconnectedSpace (X.term (subseq (co.φ k))).M := hTermPreconnected k
      isFiniteActionLCurve (X.term (subseq (co.φ k))).S T Set.univ
        0 tau (fun r ↦ Phi.map (co.φ k) (delta r)))
    (alpha : Nat → Real → L.M) (alphaLim : Real → L.M)
    (hTermAtt : ∀ᶠ k in atTop,
      let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).topology
      let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).charted
      let : T2Space (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).t2
      let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).smooth
      let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).sigmaCompact
      let : LocallyCompactSpace (X.term (subseq (co.φ k))).M :=
        Manifold.locallyCompact_of_finiteDimensional I
      let : RegularSpace (X.term (subseq (co.φ k))).M := inferInstance
      let : PreconnectedSpace (X.term (subseq (co.φ k))).M := hTermPreconnected k
      isLSegmentMinimizer (X.term (subseq (co.φ k))).S T Set.univ
        0 tau (Phi.map (co.φ k) x) (Phi.map (co.φ k) y)
        (squareRootReparametrization (fun s ↦ Phi.map (co.φ k) (alpha k s))))
    (hLimSeg : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      let : T2Space L.M := L.t2
      let : LocallyCompactSpace L.M := Manifold.locallyCompact_of_finiteDimensional I
      let : RegularSpace L.M := inferInstance
      let : PreconnectedSpace L.M := hLimPreconnected
      isFiniteActionLCurve L.S T Set.univ 0 tau (squareRootReparametrization alphaLim))
    (hLimA : squareRootReparametrization alphaLim 0 = x)
    (hLimB : squareRootReparametrization alphaLim tau = y)
    (u : Nat → timeH1 E (Real.sqrt tau)) (uLim : timeH1 E (Real.sqrt tau))
    (z0 : L.M)
    (hChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      ∀ n, MapsTo (alpha n) (Icc (0 : Real) (Real.sqrt tau)) (chartAt H z0).source)
    (hRep : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ∀ n, EqOn (u n).toFun
        (fun r ↦ extChartAt I z0 (alpha n r)) (Icc (0 : Real) (Real.sqrt tau)))
    (hLimChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      MapsTo alphaLim (Icc (0 : Real) (Real.sqrt tau)) (chartAt H z0).source)
    (hLimRep : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      EqOn uLim.toFun
        (fun r ↦ extChartAt I z0 (alphaLim r)) (Icc (0 : Real) (Real.sqrt tau)))
    (Kc : Set E) (hKc : IsCompact Kc)
    (hKChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      Kc ⊆ (extChartAt I z0).target)
    (huK : ∀ n (r : Icc (0 : Real) (Real.sqrt tau)), (u n).toFun r.1 ∈ Kc)
    (hu : TendstoUniformly
      (fun n (r : Icc (0 : Real) (Real.sqrt tau)) ↦ (u n).toFun r.1)
      (fun r ↦ uLim.toFun r.1) atTop)
    (hdu : ∀ z : timeL2 E (Real.sqrt tau), Tendsto
      (fun n ↦ inner Real (u n).deriv z) atTop
      (nhds (inner Real uLim.deriv z)))
    (hBackSq : MapsTo (fun s ↦ T - s ^ 2) (Icc (0 : Real) (Real.sqrt tau)) (Icc beta psi)) :
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    Tendsto (fun k ↦
      let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).topology
      let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).charted
      let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).smooth
      redDensity (X.term (subseq (co.φ k))).S T
        (Phi.map (co.φ k) x) (Phi.map (co.φ k) y) tau)
      atTop (nhds (redDensity L.S T x y tau)) := by
  have hCost := Compactness.Fields.FlowMetricConvergenceData.tendsto_lCost_of_timeH1
    Phi R bf hSrc hTgt beta psi cLow hcLow hBound hCovTail co hReg hLMetric
    hLimPreconnected T K0 tau htau x y hTermPreconnected hScalar hScalarLim
    delta hDeltaC1 hDeltaAtt hDeltaMap alpha alphaLim hTermAtt hLimSeg hLimA hLimB
    u uLim z0 hChart hRep hLimChart hLimRep Kc hKc hKChart huK hu hdu hBackSq
  have hRed := hCost.div_const (2 * Real.sqrt tau)
  have hExp := ((hRed.neg.sub_const
      (((Module.finrank Real E : Real) / 2) * Real.log tau)).sub_const
      (((Module.finrank Real E : Real) / 2) * Real.log (4 * Real.pi)))
  simpa only [Function.comp_def, redDensity, redLength] using
    Real.continuous_exp.continuousAt.tendsto.comp hExp

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume

open DifferentialGeometry.Analysis.Integration.Measure.Chart DifferentialGeometry.RicciFlow.Perelman

universe u uE uH

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem chart_weighted_integral (g : SmoothRiemannianMetric I M) (alpha : M)
    (F : M → ENNReal) (w : E → ENNReal) {B : Set E}
    (hB : MeasurableSet B) (hBt : B ⊆ (extChartAt I alpha).target) :
    ∫⁻ y in (extChartAt I alpha).symm '' B,
      w (extChartAt I alpha y) * F y ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g =
      ∫⁻ z in B, w z * (ENNReal.ofReal (chartDensity g alpha
        ((extChartAt I alpha).symm z)) * F ((extChartAt I alpha).symm z))
        ∂(modelHaar (E := E)) := by
  have h := Analysis.Integration.Measure.Parametric.riemVol_param_lint g (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I 1 alpha).symm
    (fun y => w (extChartAt I alpha y) * F y) hB hBt
  refine h.trans (setLIntegral_congr_fun hB fun z hz => ?_)
  change ENNReal.ofReal (Analysis.Integration.Measure.Parametric.paramDensity g (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I 1 alpha).symm z) *
    (w (extChartAt I alpha ((extChartAt I alpha).symm z)) *
      F ((extChartAt I alpha).symm z)) = _
  rw [paramDensity_extChartAt_symm g alpha (hBt hz), (extChartAt I alpha).right_inv (hBt hz)]
  ac_rfl

end Chart

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.tendsto_lintegral_mul_redDensity_chartParametrization
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat → Nat}
    (Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (R : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      SmoothRiemannianMetric I (L.atTime 0).M)
    (bf : Compactness.Fields.BumpFamily (I := I) Phi) (hSrc : Compactness.Fields.SourceIsSigmaCompact Phi)
    (beta psi : Real) (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hSrc beta psi)
    (T tau : Real) (x alpha : L.M) {B : Set E}
    (hTime : T - tau ∈ Icc beta psi)
    (hBChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      B ⊆ (extChartAt I alpha).target)
    (hBc : IsCompact B)
    (w : E → ENNReal)
    (hw : AEMeasurable w ((modelHaar (E := E)).restrict B))
    (hwInt : ∫⁻ z in B, w z ∂(modelHaar (E := E)) < ⊤)
    (hRedMeas : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ∀ᶠ k in atTop, AEMeasurable
        (fun z : E ↦
          let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
          let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).charted
          let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).smooth
          ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T
            (Phi.map (co.φ k) x)
            (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau))
        ((modelHaar (E := E)).restrict B))
    (hRedLim : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ∀ᵐ z ∂((modelHaar (E := E)).restrict B), Tendsto
        (fun k ↦
          let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
          let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).charted
          let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).smooth
          redDensity (X.term (subseq (co.φ k))).S T
            (Phi.map (co.φ k) x)
            (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau)
        atTop (nhds (redDensity L.S T x ((extChartAt I alpha).symm z) tau)))
    (Cred : NNReal)
    (hRedBd : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      ∀ᶠ k in atTop, ∀ᵐ z ∂((modelHaar (E := E)).restrict B),
        let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
        let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).charted
        let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).smooth
        ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T
          (Phi.map (co.φ k) x)
          (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau) ≤
            (Cred : ENNReal)) :
    let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
    let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
    let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    let : T2Space L.M := L.t2
    let : SigmaCompactSpace L.M := L.sigmaCompact
    Tendsto
      (fun k =>
        let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
        let : ChartedSpace H (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).charted
        let : IsManifold I ∞ (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).smooth
        let : T2Space (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).t2
        let : SigmaCompactSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).sigmaCompact
        ∫⁻ y in (Phi.chartParametrization (co.φ k) alpha) '' B,
          w ((Phi.chartParametrization (co.φ k) alpha).symm y) *
            ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) y tau)
            ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
              ((X.term (subseq (co.φ k))).S.metric (T - tau)))
      atTop (nhds (∫⁻ y in (extChartAt I alpha).symm '' B,
        w (extChartAt I alpha y) * ENNReal.ofReal (redDensity L.S T x y tau)
          ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := L.M) (co.gInf (T - tau)))) := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  exact co.tendsto_lintegral_mul_density_chartParametrization Phi R bf hSrc
    beta psi (T - tau) alpha
    (fun k =>
      let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).topology
      let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).charted
      let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).smooth
      fun y => redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) y tau)
    (fun y => redDensity L.S T x y tau)
    hTime hBChart hBc w hw hwInt hRedMeas hRedLim Cred hRedBd

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.lintegral_mul_redDensity_lt_top
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat → Nat}
    (Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (R : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      SmoothRiemannianMetric I (L.atTime 0).M)
    (bf : Compactness.Fields.BumpFamily (I := I) Phi) (hSrc : Compactness.Fields.SourceIsSigmaCompact Phi)
    (beta psi : Real) (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hSrc beta psi)
    (T tau : Real) (x alpha : L.M) {B : Set E}
    (hBChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      B ⊆ (extChartAt I alpha).target)
    (hBc : IsCompact B)
    (w : E → ENNReal)
    (hwInt : ∫⁻ z in B, w z ∂(modelHaar (E := E)) < ⊤)
    (hRedLim : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ∀ᵐ z ∂((modelHaar (E := E)).restrict B), Tendsto
        (fun k ↦
          let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
          let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).charted
          let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
            (X.term (subseq (co.φ k))).smooth
          redDensity (X.term (subseq (co.φ k))).S T
            (Phi.map (co.φ k) x)
            (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau)
        atTop (nhds (redDensity L.S T x ((extChartAt I alpha).symm z) tau)))
    (Cred : NNReal)
    (hRedBd : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      ∀ᶠ k in atTop, ∀ᵐ z ∂((modelHaar (E := E)).restrict B),
        let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
        let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).charted
        let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
          (X.term (subseq (co.φ k))).smooth
        ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T
          (Phi.map (co.φ k) x)
          (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau) ≤
            (Cred : ENNReal)) :
    let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
    let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
    let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    let : T2Space L.M := L.t2
    let : SigmaCompactSpace L.M := L.sigmaCompact
    (∫⁻ y in (extChartAt I alpha).symm '' B,
      w (extChartAt I alpha y) * ENNReal.ofReal (redDensity L.S T x y tau)
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := L.M) (co.gInf (T - tau))) < ⊤ := by
  let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
  let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
  let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : T2Space L.M := L.t2
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let μ : Measure E := (modelHaar (E := E)).restrict B
  let r : ℕ → E → ENNReal := fun k z =>
    let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
    let : ChartedSpace H (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).charted
    let : IsManifold I ∞ (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).smooth
    ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x)
      (Phi.map (co.φ k) ((extChartAt I alpha).symm z)) tau)
  let rInf : E → ENNReal := fun z =>
    ENNReal.ofReal (redDensity L.S T x ((extChartAt I alpha).symm z) tau)
  have hRBd : ∀ᶠ k in atTop, ∀ᵐ z ∂μ, r k z ≤ (Cred : ENNReal) := hRedBd
  have hRLim : ∀ᵐ z ∂μ, Tendsto (fun k => r k z) atTop (nhds (rInf z)) := by
    filter_upwards [hRedLim] with z hz
    exact (ENNReal.continuous_ofReal.tendsto _).comp hz
  have hRInf : ∀ᵐ z ∂μ, rInf z ≤ (Cred : ENNReal) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hRBd
    have hAll : ∀ᵐ z ∂μ, ∀ n : ℕ, r (n + N) z ≤ (Cred : ENNReal) :=
      ae_all_iff.2 fun n => hN (n + N) (Nat.le_add_left _ _)
    filter_upwards [hAll, hRLim] with z hz hlim
    exact le_of_tendsto' (hlim.comp (tendsto_add_atTop_nat N)) hz
  let gLim : SmoothRiemannianMetric I L.M := co.gInf (T - tau)
  let v : E → ℝ := fun z => chartDensity gLim alpha ((extChartAt I alpha).symm z)
  have hv : ContinuousOn v B :=
    (chartDensityOnE_contDiffOn gLim alpha).continuousOn.mono hBChart
  obtain ⟨C, hC⟩ := hBc.bddAbove_image hv
  have hvBd : ∀ z ∈ B, ENNReal.ofReal (v z) ≤ ENNReal.ofReal C :=
    fun z hz => ENNReal.ofReal_le_ofReal (hC ⟨z, hz, rfl⟩)
  have hIntBound : ∫⁻ z, w z * (ENNReal.ofReal (v z) * rInf z) ∂μ ≤
      ∫⁻ z, (ENNReal.ofReal C * (Cred : ENNReal)) * w z ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hBc.measurableSet, hRInf] with z hz hr
    exact (mul_le_mul' (le_refl (w z)) (mul_le_mul' (hvBd z hz) hr)).trans_eq (mul_comm _ _)
  have hFinite : ∫⁻ z, w z * (ENNReal.ofReal (v z) * rInf z) ∂μ < ⊤ := by
    apply hIntBound.trans_lt
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
    exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hwInt.ne).lt_top
  have hArea := chart_weighted_integral gLim alpha
    (fun y => ENNReal.ofReal (redDensity L.S T x y tau)) w hBc.measurableSet hBChart
  exact hArea.trans_lt hFinite

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume

open Filter MeasureTheory Set _root_.Manifold
open DifferentialGeometry.Analysis.Integration.Measure.Chart DifferentialGeometry.RicciFlow.Perelman
open scoped CompactlySupported ContDiff _root_.Manifold _root_.Topology ENNReal

universe u uE uH

section ChartPartition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev indices (f : C_c(M, ℝ)) : Finset M :=
  (Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M).toPartitionOfUnity.fintsupportOn
    (tsupport (f : M → ℝ)) f.hasCompactSupport

private abbrev carrier (f : C_c(M, ℝ)) (i : M) : Set M :=
  tsupport ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) i) ∩ tsupport (f : M → ℝ)

private abbrev image (f : C_c(M, ℝ)) (i : M) : Set E :=
  extChartAt I i '' carrier (I := I) f i

private theorem carrier_compact (f : C_c(M, ℝ)) (i : M) :
    IsCompact (carrier (I := I) f i) :=
  f.hasCompactSupport.of_isClosed_subset
    ((isClosed_tsupport _).inter (isClosed_tsupport _)) inter_subset_right

private theorem carrier_subset_source (f : C_c(M, ℝ)) (i : M) :
    carrier (I := I) f i ⊆ (extChartAt I i).source := by
  intro y hy
  rw [extChartAt_source]
  exact Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M i hy.1

private theorem image_compact (f : C_c(M, ℝ)) (i : M) :
    IsCompact (image (I := I) f i) :=
  (carrier_compact f i).image_of_continuousOn
    ((continuousOn_extChartAt i).mono (carrier_subset_source f i))

private theorem image_subset_target (f : C_c(M, ℝ)) (i : M) :
    image (I := I) f i ⊆ (extChartAt I i).target := by
  rintro _ ⟨y, hy, rfl⟩
  exact (extChartAt I i).map_source (carrier_subset_source f i hy)

end ChartPartition

section Flow

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D} {subseq : ℕ → ℕ}

local instance instTopologicalSpaceM : TopologicalSpace L.M := L.topology
local instance instChartedSpaceM : ChartedSpace H L.M := L.charted
local instance instT2SpaceM : T2Space L.M := L.t2
local instance instIsManifoldRealSomeENatTopM : IsManifold I ∞ L.M := L.smooth
local instance instSigmaCompactSpaceM : SigmaCompactSpace L.M := L.sigmaCompact
private local instance : MeasurableSpace L.M := borel L.M
private local instance : BorelSpace L.M := ⟨rfl⟩
local instance instTopologicalSpaceMeasureConvergence : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
local instance instChartedSpaceMeasureConvergence : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
local instance instT2SpaceMeasureConvergence : T2Space (L.atTime 0).M := (L.atTime 0).t2
local instance instIsManifoldMeasureConvergence : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
local instance instSigmaCompactSpaceMeasureConvergence : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
local instance instMeasurableSpaceMeasureConvergence : MeasurableSpace (L.atTime 0).M := borel (L.atTime 0).M
private local instance : BorelSpace (L.atTime 0).M := ⟨rfl⟩

local instance instTopologicalSpaceTerm (k : ℕ) : TopologicalSpace (X.term k).M := (X.term k).topology
private local instance (k : ℕ) : ChartedSpace H (X.term k).M := (X.term k).charted
local instance instT2SpaceTerm (k : ℕ) : T2Space (X.term k).M := (X.term k).t2
private local instance (k : ℕ) : IsManifold I ∞ (X.term k).M := (X.term k).smooth
local instance instSigmaCompactSpaceTerm (k : ℕ) : SigmaCompactSpace (X.term k).M := (X.term k).sigmaCompact
local instance instMeasurableSpaceTerm (k : ℕ) : MeasurableSpace (X.term k).M := borel (X.term k).M
private local instance (k : ℕ) : BorelSpace (X.term k).M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

variable {Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq}
  {R : SmoothRiemannianMetric I L.M} {bf : Compactness.Fields.BumpFamily (I := I) Phi}
  {hSrc : Compactness.Fields.SourceIsSigmaCompact Phi} (hTgt : Compactness.Fields.TargetIsSigmaCompact Phi)
  {beta psi : ℝ}

private theorem limit_positive_chart_decomposition
    (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hSrc beta psi)
    (T tau : ℝ) (x : L.M) (f g : C_c(L.M, ℝ))
    (hgSupp : tsupport (g : L.M → ℝ) ⊆ tsupport (f : L.M → ℝ))
    (hd : ∀ i ∈ indices (I := I) (M := L.M) f,
      AEMeasurable (fun y => ENNReal.ofReal (redDensity L.S T x y tau))
        ((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (L.atTime 0).M) (co.gInf (T - tau))).restrict
          (carrier (I := I) (M := L.M) f i))) :
    ∫⁻ y, ENNReal.ofReal (g y)
        ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (L.atTime 0).M) (co.gInf (T - tau))).withDensity
          (fun y => ENNReal.ofReal (redDensity L.S T x y tau)) =
      ∑ i ∈ indices (I := I) (M := L.M) f,
        ∫⁻ y in (extChartAt I i).symm '' image (I := I) (M := L.M) f i,
        ENNReal.ofReal
          ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i ((extChartAt I i).symm (extChartAt I i y)) *
            g ((extChartAt I i).symm (extChartAt I i y))) *
          ENNReal.ofReal (redDensity L.S T x y tau)
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (L.atTime 0).M) (co.gInf (T - tau)) := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : T2Space L.M := L.t2
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : MeasurableSpace L.M := borel L.M
  let : BorelSpace L.M := ⟨rfl⟩
  have hF : Function.support (fun y => ENNReal.ofReal (g y)) ⊆
      tsupport (f : L.M → ℝ) := by
    intro y hy
    apply hgSupp
    apply subset_tsupport _
    intro hz
    exact hy (by simp only [hz, ENNReal.ofReal_zero])
  have h := @Analysis.Integration.Measure.Chart.PartitionOfUnity.lintegral_withDensity_eq_sum_chartAtlasPOU
    E _ _ _ H _ I L.M L.topology L.charted L.smooth L.t2 L.sigmaCompact
    (borel L.M) ⟨rfl⟩
    (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (L.atTime 0).M) (co.gInf (T - tau)))
    (fun y => ENNReal.ofReal (redDensity L.S T x y tau))
    (tsupport (f : L.M → ℝ)) f.hasCompactSupport
    (fun y => ENNReal.ofReal (g y)) g.continuous.measurable.ennreal_ofReal hF hd
  simpa only [indices, image, carrier,
    ENNReal.ofReal_mul ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M).nonneg _ _)] using! h

private theorem source_positive_chart_decomposition [I.Boundaryless]
    (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hSrc beta psi)
    (T tau : ℝ) (x : L.M) (f g : C_c(L.M, ℝ))
    (hgSupp : tsupport (g : L.M → ℝ) ⊆ tsupport (f : L.M → ℝ))
    (hd : ∀ᶠ k in atTop,
      let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
      let : ChartedSpace H (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).charted
      let : T2Space (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).t2
      let : IsManifold I ∞ (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).smooth
      let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).sigmaCompact
      let : MeasurableSpace (X.term (subseq (co.φ k))).M := borel _
      ∀ i ∈ indices (I := I) (M := L.M) f,
        AEMeasurable
          (fun y => ENNReal.ofReal
            (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) y tau))
          ((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
              ((X.term (subseq (co.φ k))).S.metric (T - tau))).restrict
            ((Phi.partialDiffeomorph (co.φ k)) '' carrier (I := I) (M := L.M) f i))) :
    ∀ᶠ k in atTop,
      let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
      let : ChartedSpace H (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).charted
      let : T2Space (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).t2
      let : IsManifold I ∞ (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).smooth
      let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).sigmaCompact
      let : MeasurableSpace (X.term (subseq (co.φ k))).M := borel _
      let e := Phi.partialDiffeomorph (co.φ k)
      let vol := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.metric (T - tau))
      let d := fun y => ENNReal.ofReal
        (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) y tau)
      ∫⁻ y, ENNReal.ofReal (g y)
        ∂Measure.map e.symm
          ((redDensityMeasure (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) tau).restrict
            e.target) =
        ∑ i ∈ indices (I := I) (M := L.M) f,
          ∫⁻ y in Phi.chartParametrization (co.φ k) i '' image (I := I) (M := L.M) f i,
            ENNReal.ofReal
              ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i
                  ((extChartAt I i).symm ((Phi.chartParametrization (co.φ k) i).symm y)) *
                g ((extChartAt I i).symm ((Phi.chartParametrization (co.φ k) i).symm y))) *
              d y ∂vol := by
  obtain ⟨k0, hk0⟩ := Phi.source_subset f.hasCompactSupport
  filter_upwards [Filter.eventually_ge_atTop k0, hd] with k hk hdk
  let : TopologicalSpace (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).topology
  let : ChartedSpace H (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).charted
  let : T2Space (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).t2
  let : IsManifold I ∞ (X.term (subseq (co.φ k))).M := (X.term (subseq (co.φ k))).smooth
  let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
    (X.term (subseq (co.φ k))).sigmaCompact
  let : MeasurableSpace (X.term (subseq (co.φ k))).M := borel _
  let : BorelSpace (X.term (subseq (co.φ k))).M := ⟨rfl⟩
  have hcover : tsupport (f : L.M → ℝ) ⊆ Phi.source (co.φ k) :=
    hk0 (co.φ k) (hk.trans (co.strictMono.id_le k))
  have hF : Function.support (fun y => ENNReal.ofReal (g y)) ⊆
      tsupport (f : L.M → ℝ) := by
    intro y hy
    apply hgSupp
    apply subset_tsupport _
    intro hz
    exact hy (by simp only [hz, ENNReal.ofReal_zero])
  have h := OpenPartialHomeomorph.lintegral_map_symm_withDensity_eq_sum_chartAtlasPOU
    (I := I) (Phi.partialDiffeomorph (co.φ k)).toOpenPartialHomeomorph
    (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
      ((X.term (subseq (co.φ k))).S.metric (T - tau)))
    (fun y => ENNReal.ofReal
      (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) y tau))
    f.hasCompactSupport (fun y => ENNReal.ofReal (g y))
    g.continuous.measurable.ennreal_ofReal hF (fun _ _ _ hy => hcover hy.2) hdk
  simpa only [indices, image, carrier, redDensityMeasure, Compactness.Foundations.PointedCGHMaps.chartParametrization,
    ENNReal.ofReal_mul ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M).nonneg _ _)] using! h

variable [I.Boundaryless]

private def sourceMeasure
    (co : Compactness.Fields.FlowMetricConvergenceData Phi R bf hSrc beta psi)
    (T tau : ℝ) (x : L.M) (k : ℕ) : Measure L.M :=
  Measure.map (Phi.partialDiffeomorph (co.φ k)).symm
    ((redDensityMeasure (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) tau).restrict
      (Phi.partialDiffeomorph (co.φ k)).target)

private def limitMeasure
    (co : Compactness.Fields.FlowMetricConvergenceData Phi R bf hSrc beta psi)
    (T tau : ℝ) (x : L.M) : Measure L.M :=
  (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (L.atTime 0).M) (co.gInf (T - tau))).withDensity
    (fun y => ENNReal.ofReal (redDensity L.S T x y tau))

private theorem test_lintegral_convergence
    (co : Compactness.Fields.FlowMetricConvergenceData Phi R bf hSrc beta psi)
    (T tau : ℝ) (x : L.M) (hTime : T - tau ∈ Icc beta psi)
    (f g : C_c(L.M, ℝ))
    (hgSupp : tsupport (g : L.M → ℝ) ⊆ tsupport (f : L.M → ℝ))
    (hSrcDens : ∀ᶠ k in atTop, ∀ i ∈ indices (I := I) (M := L.M) f,
      AEMeasurable (fun y => ENNReal.ofReal
        (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) y tau))
        ((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
            ((X.term (subseq (co.φ k))).S.metric (T - tau))).restrict
          ((Phi.partialDiffeomorph (co.φ k)) '' carrier (I := I) (M := L.M) f i)))
    (hLimDens : ∀ i ∈ indices (I := I) (M := L.M) f,
      AEMeasurable (fun y => ENNReal.ofReal (redDensity L.S T x y tau))
        ((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (L.atTime 0).M) (co.gInf (T - tau))).restrict
          (carrier (I := I) (M := L.M) f i)))
    (hRedMeas : ∀ i ∈ indices (I := I) (M := L.M) f, ∀ᶠ k in atTop,
      AEMeasurable (fun z => ENNReal.ofReal
        (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x)
          (Phi.map (co.φ k) ((extChartAt I i).symm z)) tau))
        ((modelHaar (E := E)).restrict (image (I := I) (M := L.M) f i)))
    (hRedLim : ∀ i ∈ indices (I := I) (M := L.M) f,
      ∀ᵐ z ∂((modelHaar (E := E)).restrict (image (I := I) (M := L.M) f i)),
      Tendsto (fun k => redDensity (X.term (subseq (co.φ k))).S T
        (Phi.map (co.φ k) x) (Phi.map (co.φ k) ((extChartAt I i).symm z)) tau)
        atTop (𝓝 (redDensity L.S T x ((extChartAt I i).symm z) tau)))
    (Cred : L.M → NNReal)
    (hRedBd : ∀ i ∈ indices (I := I) (M := L.M) f, ∀ᶠ k in atTop,
      ∀ᵐ z ∂((modelHaar (E := E)).restrict (image (I := I) (M := L.M) f i)),
      ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x)
        (Phi.map (co.φ k) ((extChartAt I i).symm z)) tau) ≤ (Cred i : ENNReal)) :
    Tendsto (fun k => ∫⁻ y, ENNReal.ofReal (g y) ∂sourceMeasure co T tau x k) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (g y) ∂limitMeasure co T tau x)) ∧
      (∫⁻ y, ENNReal.ofReal (g y) ∂limitMeasure co T tau x) < ⊤ := by
  classical
  let w : L.M → E → ENNReal := fun i z => ENNReal.ofReal
    ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i ((extChartAt I i).symm z) * g ((extChartAt I i).symm z))
  let p : L.M → ℕ → ENNReal := fun i k =>
    ∫⁻ y in Phi.chartParametrization (co.φ k) i '' image (I := I) (M := L.M) f i,
      w i ((Phi.chartParametrization (co.φ k) i).symm y) *
        ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) y tau)
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
          ((X.term (subseq (co.φ k))).S.metric (T - tau))
  let q : L.M → ENNReal := fun i =>
    ∫⁻ y in (extChartAt I i).symm '' image (I := I) (M := L.M) f i,
      w i (extChartAt I i y) * ENNReal.ofReal (redDensity L.S T x y tau)
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (L.atTime 0).M) (co.gInf (T - tau))
  have hpq : ∀ i ∈ indices (I := I) (M := L.M) f, Tendsto (p i) atTop (𝓝 (q i)) ∧ q i < ⊤ := by
    intro i hi
    have hB := image_compact (I := I) f i
    have ht := image_subset_target (I := I) f i
    have hc : ContinuousOn
        (fun z => (Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i ((extChartAt I i).symm z) *
          g ((extChartAt I i).symm z)) (image (I := I) (M := L.M) f i) :=
      ((((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i).contMDiff.continuous.mul g.continuous).comp_continuousOn
        (continuousOn_extChartAt_symm i)).mono ht
    have hw : AEMeasurable (w i) ((modelHaar (E := E)).restrict (image (I := I) (M := L.M) f i)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable hB.measurableSet
    have hwInt : ∫⁻ z in image (I := I) (M := L.M) f i, w i z ∂modelHaar < ⊤ :=
      (hc.integrableOn_compact hB (μ := modelHaar)).lintegral_lt_top
    exact ⟨Compactness.Fields.FlowMetricConvergenceData.tendsto_lintegral_mul_redDensity_chartParametrization
      Phi R bf hSrc beta psi co T tau x i hTime ht hB (w i) hw hwInt
      (hRedMeas i hi) (hRedLim i hi) (Cred i) (hRedBd i hi),
      Compactness.Fields.FlowMetricConvergenceData.lintegral_mul_redDensity_lt_top
        Phi R bf hSrc beta psi co T tau x i ht hB (w i) hwInt
        (hRedLim i hi) (Cred i) (hRedBd i hi)⟩
  have hSource : ∀ᶠ k in atTop,
      (∫⁻ y, ENNReal.ofReal (g y) ∂sourceMeasure co T tau x k) =
        ∑ i ∈ indices (I := I) (M := L.M) f, p i k :=
    source_positive_chart_decomposition
      co T tau x f g hgSupp hSrcDens
  have hLimit : (∫⁻ y, ENNReal.ofReal (g y) ∂limitMeasure co T tau x) =
      ∑ i ∈ indices (I := I) (M := L.M) f, q i :=
    limit_positive_chart_decomposition
      co T tau x f g hgSupp hLimDens
  rw [hLimit]
  exact ⟨(tendsto_finsetSum _ fun i hi => (hpq i hi).1).congr'
    (Filter.EventuallyEq.symm hSource),
    (ENNReal.sum_ne_top.mpr fun i hi => (hpq i hi).2.ne).lt_top⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.tendsto_integral_map_redDensityMeasure
    (co : Compactness.Fields.FlowMetricConvergenceData Phi R bf hSrc beta psi)
    (T tau : ℝ) (x : L.M) (hTime : T - tau ∈ Icc beta psi)
    (f : C_c(L.M, ℝ))
    (hSrcDens : ∀ᶠ k in atTop, ∀ i ∈ (Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M).toPartitionOfUnity.fintsupportOn
        (tsupport (f : L.M → ℝ)) f.hasCompactSupport,
      AEMeasurable (fun y => ENNReal.ofReal
        (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) y tau))
        ((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
            ((X.term (subseq (co.φ k))).S.metric (T - tau))).restrict
          ((Phi.partialDiffeomorph (co.φ k)) ''
            (tsupport ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i) ∩ tsupport (f : L.M → ℝ)))))
    (hLimDens : ∀ i ∈ (Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M).toPartitionOfUnity.fintsupportOn
        (tsupport (f : L.M → ℝ)) f.hasCompactSupport,
      AEMeasurable (fun y => ENNReal.ofReal (redDensity L.S T x y tau))
        ((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (L.atTime 0).M) (co.gInf (T - tau))).restrict
          (tsupport ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i) ∩ tsupport (f : L.M → ℝ))))
    (hRedMeas : ∀ i ∈ (Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M).toPartitionOfUnity.fintsupportOn
        (tsupport (f : L.M → ℝ)) f.hasCompactSupport, ∀ᶠ k in atTop,
      AEMeasurable (fun z => ENNReal.ofReal
        (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x)
          (Phi.map (co.φ k) ((extChartAt I i).symm z)) tau))
        ((modelHaar (E := E)).restrict (extChartAt I i ''
          (tsupport ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i) ∩ tsupport (f : L.M → ℝ)))))
    (hRedLim : ∀ i ∈ (Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M).toPartitionOfUnity.fintsupportOn
        (tsupport (f : L.M → ℝ)) f.hasCompactSupport,
      ∀ᵐ z ∂((modelHaar (E := E)).restrict (extChartAt I i ''
          (tsupport ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i) ∩ tsupport (f : L.M → ℝ)))),
      Tendsto (fun k => redDensity (X.term (subseq (co.φ k))).S T
        (Phi.map (co.φ k) x) (Phi.map (co.φ k) ((extChartAt I i).symm z)) tau)
        atTop (𝓝 (redDensity L.S T x ((extChartAt I i).symm z) tau)))
    (Cred : L.M → NNReal)
    (hRedBd : ∀ i ∈ (Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M).toPartitionOfUnity.fintsupportOn
        (tsupport (f : L.M → ℝ)) f.hasCompactSupport, ∀ᶠ k in atTop,
      ∀ᵐ z ∂((modelHaar (E := E)).restrict (extChartAt I i ''
          (tsupport ((Analysis.Integration.Measure.Riemannian.chartAtlasPOU I L.M) i) ∩ tsupport (f : L.M → ℝ)))),
      ENNReal.ofReal (redDensity (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x)
        (Phi.map (co.φ k) ((extChartAt I i).symm z)) tau) ≤ (Cred i : ENNReal)) :
    Tendsto (fun k => ∫ y, f y ∂(Measure.map (Phi.partialDiffeomorph (co.φ k)).symm
        ((redDensityMeasure (X.term (subseq (co.φ k))).S T (Phi.map (co.φ k) x) tau).restrict
          (Phi.partialDiffeomorph (co.φ k)).target))) atTop
      (𝓝 (∫ y, f y ∂((Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := (L.atTime 0).M)
        (co.gInf (T - tau))).withDensity (fun y => ENNReal.ofReal (redDensity L.S T x y tau))))) := by
  change Tendsto (fun k => ∫ y, f y ∂sourceMeasure co T tau x k) atTop
    (𝓝 (∫ y, f y ∂limitMeasure co T tau x))
  have hsupp (q : C_c(L.M, ℝ)) :
      tsupport (q.nnrealPart.toReal : L.M → ℝ) ⊆ tsupport (q : L.M → ℝ) := by
    apply closure_mono
    intro y hy hz
    exact hy (by simp [hz])
  have hnegSupp : tsupport ((-f).nnrealPart.toReal : L.M → ℝ) ⊆
      tsupport (f : L.M → ℝ) := by
    simpa only [CompactlySupportedContinuousMap.coe_neg, tsupport_neg] using hsupp (-f)
  have hp := test_lintegral_convergence co T tau x hTime f f.nnrealPart.toReal
    (hsupp f)
    hSrcDens hLimDens hRedMeas hRedLim Cred hRedBd
  have hn := test_lintegral_convergence co T tau x hTime f (-f).nnrealPart.toReal
    hnegSupp
    hSrcDens hLimDens hRedMeas hRedLim Cred hRedBd
  have hip : Integrable (fun y => f.nnrealPart.toReal y) (limitMeasure co T tau x) :=
    (lintegral_ofReal_ne_top_iff_integrable
      f.nnrealPart.toReal.continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => by simp)).mp hp.2.ne
  have hin : Integrable (fun y => (-f).nnrealPart.toReal y) (limitMeasure co T tau x) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (-f).nnrealPart.toReal.continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => by simp)).mp hn.2.ne
  have hf : Integrable (fun y => f y) (limitMeasure co T tau x) := by
    rw [← CompactlySupportedContinuousMap.nnrealPart_sub_nnrealPart_neg f]
    exact hip.sub hin
  apply tendsto_integral_of_tendsto_lintegral_pos_neg
    (F := fun (_ : ℕ) (y : L.M) => f y)
    (Eventually.of_forall fun _ => f.continuous.aestronglyMeasurable) hf
  · simpa only [sourceMeasure, CompactlySupportedContinuousMap.toReal_apply,
      CompactlySupportedContinuousMap.nnrealPart_apply, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal, Real.toNNReal_coe] using hp.1
  · simpa only [sourceMeasure, CompactlySupportedContinuousMap.toReal_apply,
      CompactlySupportedContinuousMap.nnrealPart_apply, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal, Real.toNNReal_coe, CompactlySupportedContinuousMap.coe_neg,
      Pi.neg_apply] using hn.1

end Flow

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume

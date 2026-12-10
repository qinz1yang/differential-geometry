module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.Existence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Segment.RegularizedComparison
public import Mathlib.Topology.Order.WithTop
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Convergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length
public import Mathlib.Topology.Separation.CompletelyRegular
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Segment.Value

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.RicciFlow.Perelman
universe u uE uH

section UpperBound

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.eventually_lSegmentValue_lt_lLength_add
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat → Nat}
    (Phi : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq)
    (R : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      SmoothRiemannianMetric I (L.atTime 0).M)
    (bf : Compactness.Fields.BumpFamily (I := I) Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (beta psi : Real) (cLow : Real) (hcLow : 0 < cLow)
    (hbound : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      ∀ (k : Nat) (t : Real), t ∈ Icc beta psi →
        ∀ (y : Compactness.Foundations.SourceDomain (I := I) Phi k)
          (v : let : TopologicalSpace (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomTop (I := I) Phi k
            let : ChartedSpace H (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomCharted (I := I) Phi k
            TangentSpace I y),
          cLow * R.inner (y : (L.atTime 0).M) v v ≤
            let : TopologicalSpace (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
                Compactness.Foundations.sourceDomTop (I := I) Phi k
            let : ChartedSpace H (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomCharted (I := I) Phi k
            let : IsManifold I ∞ (Compactness.Foundations.SourceDomain (I := I) Phi k) :=
              Compactness.Foundations.sourceDomSmooth (I := I) Phi k
            (Compactness.Fields.sourceMetric (I := I) Phi k t).inner y v v)
    (hcovTail : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : T2Space (L.atTime 0).M := (L.atTime 0).t2
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
        let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
      ∀ q : Nat, q ≤ 2 → ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Icc beta psi →
        ∀ z : (L.atTime 0).M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (Compactness.Fields.gSeqExt (I := I) Phi R bf hsrc k t) R z ≤ C)
    (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Phi R bf hsrc beta psi)
    (htime : Icc beta psi ⊆ X.D.carrier)
    (hLmetric : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : T2Space (L.atTime 0).M := (L.atTime 0).t2
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
        let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
        let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
        let : T2Space L.M := L.t2
        let : IsManifold I ∞ L.M := L.smooth
        let : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t ∈ Icc beta psi, L.S.metric t = co.gInf t)
    (T a b : Real) (ha : 0 ≤ a) (hab : a ≤ b)
    (alpha : Real → (L.atTime 0).M)
    (halpha : let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
      let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
      let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
      ContMDiff 𝓘(Real, Real) I 1 alpha)
    (hback : MapsTo (fun s ↦ T - s) (Icc a b) (Icc beta psi))
    (Ω : (k : Nat) → Set ((X.term (subseq (co.φ k))).M × Real))
    (hpreconnected : ∀ k,
      let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
        (X.term (subseq (co.φ k))).topology
      PreconnectedSpace (X.term (subseq (co.φ k))).M)
    (hscalar : ∀ᶠ k in atTop,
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
      BddBelow ((fun q : (X.term (subseq (co.φ k))).M × Real =>
        (X.term (subseq (co.φ k))).S.scalar q.2 q.1) '' Ω k))
    (hseg : ∀ᶠ k in atTop,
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
        Manifold.locallyCompact_of_finiteDimensional (M := (X.term (subseq (co.φ k))).M) I
      let : RegularSpace (X.term (subseq (co.φ k))).M := inferInstance
      let : PreconnectedSpace (X.term (subseq (co.φ k))).M := hpreconnected k
      isFiniteActionLCurve (X.term (subseq (co.φ k))).S T (Ω k) a b
        (fun r ↦ Phi.map (co.φ k) (alpha r)))
    {ε : Real} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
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
        Manifold.locallyCompact_of_finiteDimensional (M := (X.term (subseq (co.φ k))).M) I
      let : RegularSpace (X.term (subseq (co.φ k))).M := inferInstance
      let : PreconnectedSpace (X.term (subseq (co.φ k))).M := hpreconnected k
      lSegmentValue (X.term (subseq (co.φ k))).S T (Ω k) a b
          (Phi.map (co.φ k) (alpha a)) (Phi.map (co.φ k) (alpha b)) <
        let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
        let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
        let : T2Space (L.atTime 0).M := (L.atTime 0).t2
        let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
        let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
        let : TopologicalSpace L.M := L.topology
        let : ChartedSpace H L.M := L.charted
        let : T2Space L.M := L.t2
        let : IsManifold I ∞ L.M := L.smooth
        let : SigmaCompactSpace L.M := L.sigmaCompact
        ((lLength L.S T alpha a b + ε : Real) : WithTop Real) := by
  let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
  let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
  let : T2Space (L.atTime 0).M := (L.atTime 0).t2
  let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (L.atTime 0).M := by
    change IsManifold I ∞ (L.atTime 0).M
    infer_instance
  let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : T2Space L.M := L.t2
  let : IsManifold I ∞ L.M := L.smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) L.M := by
    change IsManifold I ∞ L.M
    infer_instance
  let : SigmaCompactSpace L.M := L.sigmaCompact
  have hconv := Compactness.Fields.FlowMetricConvergenceData.tendsto_lLength_map
    (I := I) Phi R bf hsrc htgt beta psi cLow hcLow
    hbound hcovTail co htime hLmetric T a b alpha halpha
    (by simpa only [uIcc_of_le hab] using hback)
  have haction : ∀ᶠ k in atTop,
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
      lLength (X.term (subseq (co.φ k))).S T
        (fun r ↦ Phi.map (co.φ k) (alpha r)) a b <
          lLength L.S T alpha a b + ε := by
    exact hconv.eventually_lt_const (by linarith)
  filter_upwards [hscalar, hseg, haction] with k hscalar_k hseg_k haction_k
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
    Manifold.locallyCompact_of_finiteDimensional (M := (X.term (subseq (co.φ k))).M) I
  let : RegularSpace (X.term (subseq (co.φ k))).M := inferInstance
  let : PreconnectedSpace (X.term (subseq (co.φ k))).M := hpreconnected k
  obtain ⟨m, hm⟩ := hscalar_k
  have hR : ∀ q ∈ Ω k, -(-m) ≤ (X.term (subseq (co.φ k))).S.scalar q.2 q.1 := by
    intro q hq
    simpa only [neg_neg] using hm ⟨q, hq, rfl⟩
  calc
    lSegmentValue (X.term (subseq (co.φ k))).S T (Ω k) a b
        (Phi.map (co.φ k) (alpha a)) (Phi.map (co.φ k) (alpha b)) ≤
        (lLength (X.term (subseq (co.φ k))).S T
          (fun r ↦ Phi.map (co.φ k) (alpha r)) a b : WithTop Real) := by
      exact lSegmentValue_le_lLength (X.term (subseq (co.φ k))).S T (-m) (Ω k) ha hab hR
        _ _ _ hseg_k rfl rfl
    _ < ((lLength L.S T alpha a b + ε : Real) : WithTop Real) :=
      WithTop.coe_lt_coe.mpr haction_k

end UpperBound

section Sobolev

open Function MeasureTheory
open Analysis.Parabolic.TimeSobolev DifferentialGeometry.RicciFlow
open scoped _root_.Topology Interval

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

private theorem tendsto_of_eventually_lt_add_of_le_liminf
    (A : Nat → Real) (A0 : Real)
    (hUpper : ∀ ε : Real, 0 < ε → ∀ᶠ k in atTop, A k < A0 + ε)
    (hLow : A0 ≤ liminf A atTop)
    (hAlo : IsBoundedUnder (· ≥ ·) atTop A) :
    Tendsto A atTop (nhds A0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    exact eventually_lt_of_lt_liminf (hc.trans_le hLow) hAlo
  · intro c hc
    filter_upwards [hUpper (c - A0) (sub_pos.mpr hc)] with k hk
    linarith only [hk]

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.tendsto_lSegmentValue_of_timeH1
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
    (T a b K0 : Real) (ha : 0 ≤ a) (hab : a ≤ b)
    (x y : L.M) (ΩLim : Set (L.M × Real))
    (Ω : (k : Nat) → Set ((X.term (subseq (co.φ k))).M × Real))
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
      ∀ q ∈ Ω k, -K0 ≤ (X.term (subseq (co.φ k))).S.scalar q.2 q.1)
    (hScalarLim : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : T2Space L.M := L.t2
      let : IsManifold I ∞ L.M := L.smooth
      let : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ q ∈ ΩLim, -K0 ≤ L.S.scalar q.2 q.1)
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
      isLSegmentMinimizer L.S T ΩLim (a ^ 2) (b ^ 2) x y delta)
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
      isFiniteActionLCurve (X.term (subseq (co.φ k))).S T (Ω k)
        (a ^ 2) (b ^ 2) (fun r ↦ Phi.map (co.φ k) (delta r)))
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
      isLSegmentMinimizer (X.term (subseq (co.φ k))).S T (Ω k)
        (a ^ 2) (b ^ 2) (Phi.map (co.φ k) x) (Phi.map (co.φ k) y)
        (squareRootReparametrization (fun s ↦ Phi.map (co.φ k) (alpha k s))))
    (hLimSeg : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      let : T2Space L.M := L.t2
      let : LocallyCompactSpace L.M := Manifold.locallyCompact_of_finiteDimensional I
      let : RegularSpace L.M := inferInstance
      let : PreconnectedSpace L.M := hLimPreconnected
      isFiniteActionLCurve L.S T ΩLim (a ^ 2) (b ^ 2) (squareRootReparametrization alphaLim))
    (hLimA : squareRootReparametrization alphaLim (a ^ 2) = x)
    (hLimB : squareRootReparametrization alphaLim (b ^ 2) = y)
    (u : Nat → timeH1 E (b - a)) (uLim : timeH1 E (b - a))
    (z0 : L.M)
    (hChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      ∀ n, MapsTo (alpha n) (Icc a b) (chartAt H z0).source)
    (hRep : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      ∀ n, EqOn (u n).toFun
        (fun r ↦ extChartAt I z0 (alpha n (a + r))) (Icc (0 : Real) (b - a)))
    (hLimChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      MapsTo alphaLim (Icc a b) (chartAt H z0).source)
    (hLimRep : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      EqOn uLim.toFun
        (fun r ↦ extChartAt I z0 (alphaLim (a + r))) (Icc (0 : Real) (b - a)))
    (Kc : Set E) (hKc : IsCompact Kc)
    (hKChart : let : TopologicalSpace L.M := L.topology
      let : ChartedSpace H L.M := L.charted
      let : IsManifold I ∞ L.M := L.smooth
      Kc ⊆ (extChartAt I z0).target)
    (huK : ∀ n (r : Icc (0 : Real) (b - a)), (u n).toFun r.1 ∈ Kc)
    (hu : TendstoUniformly
      (fun n (r : Icc (0 : Real) (b - a)) ↦ (u n).toFun r.1)
      (fun r ↦ uLim.toFun r.1) atTop)
    (hdu : ∀ z : timeL2 E (b - a), Tendsto
      (fun n ↦ inner Real (u n).deriv z) atTop
      (nhds (inner Real uLim.deriv z)))
    (hBackSq : MapsTo (fun s ↦ T - s ^ 2) (Icc a b) (Icc beta psi)) :
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    let : T2Space L.M := L.t2
    let : LocallyCompactSpace L.M := Manifold.locallyCompact_of_finiteDimensional I
    let : RegularSpace L.M := inferInstance
    let : PreconnectedSpace L.M := hLimPreconnected
    Tendsto (fun k ↦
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
      lSegmentValue (X.term (subseq (co.φ k))).S T (Ω k)
        (a ^ 2) (b ^ 2) (Phi.map (co.φ k) x) (Phi.map (co.φ k) y))
      atTop (nhds (lSegmentValue L.S T ΩLim (a ^ 2) (b ^ 2) x y)) := by
  classical
  let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
  let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
  let : T2Space (L.atTime 0).M := (L.atTime 0).t2
  let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
  let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : T2Space L.M := L.t2
  let : IsManifold I ∞ L.M := L.smooth
  let : IsManifold I 1 L.M := by
    exact IsManifold.of_le (n := ∞)
      (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : LocallyCompactSpace L.M := Manifold.locallyCompact_of_finiteDimensional I
  let : RegularSpace L.M := instRegularSpaceOfWeaklyLocallyCompactSpaceOfR1Space
  let : PreconnectedSpace L.M := hLimPreconnected
  have hb : 0 ≤ b := ha.trans hab
  have habSq : a ^ 2 ≤ b ^ 2 := (sq_le_sq₀ ha hb).2 hab
  have hBackRaw : MapsTo (fun s ↦ T - s) (Icc (a ^ 2) (b ^ 2)) (Icc beta psi) := by
    intro t ht
    have ht0 : 0 ≤ t := (sq_nonneg a).trans ht.1
    have hs : Real.sqrt t ∈ Icc a b := by
      constructor
      · simpa only [Real.sqrt_sq ha] using Real.sqrt_le_sqrt ht.1
      · simpa only [Real.sqrt_sq hb] using Real.sqrt_le_sqrt ht.2
    simpa only [Real.sq_sqrt ht0] using hBackSq hs
  let A : Nat → Real := fun k ↦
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
    lRegularizedAction (X.term (subseq (co.φ k))).S T
      (fun s ↦ Phi.map (co.φ k) (alpha k s)) a b
  let A0 : Real := lLength L.S T delta (a ^ 2) (b ^ 2)
  let V : Nat → WithTop Real := fun k ↦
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
    lSegmentValue (X.term (subseq (co.φ k))).S T (Ω k)
      (a ^ 2) (b ^ 2) (Phi.map (co.φ k) x) (Phi.map (co.φ k) y)
  let V0 : WithTop Real := lSegmentValue L.S T ΩLim (a ^ 2) (b ^ 2) x y
  have hVal : V =ᶠ[atTop] fun k => (A k : WithTop Real) := by
    filter_upwards [hTermAtt] with k hTermAttK
    let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).topology
    let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).charted
    let : T2Space (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).smooth
    let : IsManifold I 1 (X.term (subseq (co.φ k))).M := by
      exact IsManifold.of_le (n := ∞)
        (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
    let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).sigmaCompact
    let : LocallyCompactSpace (X.term (subseq (co.φ k))).M :=
      Manifold.locallyCompact_of_finiteDimensional I
    let : RegularSpace (X.term (subseq (co.φ k))).M :=
      instRegularSpaceOfWeaklyLocallyCompactSpaceOfR1Space
    let : PreconnectedSpace (X.term (subseq (co.φ k))).M := hTermPreconnected k
    calc
      V k = (lLength (X.term (subseq (co.φ k))).S T
          (squareRootReparametrization (fun s ↦ Phi.map (co.φ k) (alpha k s)))
          (a ^ 2) (b ^ 2) : WithTop Real) := hTermAttK.2.2.2
      _ = (A k : WithTop Real) := congrArg (fun r : Real ↦ (r : WithTop Real))
        (lLength_squareRootReparametrization_sq (I := I) (X.term (subseq (co.φ k))).S T
          (fun s ↦ Phi.map (co.φ k) (alpha k s)) a b ha hb)
  have hVal0 : V0 = (A0 : WithTop Real) := (hDeltaAtt).2.2.2
  have hTime : Icc beta psi ⊆ X.D.carrier := hReg.trans X.D.regular_subset
  have hUpper (ε : Real) (hε : 0 < ε) :
      ∀ᶠ k in atTop, A k < A0 + ε := by
    have h := Compactness.Fields.FlowMetricConvergenceData.eventually_lSegmentValue_lt_lLength_add
      (I := I) (X := X) (L := L) (subseq := subseq) Phi R bf hSrc hTgt beta psi cLow hcLow
      hBound hCovTail co hTime hLMetric T (a ^ 2) (b ^ 2) (sq_nonneg a)
      habSq delta hDeltaC1 hBackRaw Ω hTermPreconnected
      (by
        filter_upwards [hScalar] with k hk
        refine ⟨-K0, ?_⟩
        rintro z ⟨q, hq, rfl⟩
        exact hk q hq)
      hDeltaMap hε
    filter_upwards [h, hVal] with k hk hValK
    rw [hDeltaAtt.2.1, hDeltaAtt.2.2.1] at hk
    change V k < ((A0 + ε : Real) : WithTop Real) at hk
    rw [hValK] at hk
    exact WithTop.coe_lt_coe.mp hk
  have hLsc : lRegularizedAction L.S T alphaLim a b ≤ liminf A atTop := by
    exact Compactness.Fields.FlowMetricConvergenceData.lRegularizedAction_le_liminf_of_timeH1
        (I := I) (X := X) (L := L) (subseq := subseq) Phi R bf hSrc hTgt beta psi cLow hcLow
        hBound hCovTail co hReg hLMetric T a b hab z0 alpha alphaLim
        u uLim hChart hRep hLimChart hLimRep Kc hKc
        hKChart huK hu hdu hBackSq
  have hCurve : A0 ≤ lRegularizedAction L.S T alphaLim a b := by
    apply WithTop.coe_le_coe.mp
    calc
      (A0 : WithTop Real) = V0 := hVal0.symm
      _ ≤ (lLength L.S T (squareRootReparametrization alphaLim)
          (a ^ 2) (b ^ 2) : WithTop Real) :=
        lSegmentValue_le_lLength L.S T K0 ΩLim (sq_nonneg a) habSq hScalarLim
          x y (squareRootReparametrization alphaLim) hLimSeg hLimA hLimB
      _ = (lRegularizedAction L.S T alphaLim a b : WithTop Real) :=
        congrArg (fun r : Real ↦ (r : WithTop Real))
          (lLength_squareRootReparametrization_sq (I := I) L.S T alphaLim a b ha hb)
  have hLow : A0 ≤ liminf A atTop := hCurve.trans hLsc
  let C : Real := -(2 * K0 / 3) *
    (b ^ 2 * Real.sqrt (b ^ 2) - a ^ 2 * Real.sqrt (a ^ 2))
  have hAloEv : ∀ᶠ k in atTop, C ≤ A k := by
    filter_upwards [hScalar, hVal] with k hScalarK hValK
    let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).topology
    let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).charted
    let : T2Space (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).t2
    let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).smooth
    let : IsManifold I 1 (X.term (subseq (co.φ k))).M := by
      exact IsManifold.of_le (n := ∞)
        (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
    let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).sigmaCompact
    let : LocallyCompactSpace (X.term (subseq (co.φ k))).M :=
      Manifold.locallyCompact_of_finiteDimensional I
    let : RegularSpace (X.term (subseq (co.φ k))).M :=
      instRegularSpaceOfWeaklyLocallyCompactSpaceOfR1Space
    let : PreconnectedSpace (X.term (subseq (co.φ k))).M := hTermPreconnected k
    have hLower : (C : WithTop Real) ≤ V k :=
      le_lSegmentValue_of_scalar_lower_bound (I := I) (X.term (subseq (co.φ k))).S
        T K0 (Ω k) (sq_nonneg a) habSq hScalarK (Phi.map (co.φ k) x) (Phi.map (co.φ k) y)
    exact WithTop.coe_le_coe.mp (hLower.trans_eq hValK)
  have hAlo : IsBoundedUnder (· ≥ ·) atTop A :=
    isBoundedUnder_of_eventually_ge hAloEv
  have hA : Tendsto A atTop (nhds A0) :=
    tendsto_of_eventually_lt_add_of_le_liminf A A0 hUpper hLow hAlo
  have hCoe : Tendsto (fun k ↦ (A k : WithTop Real)) atTop
      (nhds (A0 : WithTop Real)) :=
    WithTop.continuous_coe.continuousAt.tendsto.comp hA
  have hV : Tendsto V atTop (nhds V0) := by
    rw [hVal0]
    exact hCoe.congr' hVal.symm
  exact hV

end Sobolev

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost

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

private theorem lSegmentValue_eq_lCost_of_minimizer
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    (P : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D)
    (hPreconnected : let : TopologicalSpace P.M := P.topology
      PreconnectedSpace P.M)
    (T K0 tau : Real) (htau : 0 ≤ tau)
    (hReg : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau), T - s ^ 2 ∈ X.D.regular)
    (hScalar : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : T2Space P.M := P.t2
      let : IsManifold I ∞ P.M := P.smooth
      let : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ t ∈ Icc (T - tau) T, ∀ z, -K0 ≤ P.S.scalar t z)
    (x y : P.M) (delta : Real → P.M)
    (hAtt : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : IsManifold I ∞ P.M := P.smooth
      let : T2Space P.M := P.t2
      let : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional I
      let : RegularSpace P.M := inferInstance
      let : PreconnectedSpace P.M := hPreconnected
      isLSegmentMinimizer P.S T Set.univ 0 tau x y delta) :
    let : TopologicalSpace P.M := P.topology
    let : ChartedSpace H P.M := P.charted
    let : T2Space P.M := P.t2
    let : IsManifold I ∞ P.M := P.smooth
    let : SigmaCompactSpace P.M := P.sigmaCompact
    let : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional I
    let : RegularSpace P.M := inferInstance
    let : PreconnectedSpace P.M := hPreconnected
    lSegmentValue P.S T Set.univ 0 tau x y = (lCost P.S T x y tau : WithTop Real) := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional I
  let : RegularSpace P.M := inferInstance
  let : PreconnectedSpace P.M := hPreconnected
  let topM : TopologicalSpace P.M := inferInstance
  let : PseudoMetricSpace P.M := (P.S.metric T).toPseudoMetricSpace
  let : TopologicalSpace P.M := topM
  have hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := P.M) X.D (P.S.family X.D).metric :=
    P.isSolution.smoothMetric
  have hSc : ScalarContinuousOn (I := I) (M := P.M) P.S X.D := ⟨P.isSolution.scalarCont⟩
  have hEq := lSegmentValue_eq_lRegularizedCostC1_of_isFiniteActionLCurve
    P.S hMet hSc T K0 0 (Real.sqrt tau) (le_refl 0) (Real.sqrt_nonneg tau)
    (fun r hr z ↦ hScalar (T - r)
      (by
        have hr' : r ∈ Icc 0 tau := by
          simpa only [zero_pow (by decide : 2 ≠ 0), Real.sq_sqrt htau] using hr
        exact ⟨sub_le_sub_left hr'.2 T, sub_le_self T hr'.1⟩) z)
    hReg x y delta
    (by simpa only [zero_pow (by decide : 2 ≠ 0), Real.sq_sqrt htau] using hAtt.1)
    (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hAtt.2.1)
    (by simpa only [Real.sq_sqrt htau] using hAtt.2.2.1)
  simpa only [zero_pow (by decide : 2 ≠ 0), Real.sq_sqrt htau] using
    hEq.trans (congrArg (fun r : Real ↦ (r : WithTop Real))
      (lCost_eq_regularity (I := I) P.S T x y tau htau).symm)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.tendsto_lCost_of_timeH1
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
      lCost (X.term (subseq (co.φ k))).S T
        (Phi.map (co.φ k) x) (Phi.map (co.φ k) y) tau)
      atTop (nhds (lCost L.S T x y tau)) := by
  classical
  let : TopologicalSpace (L.atTime 0).M := (L.atTime 0).topology
  let : ChartedSpace H (L.atTime 0).M := (L.atTime 0).charted
  let : T2Space (L.atTime 0).M := (L.atTime 0).t2
  let : IsManifold I ∞ (L.atTime 0).M := (L.atTime 0).smooth
  let : SigmaCompactSpace (L.atTime 0).M := (L.atTime 0).sigmaCompact
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : T2Space L.M := L.t2
  let : IsManifold I ∞ L.M := L.smooth
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : LocallyCompactSpace L.M := Manifold.locallyCompact_of_finiteDimensional I
  let : RegularSpace L.M := inferInstance
  let : PreconnectedSpace L.M := hLimPreconnected
  let (k : ℕ) : TopologicalSpace (X.term (subseq (co.φ k))).M :=
    (X.term (subseq (co.φ k))).topology
  let (k : ℕ) : ChartedSpace H (X.term (subseq (co.φ k))).M :=
    (X.term (subseq (co.φ k))).charted
  let (k : ℕ) : T2Space (X.term (subseq (co.φ k))).M :=
    (X.term (subseq (co.φ k))).t2
  let (k : ℕ) : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
    (X.term (subseq (co.φ k))).smooth
  let (k : ℕ) : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
    (X.term (subseq (co.φ k))).sigmaCompact
  let (k : ℕ) : LocallyCompactSpace (X.term (subseq (co.φ k))).M :=
    Manifold.locallyCompact_of_finiteDimensional I
  let (k : ℕ) : RegularSpace (X.term (subseq (co.φ k))).M := inferInstance
  let (k : ℕ) : PreconnectedSpace (X.term (subseq (co.φ k))).M := hTermPreconnected k
  have hwindow (r : ℝ) (hr : r ∈ Icc 0 tau) : T - r ∈ Icc (T - tau) T :=
    ⟨sub_le_sub_left hr.2 T, sub_le_self T hr.1⟩
  have hslice (P : Type u) (r : ℝ) (hr : r ∈ Icc 0 tau) (z : P) :
      (z, T - r) ∈ (univ : Set (P × ℝ)) ↔
        (z, T - r) ∈ (univ : Set P) ×ˢ Icc (T - tau) T := by
    simp only [mem_univ, mem_prod, true_and, true_iff]
    exact hwindow r hr
  let ΩLim : Set (L.M × ℝ) := univ ×ˢ Icc (T - tau) T
  let Ω (k : ℕ) : Set ((X.term (subseq (co.φ k))).M × ℝ) := univ ×ˢ Icc (T - tau) T
  have hScalarSlice : ∀ᶠ k in atTop, ∀ q ∈ Ω k,
      -K0 ≤ (X.term (subseq (co.φ k))).S.scalar q.2 q.1 := by
    filter_upwards [hScalar] with k hk q hq
    exact hk q.2 hq.2 q.1
  have hScalarLimSlice : ∀ q ∈ ΩLim, -K0 ≤ L.S.scalar q.2 q.1 :=
    fun q hq => hScalarLim q.2 hq.2 q.1
  have hDeltaAttSlice : isLSegmentMinimizer L.S T ΩLim 0 tau x y delta :=
    (isLSegmentMinimizer_congr_region L.S T x y delta (hslice L.M)).mp hDeltaAtt
  have hDeltaMapSlice : ∀ᶠ k in atTop,
      isFiniteActionLCurve (X.term (subseq (co.φ k))).S T (Ω k) 0 tau
        (fun r => Phi.map (co.φ k) (delta r)) := by
    filter_upwards [hDeltaMap] with k hk
    exact (isFiniteActionLCurve_congr_region (X.term (subseq (co.φ k))).S T _
      (fun r hr => hslice (X.term (subseq (co.φ k))).M r hr _)).mp hk
  have hTermAttSlice : ∀ᶠ k in atTop,
      isLSegmentMinimizer (X.term (subseq (co.φ k))).S T (Ω k) 0 tau
        (Phi.map (co.φ k) x) (Phi.map (co.φ k) y)
        (squareRootReparametrization (fun s => Phi.map (co.φ k) (alpha k s))) := by
    filter_upwards [hTermAtt] with k hk
    exact (isLSegmentMinimizer_congr_region (X.term (subseq (co.φ k))).S T _ _ _
      (hslice (X.term (subseq (co.φ k))).M)).mp hk
  have hLimSegSlice : isFiniteActionLCurve L.S T ΩLim 0 tau
      (squareRootReparametrization alphaLim) :=
    (isFiniteActionLCurve_congr_region L.S T _
      (fun r hr => hslice L.M r hr _)).mp hLimSeg
  have hb : 0 ≤ Real.sqrt tau := Real.sqrt_nonneg tau
  have hv := Compactness.Fields.FlowMetricConvergenceData.tendsto_lSegmentValue_of_timeH1
    Phi R bf hSrc hTgt beta psi cLow hcLow hBound hCovTail co hReg hLMetric
    hLimPreconnected T 0 (Real.sqrt tau) K0 (le_refl 0) hb x y
    ΩLim Ω hTermPreconnected hScalarSlice hScalarLimSlice
  rw [sub_zero] at hv
  simp only [zero_add, zero_pow (by decide : 2 ≠ 0), Real.sq_sqrt htau] at hv
  have hValue := hv delta hDeltaC1 hDeltaAttSlice hDeltaMapSlice alpha alphaLim hTermAttSlice
    hLimSegSlice hLimA hLimB u uLim z0 hChart hRep hLimChart hLimRep
    Kc hKc hKChart huK hu hdu hBackSq
  have hLimEq : lSegmentValue L.S T ΩLim 0 tau x y = lSegmentValue L.S T univ 0 tau x y :=
    (lSegmentValue_congr_region L.S T x y (hslice L.M)).symm
  have hTermEq (k : ℕ) :
      lSegmentValue (X.term (subseq (co.φ k))).S T (Ω k) 0 tau
        (Phi.map (co.φ k) x) (Phi.map (co.φ k) y) =
      lSegmentValue (X.term (subseq (co.φ k))).S T univ 0 tau
        (Phi.map (co.φ k) x) (Phi.map (co.φ k) y) :=
    (lSegmentValue_congr_region (X.term (subseq (co.φ k))).S T _ _
      (hslice (X.term (subseq (co.φ k))).M)).symm
  rw [hLimEq] at hValue
  have hValueUniv := hValue.congr' (Eventually.of_forall hTermEq)
  let C : Nat → Real := fun k ↦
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
    lCost (X.term (subseq (co.φ k))).S T
      (Phi.map (co.φ k) x) (Phi.map (co.φ k) y) tau
  let C0 : Real := lCost L.S T x y tau
  have hregSq : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      T - s ^ 2 ∈ X.D.regular :=
    fun s hs ↦ hReg (hBackSq hs)
  have hEqLim :
      lSegmentValue L.S T Set.univ 0 tau x y =
        (C0 : WithTop Real) :=
    lSegmentValue_eq_lCost_of_minimizer L hLimPreconnected T K0 tau htau
      hregSq hScalarLim x y delta hDeltaAtt
  have hEqTerm : ∀ᶠ k in atTop,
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
      lSegmentValue (X.term (subseq (co.φ k))).S T Set.univ
        0 tau
        (Phi.map (co.φ k) x) (Phi.map (co.φ k) y) =
          (C k : WithTop Real) := by
    filter_upwards [hScalar, hTermAtt] with k hScalarK hAttK
    exact lSegmentValue_eq_lCost_of_minimizer (X.term (subseq (co.φ k)))
      (hTermPreconnected k) T K0 tau htau hregSq hScalarK
      (Phi.map (co.φ k) x) (Phi.map (co.φ k) y)
      (squareRootReparametrization (fun s ↦ Phi.map (co.φ k) (alpha k s))) hAttK
  have hCoe : Tendsto (fun k ↦ (C k : WithTop Real)) atTop
      (nhds (C0 : WithTop Real)) := by
    rw [← hEqLim]
    exact hValueUniv.congr' hEqTerm
  have hCost : Tendsto C atTop (nhds C0) := by
    have h :=
      (WithTop.tendsto_untopD (0 : Real)
        (WithTop.coe_ne_top : (C0 : WithTop Real) ≠ ⊤)).comp hCoe
    simpa only [Function.comp_def, WithTop.untopD_coe] using h
  exact hCost

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost

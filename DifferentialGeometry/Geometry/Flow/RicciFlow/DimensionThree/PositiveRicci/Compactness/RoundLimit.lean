module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.TracefreeRicciPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Compactness.SmoothFlowLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.LimitRoundness
public import DifferentialGeometry.Topology.ThreeManifold.Closed

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci.Compactness



open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Topology.ThreeManifold

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

def hamiltonCGHLimitOfSmoothCGH
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (origIndex : Nat -> Nat) (horig : StrictMono origIndex)
    (toOrig : forall i : Nat,
      letI : TopologicalSpace (X.term i).M := (X.term i).topology
      letI : ChartedSpace H (X.term i).M := (X.term i).charted
      (X.term i).M ≃ₘ⟮I, I⟯ M)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (subseq : Nat -> Nat) (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) :
    HamiltonCGHLimit (I := I) M where
  N := L.M
  topology := L.topology
  charted := L.charted
  smooth := L.smooth
  smooth_plus := by
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    change IsManifold I ∞ L.M
    infer_instance
  sigmaCompact := L.sigmaCompact
  t2 := L.t2
  t2TangentBundle := L.t2TangentBundle
  basepoint := L.basepoint
  D := X.D
  S := L.S
  isSolution := L.isSolution
  sourceTerm := X.term
  origIndex := origIndex
  origStrict := horig
  cghSubseq := subseq
  cghStrict := hsubseq
  cgh := hconv
  sourceToOrig := toOrig
  limitComplete := hcomplete

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem HamiltonSourceLink.realizes
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (hsource : HamiltonSourceLink (I := I) (M := M) P Q hsel X)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (subseq : Nat -> Nat) (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) :
    HamiltonSourceRealization (I := I) (M := M) P Q hsel
      (hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex hsource.strictMono
        hsource.toOrig L subseq hsubseq hconv hcomplete) := by
  refine
    { time_mem := ?_
      basepoint_map := ?_
      metric_eq := ?_ }
  · intro i t ht
    exact hsource.time_mem i t ht
  · intro i
    with_unfolding_all
      exact hsource.basepoint_map i
  · intro i t ht
    with_unfolding_all
      exact hsource.metric_eq i t ht

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem base_scalar_convergence_of_smooth_cgh
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    (hsource : HamiltonSourceLink (I := I) (M := M) P Q hsel X)
    (h0 : (0 : Real) ∈ X.D.carrier)
    (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) :
    hamiltonLimitBaseScalarConvergence (I := I) (M := M) P Q
      (hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex hsource.strictMono
        hsource.toOrig L subseq hsubseq hconv hcomplete) := by
  classical
  have hscalar := hconv.scalar_converges 0 h0 L.basepoint
  refine hscalar.congr' ?_
  filter_upwards with k
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
      (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  let : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  let : T2Space (X.term (subseq k)).M :=
    (X.term (subseq k)).t2
  calc
    (X.term (subseq k)).S.scalar 0 (hconv.spatial.maps.map k (L.atTime 0).basepoint)
        = (X.term (subseq k)).S.scalar 0 (X.term (subseq k)).basepoint := by
          simp [PointedCGHMaps.map, hconv.spatial.maps.basepoint_map k]
    _ = hamiltonRescaledScalar (I := I) P Q (hsource.origIndex (subseq k)) 0
        (Q.point (hsource.origIndex (subseq k))) := by
          simpa using hsource.baseScalar (subseq k)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem tracefree_ricci_decay_at_zero_of_smooth_cgh
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hscalar :
      forall t : Real, t ∈ P.D.carrier ->
        forall x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P)
    (L : HamiltonCGHLimit (I := I) M)
    (h0 : (0 : Real) ∈ L.D.carrier)
    (hreal : HamiltonSourceRealization (I := I) (M := M) P Q hsel L) :
    limitTracefreeRicciDecayAt (I := I) L 0 := by
  classical
  let : TopologicalSpace L.N := L.topology
  let : ChartedSpace H L.N := L.charted
  let : IsManifold I ∞ L.N := L.smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) L.N := L.smooth_plus
  let : SigmaCompactSpace L.N := L.sigmaCompact
  let : T2Space L.N := L.t2
  rcases hamilton_rescaled_tracefree_ricci_norm_sq_at_zero_bound (I := I) P Q hsel hscalar hpinch with
    ⟨epsilon, C, hepsilon, _hepsilon1, _hC, hbound⟩
  have hconv :
      FunctionPullbackTendsto (I := I) L.cgh.spatial.maps
        (fun k _t x =>
          letI : TopologicalSpace (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).topology
          letI : ChartedSpace H (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).charted
          letI : IsManifold I ∞ (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).smooth
          letI : IsManifold I ((∞ : WithTop ℕ∞) + 1)
              (L.sourceTerm (L.cghSubseq k)).M := by
            change IsManifold I ∞ (L.sourceTerm (L.cghSubseq k)).M
            infer_instance
          letI : SigmaCompactSpace (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).sigmaCompact
          letI : T2Space (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).t2
          DifferentialGeometry.RicciFlow.traceFreeRicciNormSq
            (L.sourceTerm (L.cghSubseq k)).S.scalar
            (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I)
              (L.sourceTerm (L.cghSubseq k)).S) 0 x)
        (fun _t x =>
          DifferentialGeometry.RicciFlow.traceFreeRicciNormSq
            L.S.scalar
            (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) L.S)
            0 x) := by
    intro _t _ht x
    have hsc := L.cgh.scalar_converges 0 h0 x
    have hric := L.cgh.ricciNorm_converges 0 h0 x
    simpa only [
      DifferentialGeometry.RicciFlow.traceFreeRicciNormSq,
      DifferentialGeometry.Geometry.Curvature.DimensionThree.traceFreeRicciNormSqOf,
      DifferentialGeometry.Geometry.Curvature.DimensionThree.traceFreeRicciNormSqAtOf] using
      hric.sub ((hsc.pow 2).div_const 3)
  have hdecay :=
    hamilton_rescaled_pinching_error_tendsto_zero (I := I) h0omega P hD Q hsel L
      (C := C) hepsilon
  have hsmall :=
    FunctionPullbackTendsto.le_of_bound0 (I := I) hconv
      (fun _t _x k =>
        C * hamiltonBlowupScale (I := I) P Q (L.subseq k) ^ (-epsilon))
      (by
        intro _t x
        refine ⟨hdecay, Filter.Eventually.of_forall ?_⟩
        intro k
        let i : Nat := L.cghSubseq k
        let : TopologicalSpace (L.sourceTerm i).M :=
          (L.sourceTerm i).topology
        let : ChartedSpace H (L.sourceTerm i).M :=
          (L.sourceTerm i).charted
        let : IsManifold I ∞ (L.sourceTerm i).M :=
          (L.sourceTerm i).smooth
        let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
            (L.sourceTerm i).M := by
          change IsManifold I ∞ (L.sourceTerm i).M
          infer_instance
        let : SigmaCompactSpace (L.sourceTerm i).M :=
          (L.sourceTerm i).sigmaCompact
        let : T2Space (L.sourceTerm i).M :=
          (L.sourceTerm i).t2
        have hcross :
            DifferentialGeometry.RicciFlow.traceFreeRicciNormSq
                (L.sourceTerm i).S.scalar
                (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I)
                  (L.sourceTerm i).S)
                0 (L.cgh.spatial.maps.map k x) =
              DifferentialGeometry.RicciFlow.traceFreeRicciNormSq
                (hamiltonRescaledSolution (I := I) P Q hsel (L.origIndex i)).scalar
                (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I)
                (hamiltonRescaledSolution (I := I) P Q hsel (L.origIndex i)))
                0
                (L.sourceToOrig i (L.cgh.spatial.maps.map k x)) := by
          simp only [
            DifferentialGeometry.RicciFlow.traceFreeRicciNormSq,
            DifferentialGeometry.Geometry.Curvature.DimensionThree.traceFreeRicciNormSqOf,
            DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
            DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar,
            DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci]
          rw [hreal.metric_eq i 0 h0]
          exact
            Naturality.Pullback.trace_free_ricci_norm_sq_cross (I := I) (J := I)
              ((hamiltonRescaledSolution (I := I) P Q hsel
                (L.origIndex i)).metric 0)
              (L.sourceToOrig i) (L.cgh.spatial.maps.map k x)
        rw [hcross]
        simpa [i, HamiltonCGHLimit.subseq] using
          hbound (L.origIndex i)
            (L.sourceToOrig i (L.cgh.spatial.maps.map k x)))
  exact hsmall 0 h0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem round_at_zero_of_smooth_cgh
    {omega : Real} (h0omega : 0 < omega)
    (hdim : Module.finrank Real E = 3)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hscalar :
      forall t : Real, t ∈ P.D.carrier ->
        forall x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (hsource : HamiltonSourceLink (I := I) (M := M) P Q hsel X)
    (h0 : (0 : Real) ∈ X.D.carrier)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (subseq : Nat -> Nat) (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t))
    (hconnected :
      letI : TopologicalSpace L.M := L.topology
      ConnectedSpace L.M) :
    let Lh := hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex
      hsource.strictMono hsource.toOrig L subseq hsubseq hconv hcomplete
    limitRoundAt (I := I) (M := M) Lh 0 := by
  classical
  let Lh := hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex
    hsource.strictMono hsource.toOrig L subseq hsubseq hconv hcomplete
  have h0h : (0 : Real) ∈ Lh.D.carrier := by
    simpa [Lh, hamiltonCGHLimitOfSmoothCGH] using h0
  have hreal : HamiltonSourceRealization (I := I) (M := M) P Q hsel Lh := by
    simpa [Lh] using
      (HamiltonSourceLink.realizes (I := I) (M := M) P Q hsel hsource
        L subseq hsubseq hconv hcomplete)
  have hdecay : limitTracefreeRicciDecayAt (I := I) (M := M) Lh 0 :=
    tracefree_ricci_decay_at_zero_of_smooth_cgh (I := I) (M := M) h0omega P hD Q hsel hscalar
      hpinch Lh h0h hreal
  have htf : limitTracefreeRicciZeroAt (I := I) (M := M) Lh 0 :=
    tracefree_zero_of_decay (I := I) (M := M) hdim hdecay
  have heinstein : limitEinsteinAt (I := I) (M := M) Lh 0 :=
    limit_einstein_of_tracefree_ricci_zero (I := I) (M := M) hdim htf
  have hbaseConvergence : hamiltonLimitBaseScalarConvergence (I := I) (M := M) P Q Lh := by
    simpa [Lh] using
      (base_scalar_convergence_of_smooth_cgh (I := I) (M := M) P Q hsel hsource
        h0 hsubseq hconv hcomplete)
  have hbaseOne : limitBaseScalarOne (I := I) (M := M) Lh :=
    limit_base_scalar_one (I := I) (M := M) P Q hsel hbaseConvergence
  let : TopologicalSpace Lh.N := Lh.topology
  let : ChartedSpace H Lh.N := Lh.charted
  let : IsManifold I ∞ Lh.N := Lh.smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) Lh.N := Lh.smooth_plus
  let : SigmaCompactSpace Lh.N := Lh.sigmaCompact
  let : T2Space Lh.N := Lh.t2
  let : T2Space (TangentBundle I Lh.N) := Lh.t2TangentBundle
  have hbaseEq : Lh.S.scalar 0 Lh.basepoint = 1 := by
    simpa [limitBaseScalarOne] using hbaseOne
  have hbasePos : 0 < Lh.S.scalar 0 Lh.basepoint := by
    rw [hbaseEq]
    exact one_pos
  have hconn : hamiltonLimitConnected (I := I) (M := M) Lh := by
    with_unfolding_all
      exact hconnected
  have hbdry : hamiltonLimitBoundaryless (I := I) := by
    simpa [Lh, hamiltonCGHLimitOfSmoothCGH, hamiltonLimitBoundaryless] using
      (inferInstance : I.Boundaryless)
  exact limit_round_base (I := I) (M := M) hdim hconn hbdry
    hbasePos heinstein

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smooth_flow_limit_connected
    {X : PointedFlowSeq (I := I)}
    {mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I))}
    (d : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.SmoothFlowLimitSubsequence (I := I) X mc)
    (hconn : letI : TopologicalSpace mc.limit.M := mc.limit.topology
      ConnectedSpace mc.limit.M) :
    letI : TopologicalSpace d.limit.L.M := d.limit.L.topology
    ConnectedSpace d.limit.L.M := by
  have hAt0 : letI : TopologicalSpace (d.limit.L.atTime (I := I) 0).M :=
      (d.limit.L.atTime (I := I) 0).topology
      ConnectedSpace (d.limit.L.atTime (I := I) 0).M := by
    rw [d.limit.atTime_zero]
    exact hconn
  with_unfolding_all
    exact hAt0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smooth_flow_limit_converges
    {X : PointedFlowSeq (I := I)}
    {mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I))}
    (d : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.SmoothFlowLimitSubsequence (I := I) X mc) :
    Nonempty (SmoothCGHConverges (I := I) X d.limit.L
      (mc.compSubseq d.φ d.strictMono).subseq) :=
  ⟨SmoothCGHConverges.ofRestrictPullback (I := I)
    d.limit.maps d.limit.metric d.limit.scalar d.limit.ricci d.limit.ricciNorm
    d.limit.source_sigmaCompact
    d.limit.refMetric
    (letI : TopologicalSpace d.limit.L.M := d.limit.L.topology
     letI : ChartedSpace H d.limit.L.M := d.limit.L.charted
     letI : IsManifold I ∞ d.limit.L.M := d.limit.L.smooth
     letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) d.limit.L.M := by
       change IsManifold I ∞ d.limit.L.M
       infer_instance
     letI : SigmaCompactSpace d.limit.L.M := d.limit.L.sigmaCompact
     letI : T2Space d.limit.L.M := d.limit.L.t2
     d.limit.L.S.metric) d.limit.convergence⟩

omit [SigmaCompactSpace M] in
theorem constant_positive_sectional_curvature_of_smooth_cgh
    {omega : Real} (h0omega : 0 < omega)
    (hM : isClosedThreeManifold (I := I) (M := M))
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hscalar :
      forall t : Real, t ∈ P.D.carrier ->
        forall x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (hsource : HamiltonSourceLink (I := I) (M := M) P Q hsel X)
    (h0 : (0 : Real) ∈ X.D.carrier)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (subseq : Nat -> Nat) (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t))
    (hconnected :
      letI : TopologicalSpace L.M := L.topology
      ConnectedSpace L.M) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  let Lh := hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex
    hsource.strictMono hsource.toOrig L subseq hsubseq hconv hcomplete
  have hround : limitRoundAt (I := I) (M := M) Lh 0 := by
    simpa only [Lh] using
      (round_at_zero_of_smooth_cgh (I := I) (M := M) h0omega hM.2.2.2 P hD Q hsel
        hscalar hpinch hsource h0 L subseq hsubseq hconv hcomplete hconnected)
  have h0h : (0 : Real) ∈ Lh.D.carrier := by
    change (0 : Real) ∈ X.D.carrier
    exact h0
  have hconn : hamiltonLimitConnected (I := I) (M := M) Lh := by
    change (letI : TopologicalSpace L.M := L.topology; ConnectedSpace L.M)
    exact hconnected
  simpa only [admitsConstantPositiveSectionalCurvature] using
    (limit_to_orig (I := I) (M := M) hM h0h hconn hround)



end DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci.Compactness

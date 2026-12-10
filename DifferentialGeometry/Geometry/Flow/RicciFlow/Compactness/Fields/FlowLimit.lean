module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Equation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowOfMetric

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Geometry.Metric.SolutionBasic (SolutionFamily)
open DifferentialGeometry.RicciFlow (IsSolutionOn)

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem FlowMetricConvergenceData.metric_convergence
    {X : Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat → Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (β ψ : Real)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ) :
    Foundations.MetricInnerPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) co.gInf := by
  intro t ht x v w
  simp only [Function.comp_apply, Foundations.PointedCGHMaps.compSubseq_map]
  convert FlowMetricConvergenceData.metric_convergence_at (I := I) Φ R bf hsrc β ψ co
    (hcarrier ht) x v w using 1

theorem FlowMetricConvergenceData.scalar_convergence
    {X : Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat → Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real) (cLow : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v ≤
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ z : P.M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc k t) R z ≤ C)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ) :
    Foundations.FunctionPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono)
      (fun k t x ↦
        letI : TopologicalSpace (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).topology
        letI : ChartedSpace H (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).charted
        letI : IsManifold I ∞ (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).smooth
        letI : IsManifold I ((∞ : WithTop ℕ∞) + 1)
            (X.term ((subseq ∘ co.φ) k)).M := by
          change IsManifold I ∞ (X.term ((subseq ∘ co.φ) k)).M
          infer_instance
        letI : SigmaCompactSpace (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).sigmaCompact
        letI : T2Space (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).t2
        (X.term ((subseq ∘ co.φ) k)).S.scalar t x)
      (fun t x ↦
        letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
        letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) P.M := by
          change IsManifold I ∞ P.M
          infer_instance
        letI : SigmaCompactSpace P.M := P.sigmaCompact
        letI : T2Space P.M := P.t2
        metricScalarAt (I := I) (co.gInf t) x) := by
  intro t ht x
  simpa only [Function.comp_apply, Foundations.PointedCGHMaps.compSubseq, Foundations.PointedCGHMaps.map] using
    FlowMetricConvergenceData.scalar_convergence_at (I := I) Φ R bf hsrc htgt β ψ cLow hcLow hbound
      hcovTail co (hcarrier ht) x

theorem FlowMetricConvergenceData.ricci_convergence
    {X : Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat → Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real) (cLow : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v ≤
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ z : P.M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc k t) R z ≤ C)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ) :
    Foundations.MetricRicciPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) co.gInf := by
  intro t ht x v w
  simp only [Function.comp_apply, Foundations.PointedCGHMaps.compSubseq_map]
  exact FlowMetricConvergenceData.ricci_convergence_at (I := I) Φ R bf hsrc htgt β ψ cLow hcLow hbound
    hcovTail co (hcarrier ht) x v w

theorem FlowMetricConvergenceData.ricNorm_convergence
    {X : Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat → Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real) (cLow : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v ≤
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ z : P.M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc k t) R z ≤ C)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ) :
    Foundations.FunctionPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono)
      (fun k t x ↦
        letI : TopologicalSpace (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).topology
        letI : ChartedSpace H (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).charted
        letI : IsManifold I ∞ (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).smooth
        letI : IsManifold I ((∞ : WithTop ℕ∞) + 1)
            (X.term ((subseq ∘ co.φ) k)).M := by
          change IsManifold I ∞ (X.term ((subseq ∘ co.φ) k)).M
          infer_instance
        letI : SigmaCompactSpace (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).sigmaCompact
        letI : T2Space (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).t2
        DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I)
          (X.term ((subseq ∘ co.φ) k)).S t x)
      (fun t x ↦
        letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
        letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) P.M := by
          change IsManifold I ∞ P.M
          infer_instance
        letI : SigmaCompactSpace P.M := P.sigmaCompact
        letI : T2Space P.M := P.t2
        normSq0S (I := I) (co.gInf t) x 2
          (metricRicci (I := I) (co.gInf t) x)) := by
  intro t ht x
  simpa only [Function.comp_apply, Foundations.PointedCGHMaps.compSubseq,
    Foundations.PointedCGHMaps.map] using
    FlowMetricConvergenceData.ricNorm_convergence_at (I := I) Φ R bf hsrc htgt β ψ cLow hcLow hbound
      hcovTail co (hcarrier ht) x

section Endgame

variable {X : Foundations.PointedFlowSeq (I := I)}

noncomputable def endgamePhi
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (L : Foundations.PointedFlowData (I := I) X.D)
    (hL0 : L.atTime (I := I) 0 = mc.limit) :
    Foundations.PointedCGHMaps (I := I) X (L.atTime 0) mc.subseq :=
  Compactness.Limits.pointedCGHMapsOfAtZero (I := I) X L mc.subseq (hL0.symm ▸ mc.maps)

noncomputable def smoothFlowLimitSubsequenceOfMaps
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (L : Foundations.PointedFlowData (I := I) X.D)
    (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
    (hPlim : P = mc.limit)
    (hPL : L.atTime (I := I) 0 = P)
    (Φ : Foundations.PointedCGHMaps (I := I) X P mc.subseq)
    (R :
      letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ)
    (hsrc : SourceIsSigmaCompact (I := I) Φ)
    (β ψ : Real)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hLmetric :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : T2Space L.M := L.t2
      letI : IsManifold I ∞ L.M := L.smooth
      letI : SigmaCompactSpace L.M := L.sigmaCompact
      forall t : Real, t ∈ Set.Icc β ψ ->
        HEq (L.S.metric t) (co.gInf t))
    (scalar : Foundations.ScalarPullbackTendsto (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X (L.atTime 0) (mc.subseq ∘ co.φ)))
    (ricci : Foundations.MetricRicciPullbackTendsto (I := I)
      (Φ.compSubseq co.φ co.strictMono) co.gInf)
    (ricciNorm : Foundations.RicNormPullback (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X (L.atTime 0) (mc.subseq ∘ co.φ))) :
    Compactness.Limits.SmoothFlowLimitSubsequence (I := I) X mc := by
  have hL0 : L.atTime (I := I) 0 = mc.limit := hPL.trans hPlim
  subst hPL
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : T2Space L.M := L.t2
  letI : IsManifold I ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : TopologicalSpace (L.atTime 0).M := L.topology
  letI : ChartedSpace H (L.atTime 0).M := L.charted
  letI : T2Space (L.atTime 0).M := L.t2
  letI : IsManifold I ∞ (L.atTime 0).M := L.smooth
  letI : SigmaCompactSpace (L.atTime 0).M := L.sigmaCompact
  have hLm : forall t : Real, t ∈ Set.Icc β ψ -> L.S.metric t = co.gInf t :=
    fun t ht => eq_of_heq (hLmetric t ht)
  have hmetricRaw : Foundations.MetricInnerPullbackTendsto (I := I)
      (Φ.compSubseq co.φ co.strictMono) co.gInf :=
    FlowMetricConvergenceData.metric_convergence (I := I) Φ R bf hsrc β ψ co hcarrier
  have hmetric : Foundations.MetricPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) :=
    Foundations.MetricInnerPullbackTendsto.congr_metric (I := I)
      (fun t ht => (hLm t (hcarrier ht)).symm) hmetricRaw
  have hscalar : Foundations.ScalarPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) := scalar
  have hricci : Foundations.RicciPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) :=
    Foundations.MetricRicciPullbackTendsto.congr_metric (I := I)
      (fun t ht => (hLm t (hcarrier ht)).symm) ricci
  have hricciNorm : Foundations.RicNormPullback (I := I) (Φ.compSubseq co.φ co.strictMono) := ricciNorm
  set mc' := mc.compSubseq co.φ co.strictMono with hmc'
  set Φ' := (Φ).compSubseq co.φ co.strictMono with hΦ'
  refine ⟨co.φ, co.strictMono, ?_⟩
  change Compactness.Limits.SmoothFlowLimitAlongMetricSubsequence (I := I) X mc'
  refine
    { L := L
      atTime_zero := by simpa [mc'] using hL0
      maps := Φ'
      metric := hmetric
      scalar := hscalar
      ricci := hricci
      ricciNorm := hricciNorm
      source_sigmaCompact := ?_
      target_sigmaCompact := ?_
      refMetric := ?_
      convergence := ?_ }
  · intro k
    exact DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Foundations.PointedCGHMaps.source_open (I := I) Φ' k)
  · intro k
    let : TopologicalSpace (X.term (mc'.subseq k)).M := (X.term (mc'.subseq k)).topology
    let : ChartedSpace H (X.term (mc'.subseq k)).M := (X.term (mc'.subseq k)).charted
    let : SigmaCompactSpace (X.term (mc'.subseq k)).M := (X.term (mc'.subseq k)).sigmaCompact
    exact DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Foundations.PointedCGHMaps.target_open (I := I) Φ' k)
  · intro k
    exact fun _ => sourceMetricRestriction (I := I) Φ' R k
  · intro K hK p a b hab ε hε
    have hbridge := restrictPullback_derivNormSupOn_tendsto_zero (I := I) (Φ) R bf hsrc β ψ
      co (letI : TopologicalSpace L.M := L.topology; letI : ChartedSpace H L.M := L.charted; letI :
                                                                                               IsManifold I ∞ L.M := L.smooth; letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) L.M := (by change IsManifold I ∞ L.M; infer_instance); letI : SigmaCompactSpace L.M := L.sigmaCompact; letI : T2Space L.M := L.t2; L.S.metric) hLm K hK p ε hε
    obtain ⟨k0, hk0⟩ := hbridge
    refine ⟨k0, fun k hk t ht => ?_⟩
    have htβψ : t ∈ Set.Icc β ψ := hcarrier (hab ht)
    exact hk0 k hk t htβψ

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smoothFlowLimitSubsequenceOfMaps_limit
    {X : Foundations.PointedFlowSeq (I := I)}
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (L : Foundations.PointedFlowData (I := I) X.D)
    (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
    (hPlim : P = mc.limit)
    (hPL : L.atTime (I := I) 0 = P)
    (Φ : Foundations.PointedCGHMaps (I := I) X P mc.subseq)
    (R :
      letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ)
    (hsrc : SourceIsSigmaCompact (I := I) Φ)
    (β ψ : Real)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hLmetric :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : T2Space L.M := L.t2
      letI : IsManifold I ∞ L.M := L.smooth
      letI : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t : Real, t ∈ Set.Icc β ψ →
        HEq (L.S.metric t) (co.gInf t))
    (scalar : Foundations.ScalarPullbackTendsto (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X (L.atTime 0) (mc.subseq ∘ co.φ)))
    (ricci : Foundations.MetricRicciPullbackTendsto (I := I)
      (Φ.compSubseq co.φ co.strictMono) co.gInf)
    (ricciNorm : Foundations.RicNormPullback (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X (L.atTime 0) (mc.subseq ∘ co.φ))) :
    (smoothFlowLimitSubsequenceOfMaps (I := I) mc L P hPlim hPL Φ R bf hsrc
      β ψ hcarrier co hLmetric scalar ricci ricciNorm).limit.L = L := by
  cases hPL
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem flowLimit_of_maps
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (L : Foundations.PointedFlowData (I := I) X.D)
    (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
    (hPlim : P = mc.limit)
    (hPL : L.atTime (I := I) 0 = P)
    (Φ : Foundations.PointedCGHMaps (I := I) X P mc.subseq)
    (R :
      letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ)
    (hsrc : SourceIsSigmaCompact (I := I) Φ)
    (β ψ : Real)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hLmetric :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : T2Space L.M := L.t2
      letI : IsManifold I ∞ L.M := L.smooth
      letI : SigmaCompactSpace L.M := L.sigmaCompact
      forall t : Real, t ∈ Set.Icc β ψ ->
        HEq (L.S.metric t) (co.gInf t))
    (scalar : Foundations.ScalarPullbackTendsto (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X (L.atTime 0) (mc.subseq ∘ co.φ)))
    (ricci : Foundations.MetricRicciPullbackTendsto (I := I)
      (Φ.compSubseq co.φ co.strictMono) co.gInf)
    (ricciNorm : Foundations.RicNormPullback (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X (L.atTime 0) (mc.subseq ∘ co.φ))) :
    Compactness.Limits.HasSmoothCheegerGromovLimit (I := I) X :=
  (smoothFlowLimitSubsequenceOfMaps (I := I) (X := X) mc L P hPlim hPL Φ R bf hsrc
    β ψ hcarrier co hLmetric scalar ricci ricciNorm).hasSmoothCheegerGromovLimit

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem flowLimit_of_co
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (L : Foundations.PointedFlowData (I := I) X.D)
    (hL0 : L.atTime (I := I) 0 = mc.limit)
    (R :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : IsManifold I ∞ L.M := L.smooth
      SmoothRiemannianMetric I L.M)
    (bf : BumpFamily (I := I) (endgamePhi (I := I) mc L hL0))
    (hsrc : SourceIsSigmaCompact (I := I) (endgamePhi (I := I) mc L hL0))
    (β ψ : Real)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ)
    (co : FlowMetricConvergenceData (I := I) (endgamePhi (I := I) mc L hL0) R bf hsrc β ψ)
    (hLmetric :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : T2Space L.M := L.t2
      letI : IsManifold I ∞ L.M := L.smooth
      letI : SigmaCompactSpace L.M := L.sigmaCompact
      forall t : Real, t ∈ Set.Icc β ψ -> L.S.metric t = co.gInf t)
    (scalar : Foundations.ScalarPullbackTendsto (I := I)
      ((endgamePhi (I := I) mc L hL0).compSubseq co.φ co.strictMono))
    (ricci : Foundations.MetricRicciPullbackTendsto (I := I)
      ((endgamePhi (I := I) mc L hL0).compSubseq co.φ co.strictMono) co.gInf)
    (ricciNorm : Foundations.RicNormPullback (I := I)
      ((endgamePhi (I := I) mc L hL0).compSubseq co.φ co.strictMono)) :
    Compactness.Limits.HasSmoothCheegerGromovLimit (I := I) X :=
  flowLimit_of_maps (I := I) mc L (L.atTime 0) hL0 rfl (endgamePhi
    (I := I) mc L hL0) R bf hsrc β ψ
    hcarrier co (fun t ht => heq_of_eq (hLmetric t ht)) scalar ricci ricciNorm

noncomputable def smoothFlowLimitSubsequenceOfMetricLimit
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (Φ₀ : Foundations.PointedCGHMaps (I := I) X mc.limit mc.subseq)
    (R :
      letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      SmoothRiemannianMetric I mc.limit.M)
    (bf : BumpFamily (I := I) Φ₀)
    (hsrc : SourceIsSigmaCompact (I := I) Φ₀)
    (β ψ : Real)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ)
    (co : FlowMetricConvergenceData (I := I) Φ₀ R bf hsrc β ψ)
    (hzero :
      letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      co.gInf 0 = mc.limit.metric)
    (hsol :
      letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      letI : T2Space mc.limit.M := mc.limit.t2
      letI : IsManifold I 1 mc.limit.M :=
        IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
          (by decide : (1 : WithTop ℕ∞) ≤ ∞)
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
        change IsManifold I ∞ mc.limit.M
        infer_instance
      DifferentialGeometry.RicciFlow.IsSolutionOn (I := I)
        ({ metric := co.gInf } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := mc.limit.M)) (X.D))
    (scalar : Foundations.ScalarPullbackTendsto (I := I)
      ((Compactness.Limits.flowOfMetric_atTime (I := I) X.D mc.limit co.gInf hsol 0 hzero).symm ▸
        (Φ₀.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X
          ((Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0)
          (mc.subseq ∘ co.φ)))
    (ricci : Foundations.MetricRicciPullbackTendsto (I := I)
      (Φ₀.compSubseq co.φ co.strictMono) co.gInf)
    (ricciNorm : Foundations.RicNormPullback (I := I)
      ((Compactness.Limits.flowOfMetric_atTime (I := I) X.D mc.limit co.gInf hsol 0 hzero).symm ▸
        (Φ₀.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X
          ((Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0)
          (mc.subseq ∘ co.φ))) :
    Compactness.Limits.SmoothFlowLimitSubsequence (I := I) X mc := by
  have hL0 :
      (Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime (I := I) 0 = mc.limit :=
    Compactness.Limits.flowOfMetric_atTime (I := I) X.D mc.limit co.gInf hsol 0 hzero
  exact smoothFlowLimitSubsequenceOfMaps (I := I) mc
    (Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol) mc.limit rfl hL0 Φ₀
    R bf hsrc β ψ hcarrier co (fun t _ => HEq.rfl) scalar ricci ricciNorm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem flowLimit_of_mc
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (Φ₀ : Foundations.PointedCGHMaps (I := I) X mc.limit mc.subseq)
    (R :
      letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      SmoothRiemannianMetric I mc.limit.M)
    (bf : BumpFamily (I := I) Φ₀)
    (hsrc : SourceIsSigmaCompact (I := I) Φ₀)
    (β ψ : Real)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ)
    (co : FlowMetricConvergenceData (I := I) Φ₀ R bf hsrc β ψ)
    (hzero :
      letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      co.gInf 0 = mc.limit.metric)
    (hsol :
      letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      letI : T2Space mc.limit.M := mc.limit.t2
      letI : IsManifold I 1 mc.limit.M :=
        IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
          (by decide : (1 : WithTop ℕ∞) ≤ ∞)
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
        change IsManifold I ∞ mc.limit.M
        infer_instance
      DifferentialGeometry.RicciFlow.IsSolutionOn (I := I)
        ({ metric := co.gInf } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := mc.limit.M)) (X.D))
    (scalar : Foundations.ScalarPullbackTendsto (I := I)
      ((Compactness.Limits.flowOfMetric_atTime (I := I) X.D mc.limit co.gInf hsol 0 hzero).symm ▸
        (Φ₀.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X
          ((Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0)
          (mc.subseq ∘ co.φ)))
    (ricci : Foundations.MetricRicciPullbackTendsto (I := I)
      (Φ₀.compSubseq co.φ co.strictMono) co.gInf)
    (ricciNorm : Foundations.RicNormPullback (I := I)
      ((Compactness.Limits.flowOfMetric_atTime (I := I) X.D mc.limit co.gInf hsol 0 hzero).symm ▸
        (Φ₀.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X
          ((Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0)
          (mc.subseq ∘ co.φ))) :
    Compactness.Limits.HasSmoothCheegerGromovLimit (I := I) X :=
  (smoothFlowLimitSubsequenceOfMetricLimit (I := I) (X := X) mc Φ₀ R bf hsrc β ψ
    hcarrier co hzero hsol scalar ricci ricciNorm).hasSmoothCheegerGromovLimit

noncomputable def endgameCo
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)} {subseq : Nat -> Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real) (hβψ : β <= ψ) (hwin : Set.Icc β ψ ⊆ X.D.regular)
    (gRefT : forall k : Nat,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
      SmoothRiemannianMetric I ((X.term (subseq k)).M))
    (B : Real -> Real) (Crel Bmax : Real)
    (hBmax : forall t : Real, t ∈ Set.Icc β ψ -> B t <= Bmax)
    (hCrel1 : 1 <= Crel) (hBmax1 : 1 <= Bmax)
    (hequivT : forall k : Nat,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
      letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
      letI : SigmaCompactSpace (X.term (subseq k)).M := (X.term (subseq k)).sigmaCompact
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) (Φ.target k) β ψ (gRefT k)
        (fun _ t => (X.term (subseq k)).S.metric t) B)
    (hrel : forall k : Nat,
      letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
      letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
      letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k))
        (sourceMetricRestriction (I := I) Φ R k)
        (targetReferenceMetricPullback (I := I) Φ gRefT k) Crel)
    (hShiT : forall N : Nat, exists KShi : Real, 0 <= KShi /\
      forall k : Nat,
        letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
        letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
        letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
        letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
        letI : SigmaCompactSpace (X.term (subseq k)).M := (X.term (subseq k)).sigmaCompact
        Bounds.Ricci.MovingShiBoundOn (I := I) (Φ.target k) β ψ
          (fun _ t => (X.term (subseq k)).S.metric t) N KShi)
    (hcovSource : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall j : Nat, exists Cs : Real, 0 <= Cs /\
        forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
          forall y : Foundations.SourceDomain (I := I) Φ k, (y : P.M) ∈ bf.grow k ->
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
            letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
            letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (sourceMetric (I := I) Φ k t)
              (sourceMetricRestriction (I := I) Φ R k) y <= Cs)
    (hlipG : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall p : Nat, exists Lt : Real, 0 <= Lt /\
        forall (k : Nat) (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
          forall a : Nat, a <= p ->
            forall y : Foundations.SourceDomain (I := I) Φ k, (y : P.M) ∈ bf.grow k ->
              letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
              letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
              letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
              letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
              letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (sourceMetric (I := I) Φ k s)
                (sourceMetric (I := I) Φ k t)
                (sourceMetricRestriction (I := I) Φ R k) y <= Lt * |s - t|) :
    FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ :=
  flowMetricConvergenceData (I := I) (Φ := Φ) R bf hsrc β ψ hβψ ((Crel * Bmax)⁻¹)
    (inv_pos.2 (mul_pos (lt_of_lt_of_le one_pos hCrel1) (lt_of_lt_of_le one_pos hBmax1)))
    (hbound_of_equiv (I := I) (Φ := Φ) R hsrc htgt β ψ gRefT B Crel Bmax hBmax hCrel1 hequivT hrel)
    (covTail_of_bounds (I := I) (Φ := Φ) R bf hsrc β ψ hcovSource)
    (lipTail_of_source (I := I) (Φ := Φ) R bf hsrc β ψ hlipG)
    (lipschitz_source_of_solution (I := I) (Φ := Φ) R hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1
      hBmax1 hequivT hrel hShiT)

omit [NeZero (Module.finrank ℝ E)] in
theorem endgameCo_zero
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)} {subseq : Nat -> Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real) (hβψ : β <= ψ) (hwin : Set.Icc β ψ ⊆ X.D.regular)
    (gRefT : forall k : Nat,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
      SmoothRiemannianMetric I ((X.term (subseq k)).M))
    (B : Real -> Real) (Crel Bmax : Real)
    (hBmax : forall t : Real, t ∈ Set.Icc β ψ -> B t <= Bmax)
    (hCrel1 : 1 <= Crel) (hBmax1 : 1 <= Bmax)
    (hequivT : forall k : Nat,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
      letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
      letI : SigmaCompactSpace (X.term (subseq k)).M := (X.term (subseq k)).sigmaCompact
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) (Φ.target k) β ψ (gRefT k)
        (fun _ t => (X.term (subseq k)).S.metric t) B)
    (hrel : forall k : Nat,
      letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
      letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
      letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k))
        (sourceMetricRestriction (I := I) Φ R k)
        (targetReferenceMetricPullback (I := I) Φ gRefT k) Crel)
    (hShiT : forall N : Nat, exists KShi : Real, 0 <= KShi /\
      forall k : Nat,
        letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
        letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
        letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
        letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
        letI : SigmaCompactSpace (X.term (subseq k)).M := (X.term (subseq k)).sigmaCompact
        Bounds.Ricci.MovingShiBoundOn (I := I) (Φ.target k) β ψ
          (fun _ t => (X.term (subseq k)).S.metric t) N KShi)
    (hcovSource : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall j : Nat, exists Cs : Real, 0 <= Cs /\
        forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
          forall y : Foundations.SourceDomain (I := I) Φ k, (y : P.M) ∈ bf.grow k ->
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
            letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
            letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (sourceMetric (I := I) Φ k t)
              (sourceMetricRestriction (I := I) Φ R k) y <= Cs)
    (hlipG : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall p : Nat, exists Lt : Real, 0 <= Lt /\
        forall (k : Nat) (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
          forall a : Nat, a <= p ->
            forall y : Foundations.SourceDomain (I := I) Φ k, (y : P.M) ∈ bf.grow k ->
              letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
              letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
              letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
              letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
              letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (sourceMetric (I := I) Φ k s)
                (sourceMetric (I := I) Φ k t)
                (sourceMetricRestriction (I := I) Φ R k) y <= Lt * |s - t|)
    (g0 : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (h0 : (0 : Real) ∈ Set.Icc β ψ)
    (hcp : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall K : Set P.M, IsCompact K -> forall ε : Real, 0 < ε ->
        exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ Φ.source k ∧
          (letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
           letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
           letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
           letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
           letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
             Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
           DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Foundations.sourceCompactSet (I := I) Φ k K) 0
             (sourceMetric (I := I) Φ k 0)
             (sourceMetricRestriction (I := I) Φ (k := k) g0)
             (sourceMetricRestriction (I := I) Φ R k) < ε)) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    (endgameCo Φ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1 hBmax1 hequivT hrel
      hShiT hcovSource hlipG).gInf 0 = g0 :=
  gInf_zero_eq (I := I) Φ R bf hsrc β ψ
    (endgameCo Φ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1 hBmax1 hequivT hrel
      hShiT hcovSource hlipG) h0 g0
    (conv0_of_cp (I := I) Φ R hsrc g0 hcp)

theorem flowLimit_endgame
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (Φ₀ : Foundations.PointedCGHMaps (I := I) X mc.limit mc.subseq)
    (R : letI : TopologicalSpace mc.limit.M := mc.limit.topology;
      letI : ChartedSpace H mc.limit.M := mc.limit.charted; letI : IsManifold I ∞ mc.limit.M :=
        mc.limit.smooth;
      SmoothRiemannianMetric I mc.limit.M)
    (bf : BumpFamily (I := I) Φ₀) (hsrc : SourceIsSigmaCompact Φ₀) (htgt : TargetIsSigmaCompact Φ₀)
    (β ψ : Real) (hβψ : β <= ψ) (hwin : Set.Icc β ψ ⊆ X.D.regular)
    (gRefT : forall k : Nat,
      letI : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
      letI : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
      letI : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
      SmoothRiemannianMetric I ((X.term (mc.subseq k)).M))
    (B : Real -> Real) (Crel Bmax : Real)
    (hBmax : forall t : Real, t ∈ Set.Icc β ψ -> B t <= Bmax)
    (hCrel1 : 1 <= Crel) (hBmax1 : 1 <= Bmax)
    (hequivT : forall k : Nat,
      letI : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
      letI : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
      letI : T2Space (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).t2
      letI : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
      letI : SigmaCompactSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).sigmaCompact
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) (Φ₀.target k) β ψ (gRefT k)
        (fun _ t => (X.term (mc.subseq k)).S.metric t) B)
    (hrel : forall k : Nat,
      letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomTop (I := I) Φ₀ k
      letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomCharted (I := I) Φ₀ k
      letI : T2Space (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomT2 (I := I) Φ₀ k
      letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomSmooth (I := I) Φ₀ k
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (Foundations.SourceDomain (I := I) Φ₀ k))
        (sourceMetricRestriction (I := I) Φ₀ R k)
        (targetReferenceMetricPullback (I := I) Φ₀ gRefT k) Crel)
    (hShiT : forall N : Nat, exists KShi : Real, 0 <= KShi /\
      forall k : Nat,
        letI : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
        letI : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
        letI : T2Space (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).t2
        letI : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
        letI : SigmaCompactSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).sigmaCompact
        Bounds.Ricci.MovingShiBoundOn (I := I) (Φ₀.target k) β ψ
          (fun _ t => (X.term (mc.subseq k)).S.metric t) N KShi)
    (hcovSource : letI : TopologicalSpace mc.limit.M := mc.limit.topology;
        letI : ChartedSpace H mc.limit.M := mc.limit.charted; letI : T2Space mc.limit.M :=
          mc.limit.t2;
        letI : IsManifold I ∞ mc.limit.M :=
          mc.limit.smooth; letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact;
      forall j : Nat, exists Cs : Real, 0 <= Cs /\
        forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
          forall y : Foundations.SourceDomain (I := I) Φ₀ k, (y : mc.limit.M) ∈ bf.grow k ->
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomTop (I := I) Φ₀ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomCharted (I := I) Φ₀ k
            letI : T2Space (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomT2 (I := I) Φ₀ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomSmooth (I := I) Φ₀ k
            letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ₀ k) :=
              Foundations.sourceDomSigmaOf (I := I) Φ₀ k (hsrc k)
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (sourceMetric (I := I) Φ₀ k t)
              (sourceMetricRestriction (I := I) Φ₀ R k) y <= Cs)
    (hlipG : letI : TopologicalSpace mc.limit.M := mc.limit.topology;
        letI : ChartedSpace H mc.limit.M := mc.limit.charted; letI : T2Space mc.limit.M :=
          mc.limit.t2;
        letI : IsManifold I ∞ mc.limit.M :=
          mc.limit.smooth; letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact;
      forall p : Nat, exists Lt : Real, 0 <= Lt /\
        forall (k : Nat) (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
          forall a : Nat, a <= p ->
            forall y : Foundations.SourceDomain (I := I) Φ₀ k, (y : mc.limit.M) ∈ bf.grow k ->
              letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomTop (I := I) Φ₀ k
              letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomCharted (I := I) Φ₀ k
              letI : T2Space (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomT2 (I := I) Φ₀ k
              letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomSmooth (I := I) Φ₀ k
              letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ₀ k) :=
                Foundations.sourceDomSigmaOf (I := I) Φ₀ k (hsrc k)
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (sourceMetric (I := I) Φ₀ k s)
                (sourceMetric (I := I) Φ₀ k t)
                (sourceMetricRestriction (I := I) Φ₀ R k) y <= Lt * |s - t|)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ)
    (h0 : (0 : Real) ∈ Set.Icc β ψ)
    (hcp : letI : TopologicalSpace mc.limit.M := mc.limit.topology;
        letI : ChartedSpace H mc.limit.M := mc.limit.charted; letI : T2Space mc.limit.M :=
          mc.limit.t2;
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth;
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact;
      forall K : Set mc.limit.M, IsCompact K -> forall ε : Real, 0 < ε ->
        exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ Φ₀.source k ∧
          (letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomTop (I := I) Φ₀ k
           letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomCharted (I := I) Φ₀ k
           letI : T2Space (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomT2 (I := I) Φ₀ k
           letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomSmooth (I := I) Φ₀ k
           letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ₀ k) :=
             Foundations.sourceDomSigmaOf (I := I) Φ₀ k (hsrc k)
           DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Foundations.sourceCompactSet (I := I) Φ₀ k K) 0
             (sourceMetric (I := I) Φ₀ k 0)
             (sourceMetricRestriction (I := I) Φ₀ (k := k) mc.limit.metric)
             (sourceMetricRestriction (I := I) Φ₀ R k) < ε))
    (hsol :
      letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      letI : T2Space mc.limit.M := mc.limit.t2
      letI : IsManifold I 1 mc.limit.M :=
        IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
          (by decide : (1 : WithTop ℕ∞) ≤ ∞)
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
        change IsManifold I ∞ mc.limit.M
        infer_instance
      DifferentialGeometry.RicciFlow.IsSolutionOn (I := I)
        ({
          metric := (endgameCo Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1
          hBmax1 hequivT hrel hShiT hcovSource hlipG).gInf } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := mc.limit.M)) (X.D))
    (scalar : Foundations.ScalarPullbackTendsto (I := I)
      ((Compactness.Limits.flowOfMetric_atTime (I := I) X.D mc.limit
        (endgameCo Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1 hBmax1 hequivT
        hrel hShiT hcovSource hlipG).gInf hsol 0
          (endgameCo_zero Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1 hBmax1
            hequivT hrel hShiT hcovSource hlipG mc.limit.metric h0 hcp)).symm ▸
        (Φ₀.compSubseq
          (endgameCo Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1 hBmax1
          hequivT hrel hShiT hcovSource hlipG).φ
          (endgameCo Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1 hBmax1
          hequivT hrel hShiT hcovSource hlipG).strictMono) :
        Foundations.PointedCGHMaps (I := I) X
          ((Compactness.Limits.flowOfMetric (I := I) X.D mc.limit
            (endgameCo Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1 hBmax1
            hequivT hrel hShiT hcovSource hlipG).gInf hsol).atTime 0)
          (mc.subseq ∘
            (endgameCo Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax hCrel1 hBmax1
            hequivT hrel hShiT hcovSource hlipG).φ))) :
    Compactness.Limits.HasSmoothCheegerGromovLimit (I := I) X := by
  let : TopologicalSpace mc.limit.M := mc.limit.topology
  let : ChartedSpace H mc.limit.M := mc.limit.charted
  let : T2Space mc.limit.M := mc.limit.t2
  let : IsManifold I ∞ mc.limit.M := mc.limit.smooth
  let : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
  let : IsManifold I 1 mc.limit.M :=
    IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
    change IsManifold I ∞ mc.limit.M
    infer_instance
  let co := endgameCo Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax
    hCrel1 hBmax1 hequivT hrel hShiT hcovSource hlipG
  have hzero : co.gInf 0 = mc.limit.metric :=
    endgameCo_zero Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax
      hCrel1 hBmax1 hequivT hrel hShiT hcovSource hlipG mc.limit.metric h0 hcp
  have hL0 :
      (Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0 = mc.limit :=
    Compactness.Limits.flowOfMetric_atTime (I := I) X.D mc.limit co.gInf hsol 0 hzero
  have hricciRaw := FlowMetricConvergenceData.ricci_convergence (I := I) (X := X)
    Φ₀ R bf hsrc htgt β ψ ((Crel * Bmax)⁻¹)
    (inv_pos.2 (mul_pos (lt_of_lt_of_le one_pos hCrel1)
      (lt_of_lt_of_le one_pos hBmax1)))
    (hbound_of_equiv (I := I) (Φ := Φ₀) R hsrc htgt β ψ gRefT B Crel Bmax
      hBmax hCrel1 hequivT hrel)
    (covTail_of_bounds (I := I) (Φ := Φ₀) R bf hsrc β ψ hcovSource)
    co hcarrier
  have hricRaw := FlowMetricConvergenceData.ricNorm_convergence (I := I) (Φ := Φ₀) R bf hsrc htgt β ψ
    ((Crel * Bmax)⁻¹)
    (inv_pos.2 (mul_pos (lt_of_lt_of_le one_pos hCrel1)
      (lt_of_lt_of_le one_pos hBmax1)))
    (hbound_of_equiv (I := I) (Φ := Φ₀) R hsrc htgt β ψ gRefT B Crel Bmax
      hBmax hCrel1 hequivT hrel)
    (covTail_of_bounds (I := I) (Φ := Φ₀) R bf hsrc β ψ hcovSource)
    co hcarrier
  have map_cast {P Q : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
      {s : Nat → Nat} (h : P = Q) (maps : Foundations.PointedCGHMaps (I := I) X Q s)
      (k : Nat) (x : P.M) :
      HEq ((h.symm ▸ maps : Foundations.PointedCGHMaps (I := I) X P s).map k x)
        (maps.map k (h ▸ x)) := by
    cases h
    rfl
  have hmap (k : Nat) (x : mc.limit.M) :
      (hL0.symm ▸ (Φ₀.compSubseq co.φ co.strictMono) : Foundations.PointedCGHMaps (I := I) X
        ((Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0)
        (mc.subseq ∘ co.φ)).map k x =
        (Φ₀.compSubseq co.φ co.strictMono).map k x := by
    have hx : hL0 ▸ x = x :=
      eq_of_heq ((eqRec_heq
        (φ := fun P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I) => P.M) hL0) x)
    exact (eq_of_heq (map_cast hL0 (Φ₀.compSubseq co.φ co.strictMono) k x)).trans
      (congrArg (fun y => (Φ₀.compSubseq co.φ co.strictMono).map k y) hx)
  have ricciNorm : Foundations.RicNormPullback (I := I)
      (hL0.symm ▸ (Φ₀.compSubseq co.φ co.strictMono) : Foundations.PointedCGHMaps (I := I) X
        ((Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0)
        (mc.subseq ∘ co.φ)) := by
    unfold Foundations.RicNormPullback Foundations.FunctionPullbackTendsto
    intro t ht x
    change mc.limit.M at x
    change Filter.Tendsto _ Filter.atTop
      (nhds (normSq0S (I := I) (co.gInf t) x 2
        (metricRicci (I := I) (co.gInf t) x)))
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall (fun k => ?_))
      (hricRaw t ht x)
    let : TopologicalSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).topology
    let : ChartedSpace H (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).charted
    let : IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).smooth
    let : SigmaCompactSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).sigmaCompact
    let : T2Space (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).t2
    let : IsManifold I 1 (X.term ((mc.subseq ∘ co.φ) k)).M :=
      IsManifold.of_le (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
        (X.term ((mc.subseq ∘ co.φ) k)).M := by
      change IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M
      infer_instance
    exact congrArg
      (fun y => DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I)
        (X.term ((mc.subseq ∘ co.φ) k)).S t y) (hmap k x).symm
  exact flowLimit_of_mc (I := I) mc Φ₀ R bf hsrc β ψ hcarrier co hzero
    hsol scalar hricciRaw ricciNorm

theorem flowLimit_of_regularity
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (Φ₀ : Foundations.PointedCGHMaps (I := I) X mc.limit mc.subseq)
    (R : letI : TopologicalSpace mc.limit.M := mc.limit.topology;
      letI : ChartedSpace H mc.limit.M := mc.limit.charted;
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth;
      SmoothRiemannianMetric I mc.limit.M)
    (bf : BumpFamily (I := I) Φ₀) (hsrc : SourceIsSigmaCompact Φ₀) (htgt : TargetIsSigmaCompact Φ₀)
    (β ψ : Real) (hβψ : β ≤ ψ) (hwin : Set.Icc β ψ ⊆ X.D.regular)
    (gRefT : ∀ k : Nat,
      letI : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
      letI : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
      letI : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
      SmoothRiemannianMetric I ((X.term (mc.subseq k)).M))
    (B : Real → Real) (Crel Bmax : Real)
    (hBmax : ∀ t : Real, t ∈ Set.Icc β ψ → B t ≤ Bmax)
    (hCrel1 : 1 ≤ Crel) (hBmax1 : 1 ≤ Bmax)
    (hequivT : ∀ k : Nat,
      letI : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
      letI : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
      letI : T2Space (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).t2
      letI : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
      letI : SigmaCompactSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).sigmaCompact
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) (Φ₀.target k) β ψ (gRefT k)
        (fun _ t ↦ (X.term (mc.subseq k)).S.metric t) B)
    (hrel : ∀ k : Nat,
      letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomTop (I := I) Φ₀ k
      letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomCharted (I := I) Φ₀ k
      letI : T2Space (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomT2 (I := I) Φ₀ k
      letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomSmooth (I := I) Φ₀ k
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (Foundations.SourceDomain (I := I) Φ₀ k))
        (sourceMetricRestriction (I := I) Φ₀ R k)
        (targetReferenceMetricPullback (I := I) Φ₀ gRefT k) Crel)
    (hShiT : ∀ N : Nat, ∃ KShi : Real, 0 ≤ KShi ∧
      ∀ k : Nat,
        letI : TopologicalSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).topology
        letI : ChartedSpace H (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).charted
        letI : T2Space (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).t2
        letI : IsManifold I ∞ (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).smooth
        letI : SigmaCompactSpace (X.term (mc.subseq k)).M := (X.term (mc.subseq k)).sigmaCompact
        Bounds.Ricci.MovingShiBoundOn (I := I) (Φ₀.target k) β ψ
          (fun _ t ↦ (X.term (mc.subseq k)).S.metric t) N KShi)
    (hcovSource : letI : TopologicalSpace mc.limit.M := mc.limit.topology;
        letI : ChartedSpace H mc.limit.M := mc.limit.charted;
        letI : T2Space mc.limit.M := mc.limit.t2;
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth;
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact;
      ∀ j : Nat, ∃ Cs : Real, 0 ≤ Cs ∧
        ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
          ∀ y : Foundations.SourceDomain (I := I) Φ₀ k, (y : mc.limit.M) ∈ bf.grow k →
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomTop (I := I) Φ₀ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomCharted (I := I) Φ₀ k
            letI : T2Space (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomT2 (I := I) Φ₀ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomSmooth (I := I) Φ₀ k
            letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ₀ k) :=
              Foundations.sourceDomSigmaOf (I := I) Φ₀ k (hsrc k)
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (sourceMetric (I := I) Φ₀ k t)
              (sourceMetricRestriction (I := I) Φ₀ R k) y ≤ Cs)
    (hlipG : letI : TopologicalSpace mc.limit.M := mc.limit.topology;
        letI : ChartedSpace H mc.limit.M := mc.limit.charted;
        letI : T2Space mc.limit.M := mc.limit.t2;
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth;
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact;
      ∀ p : Nat, ∃ Lt : Real, 0 ≤ Lt ∧
        ∀ (k : Nat) (s t : Real), s ∈ Set.Icc β ψ → t ∈ Set.Icc β ψ →
          ∀ a : Nat, a ≤ p →
            ∀ y : Foundations.SourceDomain (I := I) Φ₀ k, (y : mc.limit.M) ∈ bf.grow k →
              letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomTop (I := I) Φ₀ k
              letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomCharted (I := I) Φ₀ k
              letI : T2Space (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomT2 (I := I) Φ₀ k
              letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomSmooth (I := I) Φ₀ k
              letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ₀ k) :=
                Foundations.sourceDomSigmaOf (I := I) Φ₀ k (hsrc k)
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (sourceMetric (I := I) Φ₀ k s)
                (sourceMetric (I := I) Φ₀ k t)
                (sourceMetricRestriction (I := I) Φ₀ R k) y ≤ Lt * |s - t|)
    (hcarrier : X.D.carrier ⊆ Set.Icc β ψ)
    (h0 : (0 : Real) ∈ Set.Icc β ψ)
    (hcp : letI : TopologicalSpace mc.limit.M := mc.limit.topology;
        letI : ChartedSpace H mc.limit.M := mc.limit.charted;
        letI : T2Space mc.limit.M := mc.limit.t2;
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth;
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact;
      ∀ K : Set mc.limit.M, IsCompact K → ∀ ε : Real, 0 < ε →
        ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k → K ⊆ Φ₀.source k ∧
          (letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomTop (I := I) Φ₀ k
           letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomCharted (I := I) Φ₀ k
           letI : T2Space (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomT2 (I := I) Φ₀ k
           letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ₀ k) := Foundations.sourceDomSmooth (I := I) Φ₀ k
           letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ₀ k) :=
             Foundations.sourceDomSigmaOf (I := I) Φ₀ k (hsrc k)
           DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Foundations.sourceCompactSet (I := I) Φ₀ k K) 0
             (sourceMetric (I := I) Φ₀ k 0)
             (sourceMetricRestriction (I := I) Φ₀ (k := k) mc.limit.metric)
             (sourceMetricRestriction (I := I) Φ₀ R k) < ε)) :
    letI : TopologicalSpace mc.limit.M := mc.limit.topology
    letI : ChartedSpace H mc.limit.M := mc.limit.charted
    letI : T2Space mc.limit.M := mc.limit.t2
    letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
    letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
    letI : IsManifold I 1 mc.limit.M :=
      IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
      change IsManifold I ∞ mc.limit.M
      infer_instance
    let co := endgameCo Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax
      hCrel1 hBmax1 hequivT hrel hShiT hcovSource hlipG
    ∀ (_hsmooth : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := mc.limit.M) X.D
          ({ metric := co.gInf } :
            SolutionFamily (I := I) (M := mc.limit.M)).metric)
      (_hscalarCont : ContinuousOn
        (fun q : Real × mc.limit.M ↦ metricScalarAt (I := I) (co.gInf q.1) q.2)
        (X.D.carrier ×ˢ (Set.univ : Set mc.limit.M)))
      (_hscalarTime : ∀ t ∈ X.D.carrier, ∀ x : mc.limit.M,
        DifferentiableWithinAt Real
          (fun s : Real ↦ metricScalarAt (I := I) (co.gInf s) x) X.D.carrier t)
      (_hricciCont : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := mc.limit.M) 2
        X.D.carrier (fun t x ↦ metricRicciAt (I := I) (co.gInf t) x))
      (_hrm04Cont : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := mc.limit.M) 4
        X.D.carrier (fun t x ↦ metricRm04At (I := I) (co.gInf t) x)),
      Compactness.Limits.HasSmoothCheegerGromovLimit (I := I) X := by
  dsimp only
  intro hsmooth hscalarCont hscalarTime hricciCont hrm04Cont
  let : TopologicalSpace mc.limit.M := mc.limit.topology
  let : ChartedSpace H mc.limit.M := mc.limit.charted
  let : T2Space mc.limit.M := mc.limit.t2
  let : IsManifold I ∞ mc.limit.M := mc.limit.smooth
  let : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
  let : IsManifold I 1 mc.limit.M :=
    IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
    change IsManifold I ∞ mc.limit.M
    infer_instance
  let co := endgameCo Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax
    hCrel1 hBmax1 hequivT hrel hShiT hcovSource hlipG
  have hpde : ∀ t ∈ X.D.regular, ∀ (x : mc.limit.M) (v w : TangentSpace I x),
      HasDerivAt (fun s : Real ↦ (co.gInf s).inner x v w)
        ((-2 : Real) * ricciTensor (I := I) (co.gInf t) x v w) t := by
    intro t ht x v w
    have htIcc : t ∈ Set.Icc β ψ := hcarrier (X.D.regular_subset ht)
    have hIcc : Set.Icc β ψ ∈ 𝓝 t :=
      Filter.mem_of_superset (X.D.regular_mem_nhds ht) hcarrier
    exact (FlowMetricConvergenceData.gInf_pde (I := I) (Φ := Φ₀) R bf hsrc htgt β ψ hwin
      ((Crel * Bmax)⁻¹)
      (inv_pos.2 (mul_pos (lt_of_lt_of_le one_pos hCrel1)
        (lt_of_lt_of_le one_pos hBmax1)))
      (hbound_of_equiv (I := I) (Φ := Φ₀) R hsrc htgt β ψ gRefT B Crel Bmax
        hBmax hCrel1 hequivT hrel)
      (covTail_of_bounds (I := I) (Φ := Φ₀) R bf hsrc β ψ hcovSource)
      co x v w htIcc).hasDerivAt hIcc
  have hsol : IsSolutionOn (I := I)
      ({ metric := co.gInf } : SolutionFamily (I := I) (M := mc.limit.M)) (X.D) :=
    DifferentialGeometry.RicciFlow.isSolutionOn_of_reg
      (I := I) co.gInf hsmooth hpde hscalarCont hscalarTime hricciCont hrm04Cont
  have hzero : co.gInf 0 = mc.limit.metric :=
    endgameCo_zero Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel Bmax hBmax
      hCrel1 hBmax1 hequivT hrel hShiT hcovSource hlipG mc.limit.metric h0 hcp
  have hL0 :
      (Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0 = mc.limit :=
    Compactness.Limits.flowOfMetric_atTime (I := I) X.D mc.limit co.gInf hsol 0 hzero
  have hscalarRaw := FlowMetricConvergenceData.scalar_convergence (I := I) (Φ := Φ₀) R bf hsrc htgt β ψ
    ((Crel * Bmax)⁻¹)
    (inv_pos.2 (mul_pos (lt_of_lt_of_le one_pos hCrel1)
      (lt_of_lt_of_le one_pos hBmax1)))
    (hbound_of_equiv (I := I) (Φ := Φ₀) R hsrc htgt β ψ gRefT B Crel Bmax
      hBmax hCrel1 hequivT hrel)
    (covTail_of_bounds (I := I) (Φ := Φ₀) R bf hsrc β ψ hcovSource)
    co hcarrier
  have map_cast {P Q : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
      {s : Nat → Nat} (h : P = Q) (maps : Foundations.PointedCGHMaps (I := I) X Q s)
      (k : Nat) (x : P.M) :
      HEq ((h.symm ▸ maps : Foundations.PointedCGHMaps (I := I) X P s).map k x)
        (maps.map k (h ▸ x)) := by
    cases h
    rfl
  have hmap (k : Nat) (x : mc.limit.M) :
      (hL0.symm ▸ (Φ₀.compSubseq co.φ co.strictMono) : Foundations.PointedCGHMaps (I := I) X
        ((Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0)
        (mc.subseq ∘ co.φ)).map k x =
        (Φ₀.compSubseq co.φ co.strictMono).map k x := by
    have hx : hL0 ▸ x = x :=
      eq_of_heq ((eqRec_heq
        (φ := fun P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I) => P.M) hL0) x)
    exact (eq_of_heq (map_cast hL0 (Φ₀.compSubseq co.φ co.strictMono) k x)).trans
      (congrArg (fun y => (Φ₀.compSubseq co.φ co.strictMono).map k y) hx)
  have scalar : Foundations.ScalarPullbackTendsto (I := I)
      (hL0.symm ▸ (Φ₀.compSubseq co.φ co.strictMono) : Foundations.PointedCGHMaps (I := I) X
        ((Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol).atTime 0)
        (mc.subseq ∘ co.φ)) := by
    unfold Foundations.ScalarPullbackTendsto Foundations.FunctionPullbackTendsto
    intro t ht x
    change mc.limit.M at x
    change Filter.Tendsto _ Filter.atTop
      (nhds (metricScalarAt (I := I) (co.gInf t) x))
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall (fun k => ?_))
      (hscalarRaw t ht x)
    let : TopologicalSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).topology
    let : ChartedSpace H (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).charted
    let : IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).smooth
    let : SigmaCompactSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).sigmaCompact
    let : T2Space (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).t2
    let : IsManifold I 1 (X.term ((mc.subseq ∘ co.φ) k)).M :=
      IsManifold.of_le (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
        (X.term ((mc.subseq ∘ co.φ) k)).M := by
      change IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M
      infer_instance
    exact congrArg
      (fun y => (X.term ((mc.subseq ∘ co.φ) k)).S.scalar t y) (hmap k x).symm
  exact flowLimit_endgame (I := I) mc Φ₀ R bf hsrc htgt β ψ hβψ hwin gRefT B Crel
    Bmax hBmax hCrel1 hBmax1 hequivT hrel hShiT hcovSource hlipG hcarrier h0 hcp
    hsol scalar

end Endgame


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

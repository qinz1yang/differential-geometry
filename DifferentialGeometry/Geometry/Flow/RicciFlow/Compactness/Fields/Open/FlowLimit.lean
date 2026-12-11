module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.CurvatureConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.Equation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
public import DifferentialGeometry.Geometry.Curvature.Family.Regularity

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Geometry.Metric.SolutionBasic (SolutionFamily)
open DifferentialGeometry.RicciFlow (IsSolutionOn)

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

variable {X : Foundations.PointedFlowSeq (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)

namespace OpenMetricConvergenceData

theorem isSolution
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} (htgt : TargetIsSigmaCompact Φ)
    {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b t₀ ht₀)
    (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc a b t₀)
    (cLow : Nat → Real) (hcLow : ∀ n, 0 < cLow n)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ n k : Nat, ∀ t : Real,
        t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b t₀ n →
        ∀ (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow n * R.inner (y : P.M) v v ≤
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
      ∀ n q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real),
        t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b t₀ n →
        ∀ z : P.M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc k t) R z ≤ C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    IsSolutionOn (I := I)
      ({ metric := co.gInf } :
        SolutionFamily (I := I) (M := P.M)) (X.D) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) P.M := by
    change IsManifold I ∞ P.M
    infer_instance
  have hgram := OpenMetricConvergenceData.gramSmooth (htgt := htgt) (I := I) (Φ := Φ) ht₀ hD co
  have hsmooth : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := P.M) X.D
      ({ metric := co.gInf } :
        SolutionFamily (I := I) (M := P.M)).metric := by
    exact hD.symm ▸
      OpenMetricConvergenceData.smoothMetric_of_convergence (htgt := htgt) (I := I) (Φ := Φ) ht₀ hD co
  have hpde : ∀ t ∈ X.D.regular, ∀ (x : P.M) (v w : TangentSpace I x),
      HasDerivAt (fun s : Real => (co.gInf s).inner x v w)
        ((-2 : Real) * ricciTensor (I := I) (co.gInf t) x v w) t :=
    fun t ht x v w => OpenMetricConvergenceData.gInf_pde (htgt := htgt) (I := I) (Φ := Φ) ht₀ hD co
      cLow hcLow hbound hcovTail ht x v w
  have hscalarCont : ContinuousOn
      (fun q : Real × P.M => metricScalarAt (I := I) (co.gInf q.1) q.2)
      (X.D.carrier ×ˢ (Set.univ : Set P.M)) := by
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using
      (DifferentialGeometry.Geometry.Curvature.scalarCont_interior_of_chartGram
        (I := I) co.gInf a b hgram)
  have hscalarTime : ∀ t ∈ X.D.carrier, ∀ x : P.M,
      DifferentiableWithinAt Real
        (fun s : Real => metricScalarAt (I := I) (co.gInf s) x) X.D.carrier t := by
    intro t ht x
    have htOpen : t ∈ Set.Ioo a b := by
      simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using ht
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using
      (DifferentialGeometry.Geometry.Curvature.scalarTime_interior_of_chartGram
        (I := I) co.gInf a b hgram t htOpen x)
  have hricciCont : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 X.D.carrier
      (fun t x => metricRicciAt (I := I) (co.gInf t) x) := by
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using
      (DifferentialGeometry.Geometry.Curvature.ricciCont_interior_of_chartGram
        (I := I) co.gInf a b hgram)
  have hrm04Cont : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 4 X.D.carrier
      (fun t x => metricRm04At (I := I) (co.gInf t) x) := by
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using
      (DifferentialGeometry.Geometry.Curvature.rm04Cont_interior_of_chartGram
        (I := I) co.gInf a b hgram)
  exact DifferentialGeometry.RicciFlow.isSolutionOn_of_reg (I := I)
    co.gInf hsmooth hpde hscalarCont hscalarTime hricciCont hrm04Cont

end OpenMetricConvergenceData

noncomputable def smoothFlowLimitSubsequenceOfOpenMetricConvergence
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
    {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b t₀ ht₀)
    (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc a b t₀)
    (hLmetric :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : T2Space L.M := L.t2
      letI : IsManifold I ∞ L.M := L.smooth
      letI : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t : Real, t ∈ X.D.carrier →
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
  have hLm : ∀ t : Real, t ∈ X.D.carrier →
      L.S.metric t = co.gInf t :=
    fun t ht => eq_of_heq (hLmetric t ht)
  have hmetricRaw : Foundations.MetricInnerPullbackTendsto (I := I)
      (Φ.compSubseq co.φ co.strictMono) co.gInf :=
    OpenMetricConvergenceData.metric_convergence (I := I) Φ ht₀ hD co
  have hmetric : Foundations.MetricPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) :=
    Foundations.MetricInnerPullbackTendsto.congr_metric (I := I)
      (fun t ht => (hLm t ht).symm) hmetricRaw
  have hscalar : Foundations.ScalarPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) := scalar
  have hricci : Foundations.RicciPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) :=
    Foundations.MetricRicciPullbackTendsto.congr_metric (I := I)
      (fun t ht => (hLm t ht).symm) ricci
  have hricciNorm : Foundations.RicNormPullback (I := I) (Φ.compSubseq co.φ co.strictMono) := ricciNorm
  set mc' := mc.compSubseq co.φ co.strictMono with hmc'
  set Φ' := Φ.compSubseq co.φ co.strictMono with hΦ'
  have hσsource' : ∀ k : Nat, IsSigmaCompact (Φ'.source k) :=
    fun k => DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
      (Foundations.PointedCGHMaps.source_open (I := I) Φ' k)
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
      source_sigmaCompact := hσsource'
      target_sigmaCompact := ?_
      refMetric := ?_
      convergence := ?_ }
  · intro k
    let : TopologicalSpace (X.term (mc'.subseq k)).M :=
      (X.term (mc'.subseq k)).topology
    let : ChartedSpace H (X.term (mc'.subseq k)).M :=
      (X.term (mc'.subseq k)).charted
    let : SigmaCompactSpace (X.term (mc'.subseq k)).M :=
      (X.term (mc'.subseq k)).sigmaCompact
    exact DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
      (Foundations.PointedCGHMaps.target_open (I := I) Φ' k)
  · intro k
    exact fun _ => sourceMetricRestriction (I := I) Φ' R k
  · intro K hK p c d hcd ε hε
    have hcdOpen : Set.Icc c d ⊆ Set.Ioo a b := by
      intro t ht
      simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using hcd ht
    obtain ⟨n, hn⟩ := Analysis.TimeInterval.RealTimeInterval.exists_window_superset ht₀ hcdOpen
    let coN := OpenMetricConvergenceData.atWindow Φ co n
    have hLmN : ∀ t : Real,
        t ∈ Set.Icc (Analysis.TimeInterval.RealTimeInterval.openWindowLeft a t₀ n)
          (Analysis.TimeInterval.RealTimeInterval.openWindowRight b t₀ n) →
        L.S.metric t = coN.gInf t := by
      intro t ht
      change L.S.metric t = co.gInf t
      apply hLm t
      have htOpen := Analysis.TimeInterval.RealTimeInterval.openWindow_subset ht₀ n ht
      simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using htOpen
    have hbridge := restrictPullback_derivNormSupOn_tendsto_zero (I := I) Φ R bf hsrc
      (Analysis.TimeInterval.RealTimeInterval.openWindowLeft a t₀ n)
      (Analysis.TimeInterval.RealTimeInterval.openWindowRight b t₀ n) coN
      (letI : TopologicalSpace L.M := L.topology;
        letI : ChartedSpace H L.M := L.charted;
        letI : IsManifold I ∞ L.M := L.smooth;
        letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) L.M := by
          change IsManifold I ∞ L.M
          infer_instance
        letI : SigmaCompactSpace L.M := L.sigmaCompact;
        letI : T2Space L.M := L.t2;
        L.S.metric) hLmN K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := hbridge
    refine ⟨k₀, fun k hk t ht => ?_⟩
    exact hk₀ k hk t (hn ht)

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem smoothFlowLimitSubsequenceOfOpenMetricConvergence_limit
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
    {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b t₀ ht₀)
    (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc a b t₀)
    (hLmetric :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : T2Space L.M := L.t2
      letI : IsManifold I ∞ L.M := L.smooth
      letI : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t : Real, t ∈ X.D.carrier →
        HEq (L.S.metric t) (co.gInf t))
    (scalar : Foundations.ScalarPullbackTendsto (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X (L.atTime 0) (mc.subseq ∘ co.φ)))
    (ricci : Foundations.MetricRicciPullbackTendsto (I := I)
      (Φ.compSubseq co.φ co.strictMono) co.gInf)
    (ricciNorm : Foundations.RicNormPullback (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        Foundations.PointedCGHMaps (I := I) X (L.atTime 0) (mc.subseq ∘ co.φ))) :
    (smoothFlowLimitSubsequenceOfOpenMetricConvergence (I := I) mc L P hPlim hPL Φ R bf hsrc ht₀ hD co
      hLmetric scalar ricci ricciNorm).limit.L = L := by
  cases hPL
  rfl

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem flowLimit_of_open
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
    {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b t₀ ht₀)
    (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc a b t₀)
    (hLmetric :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : T2Space L.M := L.t2
      letI : IsManifold I ∞ L.M := L.smooth
      letI : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t : Real, t ∈ X.D.carrier →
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
  (smoothFlowLimitSubsequenceOfOpenMetricConvergence (I := I) mc L P hPlim hPL Φ R bf hsrc ht₀ hD co
    hLmetric scalar ricci ricciNorm).hasSmoothCheegerGromovLimit


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

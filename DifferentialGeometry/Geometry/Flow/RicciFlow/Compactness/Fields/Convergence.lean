module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MetricExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.AllPoints

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Geometry.Metric.SolutionBasic (SolutionFamily)
open DifferentialGeometry.RicciFlow (IsSolutionOn)

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [finiteE : FiniteDimensional Real E] [CompleteSpace E]
  [neZeroE : NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]

section ConvergenceField

variable {X : Foundations.PointedFlowSeq (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
variable {subseq : Nat -> Nat}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)

include finiteE in
omit neZeroE [I.Boundaryless] in
theorem sourceCompactSet_image_eq
    (k : Nat) {K : Set P.M}
    (hKsrc : letI : TopologicalSpace P.M := P.topology; K ⊆ Φ.source k) :
    Subtype.val '' (Foundations.sourceCompactSet (I := I) Φ k K) = K := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨⟨y, hKsrc hy⟩, hy, rfl⟩

include finiteE in
omit neZeroE [I.Boundaryless] in
theorem resSource_inner
    (k : Nat)
    (g : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (y : Foundations.SourceDomain (I := I) Φ k)
    (v w : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k;
      letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k;
      TangentSpace I y) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    (sourceMetricRestriction (I := I) Φ (k := k) g).inner y v w = g.inner (y : P.M) v w := rfl

include finiteE in
omit neZeroE [I.Boundaryless] in
theorem supOn_resSource_eq
    (hsrc : SourceIsSigmaCompact Φ) (k : Nat)
    (g₁ g₂ g₃ : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (C : Set (Foundations.SourceDomain (I := I) Φ k)) (p : Nat) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) C p (sourceMetricRestriction (I := I) Φ (k := k) g₁)
        (sourceMetricRestriction (I := I) Φ (k := k) g₂) (sourceMetricRestriction (I := I) Φ (k := k) g₃)
      = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Subtype.val '' C) p g₁ g₂ g₃ :=
  @DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNormSupOn_restrictOpen E _ _ finiteE _ H _ I
    P.M P.topology P.charted P.t2 P.smooth
    g₁ g₂ g₃ (Foundations.sourceOpen (I := I) Φ k)
    (Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)) (Foundations.sourceDomT2 (I := I) Φ k) C p

structure FlowMetricConvergenceData
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (β ψ : Real) where
  φ : Nat -> Nat
  strictMono : StrictMono φ
  gInf : letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    Real -> SmoothRiemannianMetric I P.M
  convergence : letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    forall K : Set P.M, IsCompact K -> forall p : Nat, forall ε : Real, 0 < ε ->
      exists k0 : Nat, forall k : Nat, k0 <= k ->
        forall t, t ∈ Set.Icc β ψ ->
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p
            (gSeqExt (I := I) Φ R bf hsrc (φ k) t) (gInf t) R < ε
  convergencePt : letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    forall K : Set P.M, IsCompact K -> forall p : Nat, forall ε : Real, 0 < ε ->
      exists k0 : Nat, forall k : Nat, k0 <= k ->
        forall t, t ∈ Set.Icc β ψ -> forall a : Nat, a <= p -> forall x, x ∈ K ->
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
            (gSeqExt (I := I) Φ R bf hsrc (φ k) t) (gInf t) R x < ε

namespace FlowMetricConvergenceData

noncomputable def restrict
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ}
    {β ψ c d : Real}
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hsub : Set.Icc c d ⊆ Set.Icc β ψ) :
    FlowMetricConvergenceData (I := I) Φ R bf hsrc c d where
  φ := co.φ
  strictMono := co.strictMono
  gInf := co.gInf
  convergence := by
    intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := co.convergence K hK p ε hε
    exact ⟨k₀, fun k hk t ht => hk₀ k hk t (hsub ht)⟩
  convergencePt := by
    intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := co.convergencePt K hK p ε hε
    exact ⟨k₀, fun k hk t ht a ha x hx =>
      hk₀ k hk t (hsub ht) a ha x hx⟩

noncomputable def compSubseq
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ}
    {β ψ : Real}
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (η : Nat → Nat) (hη : StrictMono η) :
    FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ where
  φ := co.φ ∘ η
  strictMono := co.strictMono.comp hη
  gInf := co.gInf
  convergence := by
    intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := co.convergence K hK p ε hε
    refine ⟨k₀, fun k hk t ht => ?_⟩
    simpa only [Function.comp_apply] using
      hk₀ (η k) (hk.trans (hη.id_le k)) t ht
  convergencePt := by
    intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := co.convergencePt K hK p ε hε
    refine ⟨k₀, fun k hk t ht a ha x hx => ?_⟩
    simpa only [Function.comp_apply] using
      hk₀ (η k) (hk.trans (hη.id_le k)) t ht a ha x hx

end FlowMetricConvergenceData

noncomputable def flowMetricConvergenceData
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (β ψ : Real) (hβψ : β <= ψ)
    (cLow : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
        forall (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k;
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k;
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v <=
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall q : Nat, exists C : Real, forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
        forall z : P.M, z ∈ bf.grow k ->
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeqExt (I := I) Φ R bf hsrc k t) R z <= C)
    (hlipTail : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall p : Nat, exists Lt : Real, 0 <= Lt /\
        forall (k : Nat) (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
          forall a : Nat, a <= p -> forall z : P.M, z ∈ bf.grow k ->
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc k s)
              (gSeqExt (I := I) Φ R bf hsrc k t) R z <= Lt * |s - t|)
    (hlipSource : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall k : Nat,
        letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
        letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
        letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
        letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
        letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
          Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
        letI : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) :=
          Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
        letI : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
        forall C : Set (Foundations.SourceDomain (I := I) Φ k), IsCompact C -> forall p : Nat,
          exists Ls : Real, 0 <= Ls /\
            forall (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
              forall b : Nat, b <= p -> forall y : Foundations.SourceDomain (I := I) Φ k, y ∈ C ->
                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) b (sourceMetric (I := I) Φ k s)
                  (sourceMetric (I := I) Φ k t)
                  (sourceMetricRestriction (I := I) Φ R k) y <= Ls * |s - t|) :
    FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ := by
  classical
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : T2Space P.M := P.t2
  letI : IsManifold I ∞ P.M := P.smooth
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  haveI : LocallyCompactSpace E := inferInstance
  haveI : LocallyCompactSpace H := I.locallyCompactSpace
  haveI : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  haveI : WeaklyLocallyCompactSpace P.M := inferInstance
  have hne : Nonempty P.M := ⟨P.basepoint⟩
  have hd := DifferentialGeometry.Topology.exists_dense_seq_Icc (beta := β) (psiT := ψ) hβψ
  have hAA := DifferentialGeometry.Geometry.Metric.Convergence.Window.exists_metric_subsequence_tendsto_in_derivative_sup_norm_on_compacts_uniformly_on_time_interval (I := I) hne β ψ R
    (gSeqExt (I := I) Φ R bf hsrc)
    hd.choose hd.choose_spec.1 hd.choose_spec.2
    (hgLip_gSeqExt (I := I) Φ R bf hsrc β ψ hlipTail hlipSource)
    (hbdd_gSeqExt (I := I) Φ R bf hsrc β ψ hcovTail)
    (fun rho _hρ =>
      hlow_gSeqExt (I := I) Φ R bf hsrc cLow β ψ hcLow hbound rho)
  refine
    { φ := hAA.choose
      strictMono := hAA.choose_spec.1
      gInf := hAA.choose_spec.2.choose
      convergence := hAA.choose_spec.2.choose_spec
      convergencePt := ?_ }
  intro K hK p ε hε
  obtain ⟨k0, hk0⟩ := hAA.choose_spec.2.choose_spec K hK p ε hε
  refine ⟨k0, fun k hk t ht a hap x hx => ?_⟩
  choose Cf hCf using fun q : Nat =>
    hbdd_gSeqExt (I := I) Φ R bf hsrc β ψ hcovTail
      hAA.choose hAA.choose_spec.1 t ht q K hK
  have hbddAbove : BddAbove {r : Real | exists b : Nat, b <= p ∧ exists z : P.M, z ∈ K ∧
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) b (gSeqExt (I := I) Φ R bf hsrc (hAA.choose k) t)
        (hAA.choose_spec.2.choose t) R z = r} := by
    refine ⟨(Finset.range (p + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos p)⟩
      (fun b => Cf b + Cf b + 1), ?_⟩
    rintro r ⟨b, hbp, z, hzK, rfl⟩
    obtain ⟨m0, hm0⟩ := hAA.choose_spec.2.choose_spec {z} isCompact_singleton p 1 zero_lt_one
    have hz : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) b (gSeqExt (I := I) Φ R bf hsrc (hAA.choose m0) t)
        (hAA.choose_spec.2.choose t) R z < 1 :=
      lt_of_le_of_lt
        (DifferentialGeometry.Geometry.Metric.Convergence.Window.derivNorm_le_sup_sing (I := I) p
          (gSeqExt (I := I) Φ R bf hsrc (hAA.choose m0) t)
          (hAA.choose_spec.2.choose t) R z b hbp)
        (hm0 m0 le_rfl t ht)
    have htri := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_triangle (I := I) b
      (gSeqExt (I := I) Φ R bf hsrc (hAA.choose k) t)
      (gSeqExt (I := I) Φ R bf hsrc (hAA.choose m0) t)
      (hAA.choose_spec.2.choose t) R z
    have hcov : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) b
        (gSeqExt (I := I) Φ R bf hsrc (hAA.choose k) t)
        (gSeqExt (I := I) Φ R bf hsrc (hAA.choose m0) t) R z <= Cf b + Cf b :=
      le_trans
        (DifferentialGeometry.Geometry.Metric.Convergence.Window.derivNorm_le_cov_add (I := I) b
          (gSeqExt (I := I) Φ R bf hsrc (hAA.choose k) t)
          (gSeqExt (I := I) Φ R bf hsrc (hAA.choose m0) t) R z)
        (add_le_add (hCf b k z hzK) (hCf b m0 z hzK))
    have hle : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) b
        (gSeqExt (I := I) Φ R bf hsrc (hAA.choose k) t)
        (hAA.choose_spec.2.choose t) R z <= Cf b + Cf b + 1 := by linarith
    exact le_trans hle
      (Finset.le_sup' (fun b => Cf b + Cf b + 1) (Finset.mem_range.2 (Nat.lt_succ_of_le hbp)))
  exact lt_of_le_of_lt (le_csSup hbddAbove ⟨a, hap, x, hx, rfl⟩) (hk0 k hk t ht)

include finiteE in
omit neZeroE [I.Boundaryless] in
private theorem ofRP_supOn_def
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (gInf : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      Real -> SmoothRiemannianMetric I P.M)
    (hsrc : SourceIsSigmaCompact Φ)
    (k : Nat) (K : Set P.M) (p : Nat) (t : Real) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) P.M := by
      change IsManifold I ∞ P.M; infer_instance
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
    (Foundations.SourceDomainMetricData.ofRestrictPullback (I := I) (Φ := Φ) (k := k)
        (hsrc k)
        (fun _ => sourceMetricRestriction (I := I) Φ R k) gInf).derivNormSupOn (I := I) K p t
      = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Foundations.sourceCompactSet (I := I) Φ k K) p
          (sourceMetric (I := I) Φ k t)
          (sourceMetricRestriction (I := I) Φ (k := k) (gInf t))
          (sourceMetricRestriction (I := I) Φ R k) := rfl

open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor in
include finiteE in
omit neZeroE [I.Boundaryless] in
theorem restrictPullback_derivNormSupOn_eq
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (k : Nat) (K : Set P.M) (p : Nat) (t : Real)
    (gIt : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (gInf : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      Real -> SmoothRiemannianMetric I P.M)
    (hmet : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      gInf t = gIt)
    (hKgrow : letI : TopologicalSpace P.M := P.topology; K ⊆ bf.grow k) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    (Foundations.SourceDomainMetricData.ofRestrictPullback (I := I) (Φ := Φ) (k := k)
        (hsrc k)
        (fun _ => sourceMetricRestriction (I := I) Φ R k) gInf).derivNormSupOn (I := I) K p t
      = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p
          (gSeqExt (I := I) Φ R bf hsrc k t) gIt R := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) <= ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k); infer_instance
  have hKsrc : K ⊆ Φ.source k := hKgrow.trans (bf.grow_subset k)
  obtain ⟨W, hWopen, hgrowW, hW1⟩ := bf.chi_one k
  let O : TopologicalSpace.Opens (Foundations.SourceDomain (I := I) Φ k) :=
    ⟨Subtype.val ⁻¹' W, hWopen.preimage continuous_subtype_val⟩
  let : ChartedSpace H ↥O :=
    TopologicalSpace.Opens.instChartedSpace (H := H) (M := Foundations.SourceDomain (I := I) Φ k) (s := O)
  let : IsManifold I ∞ ↥O := { O.instHasGroupoid (contDiffGroupoid ∞ I) with }
  let : SigmaCompactSpace ↥O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I O.isOpen)
  let : IsManifold I 1 ↥O :=
    IsManifold.of_le (I := I) (M := ↥O) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) <= ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥O := by
    change IsManifold I ∞ ↥O; infer_instance
  have hmTF : metricTensorField (I := I)
        ((sourceMetric (I := I) Φ k t).restrictOpen (I := I) O)
      = metricTensorField (I := I)
        ((sourceMetricRestriction (I := I) Φ (k := k)
          (gSeqExt (I := I) Φ R bf hsrc k t)).restrictOpen (I := I) O) := by
    refine DFunLike.ext _ _ (fun y => ?_)
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    have hyW : ((y : Foundations.SourceDomain (I := I) Φ k) : P.M) ∈ W := y.2
    have hysrc : ((y : Foundations.SourceDomain (I := I) Φ k) : P.M) ∈ Φ.source k :=
      (y : Foundations.SourceDomain (I := I) Φ k).2
    let vSource : Fin 2 → TangentSpace I (y : Foundations.SourceDomain (I := I) Φ k) := fun i => v i
    calc
      ((sourceMetric (I := I) Φ k t).restrictOpen (I := I) O).inner
          y (v 0) (v 1) =
        (sourceMetric (I := I) Φ k t).inner
          (y : Foundations.SourceDomain (I := I) Φ k) (vSource 0) (vSource 1) := by
            rw [SmoothRiemannianMetric.restrictOpen_inner]
      _ = (sourceMetricRestriction (I := I) Φ (k := k)
          (gSeqExt (I := I) Φ R bf hsrc k t)).inner
          (y : Foundations.SourceDomain (I := I) Φ k) (vSource 0) (vSource 1) := by
            rw [resSource_inner (I := I) Φ k]
            rw [gSeqExt_inner_of_mem (I := I) Φ R bf hsrc k t
              ((y : Foundations.SourceDomain (I := I) Φ k) : P.M) hysrc (vSource 0) (vSource 1)]
            rw [hW1 _ hyW]
            simp
      _ = ((sourceMetricRestriction (I := I) Φ (k := k)
          (gSeqExt (I := I) Φ R bf hsrc k t)).restrictOpen (I := I) O).inner
          y (v 0) (v 1) := by
            rw [SmoothRiemannianMetric.restrictOpen_inner]
  have hpt : forall z, z ∈ Foundations.sourceCompactSet (I := I) Φ k K -> forall a : Nat, a <= p ->
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (sourceMetric (I := I) Φ k t)
        (sourceMetricRestriction (I := I) Φ (k := k) gIt) (sourceMetricRestriction (I := I) Φ R k) z
      = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
        (sourceMetricRestriction (I := I) Φ (k := k) (gSeqExt (I := I) Φ R bf hsrc k t))
        (sourceMetricRestriction (I := I) Φ (k := k) gIt) (sourceMetricRestriction (I := I) Φ R k) z := by
    intro z hz a _ha
    have hzW : z ∈ O := hgrowW (hKgrow hz)
    calc DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (sourceMetric (I := I) Φ k t)
          (sourceMetricRestriction (I := I) Φ (k := k) gIt) (sourceMetricRestriction (I := I) Φ R k) z
        = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
            ((sourceMetric (I := I) Φ k t).restrictOpen (I := I) O)
            ((sourceMetricRestriction (I := I) Φ (k := k) gIt).restrictOpen (I := I) O)
            ((sourceMetricRestriction (I := I) Φ R k).restrictOpen (I := I) O)
            (⟨z, hzW⟩ : ↥O) :=
          (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) _ _ _ O a (⟨z, hzW⟩ : ↥O)).symm
      _ = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
            ((sourceMetricRestriction (I := I) Φ (k := k)
              (gSeqExt (I := I) Φ R bf hsrc k t)).restrictOpen (I := I) O)
            ((sourceMetricRestriction (I := I) Φ (k := k) gIt).restrictOpen (I := I) O)
            ((sourceMetricRestriction (I := I) Φ R k).restrictOpen (I := I) O)
            (⟨z, hzW⟩ : ↥O) :=
          DifferentialGeometry.Geometry.Metric.Convergence.derivNorm_congr_left (I := I) a _ _ _ _ (⟨z, hzW⟩ : ↥O) hmTF
      _ = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
            (sourceMetricRestriction (I := I) Φ (k := k) (gSeqExt (I := I) Φ R bf hsrc k t))
            (sourceMetricRestriction (I := I) Φ (k := k) gIt) (sourceMetricRestriction (I := I) Φ R k) z :=
          DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) _ _ _ O a (⟨z, hzW⟩ : ↥O)
  calc (Foundations.SourceDomainMetricData.ofRestrictPullback (I := I) (Φ := Φ) (k := k)
        (hsrc k)
        (fun _ => sourceMetricRestriction (I := I) Φ R k) gInf).derivNormSupOn (I := I) K p t
      = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Foundations.sourceCompactSet (I := I) Φ k K) p
          (sourceMetric (I := I) Φ k t)
          (sourceMetricRestriction (I := I) Φ (k := k) (gInf t))
          (sourceMetricRestriction (I := I) Φ R k) :=
        ofRP_supOn_def (I := I) Φ R gInf hsrc k K p t
    _ = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Foundations.sourceCompactSet (I := I) Φ k K) p
          (sourceMetric (I := I) Φ k t)
          (sourceMetricRestriction (I := I) Φ (k := k) gIt)
          (sourceMetricRestriction (I := I) Φ R k) := by rw [hmet]
    _ = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Foundations.sourceCompactSet (I := I) Φ k K) p
          (sourceMetricRestriction (I := I) Φ (k := k) (gSeqExt (I := I) Φ R bf hsrc k t))
          (sourceMetricRestriction (I := I) Φ (k := k) gIt)
          (sourceMetricRestriction (I := I) Φ R k) :=
        DifferentialGeometry.Geometry.Metric.Convergence.supOn_congr_left (I := I) (Foundations.sourceCompactSet (I := I) Φ k K) p _ _ _ _ hpt
    _ = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Subtype.val '' Foundations.sourceCompactSet (I := I) Φ k K) p
          (gSeqExt (I := I) Φ R bf hsrc k t) gIt R := by
        exact supOn_resSource_eq (I := I) Φ hsrc k
          (gSeqExt (I := I) Φ R bf hsrc k t) gIt R
          (Foundations.sourceCompactSet (I := I) Φ k K) p
    _ = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p
          (gSeqExt (I := I) Φ R bf hsrc k t) gIt R := by
        rw [sourceCompactSet_image_eq (I := I) Φ k hKsrc]

include finiteE in
omit neZeroE [I.Boundaryless] in
theorem restrictPullback_derivNormSupOn_tendsto_zero
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (β ψ : Real)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (gInf : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      Real -> SmoothRiemannianMetric I P.M)
    (hmetric : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall t : Real, t ∈ Set.Icc β ψ -> gInf t = co.gInf t) :
    forall K : Set P.M,
      forall _hK : (letI : TopologicalSpace P.M := P.topology; IsCompact K),
      forall p : Nat, forall ε : Real, 0 < ε ->
        exists k0 : Nat, forall k : Nat, k0 <= k ->
          forall t : Real, t ∈ Set.Icc β ψ ->
            (Foundations.SourceDomainMetricData.ofRestrictPullback (I := I) (Φ := Φ) (k := co.φ k)
                (hsrc (co.φ k))
                (fun _ => sourceMetricRestriction (I := I) Φ R (co.φ k)) gInf).derivNormSupOn (I := I) K p t
              < ε := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro K hK p ε hε
  obtain ⟨k0c, hk0c⟩ := co.convergence K hK p ε hε
  obtain ⟨k0g, hk0g⟩ := bf.grow_cover K hK
  refine ⟨max k0c k0g, fun k hk t ht => ?_⟩
  have hkg : K ⊆ bf.grow (co.φ k) :=
    hk0g (co.φ k) (le_trans (le_trans (le_max_right _ _) hk) (co.strictMono.id_le k))
  rw [restrictPullback_derivNormSupOn_eq (I := I) Φ R bf hsrc (co.φ k) K p t (co.gInf t) gInf
    (hmetric t ht) hkg]
  exact hk0c k (le_trans (le_max_left _ _) hk) t ht

include finiteE in
omit neZeroE [I.Boundaryless] in
theorem gInf_zero_eq
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (β ψ : Real)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (h0 : (0 : Real) ∈ Set.Icc β ψ)
    (g0 : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (hconv0 : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall (x : P.M) (v w : TangentSpace I x) (ε : Real), 0 < ε ->
        exists k0 : Nat, forall k : Nat, k0 <= k -> forall hx : x ∈ Φ.source k,
          |(letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k 0).inner ⟨x, hx⟩ v w)
            - g0.inner x v w| < ε) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    co.gInf 0 = g0 := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  refine DifferentialGeometry.Geometry.Metric.Convergence.metric_ext_inner (I := I) (co.gInf 0) g0 (fun x => ?_)
  refine ContinuousLinearMap.ext (fun v => ?_)
  refine ContinuousLinearMap.ext (fun w => ?_)
  have hRnn : forall u : TangentSpace I x, 0 <= R.inner x u u := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · exact (R.pos x u hu).le
  have hT1 : Tendsto
      (fun k => (gSeqExt (I := I) Φ R bf hsrc (co.φ k) 0).inner x v w)
      atTop (nhds ((co.gInf 0).inner x v w)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set n : Real := (Module.finrank Real (TangentSpace I x) : Real) with hn
    set Cx : Real := R.inner x (v + w) (v + w) + R.inner x v v + R.inner x w w with hCx
    have hn0 : 0 <= n := Nat.cast_nonneg _
    have hCx0 : 0 <= Cx := by
      have h1 := hRnn (v + w)
      have h2 := hRnn v
      have h3 := hRnn w
      rw [hCx]; linarith
    have hden : (0 : Real) < n * Cx + 1 := by positivity
    obtain ⟨k0, hk0⟩ := co.convergencePt {x} isCompact_singleton 0 (ε / (n * Cx + 1))
      (by positivity)
    refine ⟨k0, fun k hk => ?_⟩
    have hpt := hk0 k hk 0 h0 0 le_rfl x (Set.mem_singleton x)
    have hbound := DifferentialGeometry.Geometry.Metric.Convergence.metricInnerApply_diff_le (I := I)
      (gSeqExt (I := I) Φ R bf hsrc (co.φ k) 0) (co.gInf 0) R x v w
    rw [Real.dist_eq]
    have h1 : n * DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) 0
          (gSeqExt (I := I) Φ R bf hsrc (co.φ k) 0) (co.gInf 0) R x * Cx
        <= n * (ε / (n * Cx + 1)) * Cx :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpt.le hn0) hCx0
    have h2 : n * (ε / (n * Cx + 1)) * Cx < ε := by
      have hlt : n * Cx < n * Cx + 1 := by linarith
      have hεD : (0 : Real) < ε / (n * Cx + 1) := by positivity
      calc n * (ε / (n * Cx + 1)) * Cx
          = (n * Cx) * (ε / (n * Cx + 1)) := by ring
        _ < (n * Cx + 1) * (ε / (n * Cx + 1)) := mul_lt_mul_of_pos_right hlt hεD
        _ = ε := by
            rw [mul_comm]
            exact div_mul_cancel₀ ε hden.ne'
    exact lt_of_le_of_lt (le_trans hbound h1) h2
  have hT2 : Tendsto
      (fun k => (gSeqExt (I := I) Φ R bf hsrc (co.φ k) 0).inner x v w)
      atTop (nhds (g0.inner x v w)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k1, hk1⟩ := hconv0 x v w ε hε
    obtain ⟨k2, hk2⟩ := bf.grow_cover {x} isCompact_singleton
    refine ⟨max k1 k2, fun k hk => ?_⟩
    have hφk1 : k1 <= co.φ k :=
      le_trans (le_trans (le_max_left _ _) hk) (co.strictMono.id_le k)
    have hgrow : x ∈ bf.grow (co.φ k) :=
      hk2 (co.φ k) (le_trans (le_trans (le_max_right _ _) hk) (co.strictMono.id_le k))
        (Set.mem_singleton x)
    have hxsrc : x ∈ Φ.source (co.φ k) := bf.grow_subset (co.φ k) hgrow
    obtain ⟨W, hWopen, hgrowW, hW1⟩ := bf.chi_one (co.φ k)
    have hχ : bf.chi (co.φ k) x = 1 := hW1 x (hgrowW hgrow)
    let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ (co.φ k)) :=
      Foundations.sourceDomTop (I := I) Φ (co.φ k)
    let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ (co.φ k)) :=
      Foundations.sourceDomCharted (I := I) Φ (co.φ k)
    let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ (co.φ k)) :=
      Foundations.sourceDomSmooth (I := I) Φ (co.φ k)
    have heq : (gSeqExt (I := I) Φ R bf hsrc (co.φ k) 0).inner x v w
        = (sourceMetric (I := I) Φ (co.φ k) 0).inner ⟨x, hxsrc⟩ v w := by
      rw [gSeqExt_inner_of_mem (I := I) Φ R bf hsrc (co.φ k) 0 x hxsrc v w, hχ]
      simp
    rw [Real.dist_eq, heq]
    exact hk1 (co.φ k) hφk1 hxsrc
  exact tendsto_nhds_unique hT1 hT2

end ConvergenceField


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

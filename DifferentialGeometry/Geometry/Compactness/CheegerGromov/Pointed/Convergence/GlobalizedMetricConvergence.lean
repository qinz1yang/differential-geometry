module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactGlobalization

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

open _root_.Bundle
open DifferentialGeometry.Geometry.Metric.Convergence
open CanonicalMetricCompactness
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

local instance globalizedMetricLimitTopology : TopologicalSpace L.M := L.topology
local instance globalizedMetricLimitCharted : ChartedSpace H L.M := L.charted
local instance globalizedMetricLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance globalizedMetricLimitT2 : T2Space L.M := L.t2
local instance globalizedMetricLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance globalizedMetricApproxTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance globalizedMetricApproxCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance globalizedMetricApproxSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
local instance globalizedMetricApproxT2 (k : ℕ) : T2Space (X.obj k).M := (X.obj k).t2
local instance globalizedMetricApproxSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

local instance globalizedMetricSourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Phi k) := metricSourceDomainTopology Phi k
local instance globalizedMetricSourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Phi k) := metricSourceDomainChartedSpace Phi k
local instance globalizedMetricSourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) := metric_source_domain_smooth Phi k
local instance globalizedMetricSourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Phi k) := metric_source_domain_t2 Phi k
local instance globalizedMetricSourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) :=
  metric_source_domain_sigma_compact Phi k (PointedRiemannianConvergenceMaps.isSigmaCompact_source Phi k)

local instance globalizedMetricTargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Phi k) := metricTargetDomainTopology Phi k
local instance globalizedMetricTargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Phi k) := metricTargetDomainChartedSpace Phi k
local instance globalizedMetricTargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Phi k) := metric_target_domain_smooth Phi k
local instance globalizedMetricTargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Phi k) := metric_target_domain_t2 Phi k

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem canonicalSource_pullback_eq_global_restrict (k : ℕ)
    (e : Diffeomorph I I L.M (X.obj (subseq k)).M (∞ : WithTop ℕ∞))
    (he : ∀ x : L.M, e x = Phi.map k x) :
    (canonicalSourceData Phi k).pullbackMetric =
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (X.obj (subseq k)).metric e).restrictOpen
        (I := I) (metricSourceOpenSubset Phi k) := by
  change DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
      ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
      (metricSourceTargetDiffeomorph Phi k) =
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (X.obj (subseq k)).metric e).restrictOpen
      (I := I) (metricSourceOpenSubset Phi k)
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hL :
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
        ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
        (metricSourceTargetDiffeomorph Phi k)).inner x v w =
      (X.obj (subseq k)).metric.inner (Phi.map k (x : L.M))
        (mfderiv I I (Phi.map k) (x : L.M) v)
        (mfderiv I I (Phi.map k) (x : L.M) w) := by
    have hpull := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner
      ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
      (metricSourceTargetDiffeomorph Phi k) x v w
    have hrestrict := SmoothRiemannianMetric.restrictOpen_inner
      (X.obj (subseq k)).metric (metricTargetOpenSubset Phi k)
      (metricSourceTargetDiffeomorph Phi k x)
      (mfderiv I I (metricSourceTargetDiffeomorph Phi k) x v)
      (mfderiv I I (metricSourceTargetDiffeomorph Phi k) x w)
    exact (hpull.trans hrestrict).trans (congrArg₂
      (fun V Z : E => (X.obj (subseq k)).metric.inner (Phi.map k (x : L.M)) V Z)
      (metric_source_target_diffeomorph_mfderiv Phi k x v)
      (metric_source_target_diffeomorph_mfderiv Phi k x w))
  have hR :
      ((DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (X.obj (subseq k)).metric e).restrictOpen
        (I := I) (metricSourceOpenSubset Phi k)).inner x v w =
      (X.obj (subseq k)).metric.inner (Phi.map k (x : L.M))
        (mfderiv I I (Phi.map k) (x : L.M) v)
        (mfderiv I I (Phi.map k) (x : L.M) w) := by
    have hrestrict := SmoothRiemannianMetric.restrictOpen_inner
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (X.obj (subseq k)).metric e)
      (metricSourceOpenSubset Phi k) x v w
    have hpull := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner
      (I := I) (X.obj (subseq k)).metric e (x : L.M) v w
    have hef : (e : L.M → (X.obj (subseq k)).M) = Phi.map k := funext he
    have hmap : (X.obj (subseq k)).metric.inner (e (x : L.M))
        (mfderiv I I e (x : L.M) v) (mfderiv I I e (x : L.M) w) =
        (X.obj (subseq k)).metric.inner (Phi.map k (x : L.M))
          (mfderiv I I (Phi.map k) (x : L.M) v)
          (mfderiv I I (Phi.map k) (x : L.M) w) := by
      rw [hef]
    exact hrestrict.trans (hpull.trans hmap)
  exact hL.trans hR.symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] in
private theorem globalizedMetric_sourceCompact_image (k : ℕ) (K : Set L.M)
    (hKsource : K ⊆ Phi.source k) :
    (Subtype.val : MetricSourceDomain (I := I) Phi k → L.M) ''
      metricSourceCompactSet (I := I) Phi k K = K := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hKsource hx⟩, hx, rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem canonicalSource_sup_eq_global_pullback (k : ℕ)
    (e : Diffeomorph I I L.M (X.obj (subseq k)).M (∞ : WithTop ℕ∞))
    (he : ∀ x : L.M, e x = Phi.map k x)
    (K : Set L.M) (p : ℕ) (hKsource : K ⊆ Phi.source k) :
    (canonicalSourceData Phi k).derivNormSupOn (I := I) K p =
      metricDerivNormSupOn (I := I) K p
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (X.obj (subseq k)).metric e)
        L.metric L.metric := by
  change metricDerivNormSupOn (I := I) (metricSourceCompactSet (I := I) Phi k K) p
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
        ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
        (metricSourceTargetDiffeomorph Phi k))
      (L.metric.restrictOpen (I := I) (metricSourceOpenSubset Phi k))
      (L.metric.restrictOpen (I := I) (metricSourceOpenSubset Phi k)) = _
  have hpb : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
      ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
      (metricSourceTargetDiffeomorph Phi k) =
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (X.obj (subseq k)).metric e).restrictOpen
        (I := I) (metricSourceOpenSubset Phi k) :=
    canonicalSource_pullback_eq_global_restrict Phi k e he
  rw [hpb,
    DerivativeNorm.Restriction.metricDerivNormSupOn_restrictOpen,
    globalizedMetric_sourceCompact_image Phi k K hKsource]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem compactLimit_global_pullback_metric_convergence
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k : ℕ, C.domain k = canonicalSourceData Phi k)
    (hcompact : CompactSpace L.M)
    (hconnected : ∀ k : ℕ, ConnectedSpace (X.obj (subseq k)).M) :
    ∃ k0 : ℕ,
      ∃ e : ∀ k : ℕ,
        Diffeomorph I I L.M (X.obj (subseq (k0 + k))).M (∞ : WithTop ℕ∞),
        (∀ k : ℕ, Phi.source (k0 + k) = Set.univ ∧
          Phi.target (k0 + k) = Set.univ ∧
          (∀ x : L.M, e k x = Phi.map (k0 + k) x) ∧
          (∀ y, (e k).symm y = (Phi.partialDiffeomorph (k0 + k)).symm y) ∧
          e k L.basepoint = (X.obj (subseq (k0 + k))).basepoint ∧
          CompactSpace (X.obj (subseq (k0 + k))).M) ∧
        MetricCInfConvergenceOnCompacts (I := I)
          (fun k => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
            (X.obj (subseq (k0 + k))).metric (e k)) L.metric L.metric := by
  classical
  obtain ⟨k0, hk0⟩ := compactLimit_eventually_globalizes Phi hcompact hconnected
  have hglobal (k : ℕ) := hk0 (k0 + k) (Nat.le_add_right k0 k)
  let e (k : ℕ) := Classical.choose (hglobal k).2.2
  have he (k : ℕ) := Classical.choose_spec (hglobal k).2.2
  refine ⟨k0, e, ?_, ?_⟩
  · intro k
    exact ⟨(hglobal k).1, (hglobal k).2.1, he k⟩
  · intro K hK p eps heps
    obtain ⟨k1, hk1⟩ := C.converges K hK p eps heps
    refine ⟨k1, fun k hk => ?_⟩
    have hc := hk1 (k0 + k) (Nat.le_trans hk (Nat.le_add_left k k0))
    have hnorm := congrArg (fun D => D.derivNormSupOn (I := I) K p)
      (hcanonical (k0 + k))
    exact lt_of_eq_of_lt
      ((canonicalSource_sup_eq_global_pullback Phi (k0 + k) (e k) (he k).1 K p hc.1).symm.trans
        hnorm.symm) hc.2

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

end

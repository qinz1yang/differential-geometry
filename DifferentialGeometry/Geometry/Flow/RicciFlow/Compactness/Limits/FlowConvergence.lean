module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.SmoothCheegerGromovLimit

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits


open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

def pointedCGHMapsOfAtZero
    (X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I))
    (L : Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D)
    (subseq : Nat -> Nat)
    (rmaps : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atZero (I := I))
      (L.atTime (I := I) 0) subseq) :
    Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq where
  partialDiffeomorph := rmaps.partialDiffeomorph
  source_exhausts := rmaps.source_exhausts
  base_mem := rmaps.base_mem
  basepoint_map := rmaps.basepoint_map

def pointedCGHMapsOfManifold
    (X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I))
    (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (subseq : Nat -> Nat)
    (rmaps : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atZero (I := I)) P subseq) :
    Foundations.PointedCGHMaps (I := I) X P subseq where
  partialDiffeomorph := rmaps.partialDiffeomorph
  source_exhausts := rmaps.source_exhausts
  base_mem := rmaps.base_mem
  basepoint_map := rmaps.basepoint_map

def cghMapsOf
    (X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I))
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (L : Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D)
    (hL0 : L.atTime (I := I) 0 = mc.limit) :
    Foundations.PointedCGHMaps (I := I) X (L.atTime 0) mc.subseq :=
  pointedCGHMapsOfAtZero (I := I) X L mc.subseq (hL0.symm ▸ mc.maps)

structure SmoothFlowLimitAlongMetricSubsequence
    (X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I))
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I))) where
  L : Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D
  atTime_zero : L.atTime (I := I) 0 = mc.limit
  maps : Foundations.PointedCGHMaps (I := I) X (L.atTime 0) mc.subseq
  metric : Foundations.MetricPullbackTendsto (I := I) maps
  scalar : Foundations.ScalarPullbackTendsto (I := I) maps
  ricci : Foundations.RicciPullbackTendsto (I := I) maps
  ricciNorm : Foundations.RicNormPullback (I := I) maps
  source_sigmaCompact : forall k : Nat,
    letI : TopologicalSpace (L.atTime 0).M := L.topology
    IsSigmaCompact (maps.source k)
  target_sigmaCompact : forall k : Nat,
    letI : TopologicalSpace (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).topology
    IsSigmaCompact (maps.target k)
  refMetric : forall k : Nat,
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) maps k) := Foundations.sourceDomTop (I := I) maps k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) maps k) := Foundations.sourceDomCharted (I := I) maps k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) maps k) := Foundations.sourceDomSmooth (I := I) maps k
    Real -> SmoothRiemannianMetric I (Foundations.SourceDomain (I := I) maps k)
  convergence : forall K : Set (L.atTime 0).M,
    forall _hK : letI : TopologicalSpace (L.atTime 0).M := L.topology; IsCompact K,
    forall p : Nat,
    forall a b : Real, Set.Icc a b ⊆ X.D.carrier ->
      forall ε : Real, 0 < ε ->
        exists k0 : Nat, forall k : Nat, k0 <= k ->
          forall t : Real, t ∈ Set.Icc a b ->
            ((Foundations.SourceDomainMetricData.ofRestrictPullback (I := I)
              (Φ := maps) (k := k) (source_sigmaCompact k)
              (refMetric k) (letI : TopologicalSpace L.M := L.topology; letI : ChartedSpace H L.M :=
                                                                          L.charted; letI : IsManifold I ∞ L.M := L.smooth; letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) L.M := (by change IsManifold I ∞ L.M; infer_instance); letI : SigmaCompactSpace L.M := L.sigmaCompact; letI : T2Space L.M := L.t2; L.S.metric)).derivNormSupOn (I := I) K p t) < ε

namespace SmoothFlowLimitAlongMetricSubsequence

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hasSmoothCheegerGromovLimit
    (X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I))
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (d : SmoothFlowLimitAlongMetricSubsequence (I := I) X mc) :
    HasSmoothCheegerGromovLimit (I := I) X :=
  ⟨d.L, mc.subseq, mc.strictMono,
    ⟨Foundations.SmoothCGHConverges.ofRestrictPullback (I := I)
      d.maps d.metric d.scalar d.ricci d.ricciNorm d.source_sigmaCompact d.refMetric
      (letI : TopologicalSpace d.L.M := d.L.topology
       letI : ChartedSpace H d.L.M := d.L.charted
       letI : IsManifold I ∞ d.L.M := d.L.smooth
       letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) d.L.M := by
         change IsManifold I ∞ d.L.M
         infer_instance
       letI : SigmaCompactSpace d.L.M := d.L.sigmaCompact
       letI : T2Space d.L.M := d.L.t2
       d.L.S.metric) d.convergence⟩⟩

end SmoothFlowLimitAlongMetricSubsequence

structure SmoothFlowLimitSubsequence
    (X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I))
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I))) where
  φ : Nat -> Nat
  strictMono : StrictMono φ
  limit : SmoothFlowLimitAlongMetricSubsequence (I := I) X (mc.compSubseq φ strictMono)

namespace SmoothFlowLimitSubsequence

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hasSmoothCheegerGromovLimit
    {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I))}
    (d : SmoothFlowLimitSubsequence (I := I) X mc) :
    HasSmoothCheegerGromovLimit (I := I) X :=
  SmoothFlowLimitAlongMetricSubsequence.hasSmoothCheegerGromovLimit
    (I := I) X (mc.compSubseq d.φ d.strictMono) d.limit

end SmoothFlowLimitSubsequence


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

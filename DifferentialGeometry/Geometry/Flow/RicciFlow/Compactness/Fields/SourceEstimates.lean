module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MetricExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.Pullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.Restriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.WindowPullback
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.AllPoints

public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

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

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section ConvergenceField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {X : Foundations.PointedFlowSeq (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
variable {subseq : Nat -> Nat}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)

noncomputable def targetReferenceMetricPullback
    (gRefT : forall k : Nat,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
      SmoothRiemannianMetric I ((X.term (subseq k)).M))
    (k : Nat) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    SmoothRiemannianMetric I (Foundations.SourceDomain (I := I) Φ k) := by
  letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
  letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
  letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
  letI : SigmaCompactSpace (X.term (subseq k)).M := (X.term (subseq k)).sigmaCompact
  letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  letI : T2Space ↥(Foundations.targetOpen (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  letI : TopologicalSpace (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomTop (I := I) Φ k
  letI : ChartedSpace H (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomCharted (I := I) Φ k
  letI : IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomSmooth (I := I) Φ k
  letI : T2Space (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
    ((gRefT k).restrictOpen (I := I) (Foundations.targetOpen (I := I) Φ k))
    (Foundations.sourceTargetDiff (I := I) Φ k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem sourceEquivOn
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real)
    (gRefT : forall k : Nat,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
      SmoothRiemannianMetric I ((X.term (subseq k)).M))
    (B : Real -> Real) (Crel : Real)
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
    (k : Nat) (t : Real) (ht : t ∈ Set.Icc β ψ) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
      (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k))
      (sourceMetricRestriction (I := I) Φ R k)
      (sourceMetric (I := I) Φ k t) (Crel * B t) := by
  let : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
  let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  let : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
  let : SigmaCompactSpace (X.term (subseq k)).M := (X.term (subseq k)).sigmaCompact
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : SigmaCompactSpace ↥(Foundations.targetOpen (I := I) Φ k) := Foundations.targetDomSigmaOf (I := I) Φ k (htgt k)
  let : T2Space ↥(Foundations.targetOpen (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  let : TopologicalSpace (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomCharted (I := I) Φ k
  let : IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomSigmaOf (I := I) Φ k (htgt k)
  let : T2Space (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  have h1 := DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOnWindow_restrictOpen (I := I)
    (K := Φ.target k) (β := β) (ψ := ψ) (gRef := gRefT k)
    (gSeq := fun _ t => (X.term (subseq k)).S.metric t) (B := B)
    (hequivT k) (Foundations.targetOpen (I := I) Φ k)
    (V := (Set.univ : Set ↥(Foundations.targetOpen (I := I) Φ k)))
    (fun x _ => x.2)
  have h2 := DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOnWindow_pullback (I := I)
    (K := (Set.univ : Set ↥(Foundations.targetOpen (I := I) Φ k)))
    (β := β) (ψ := ψ)
    (gRef := (gRefT k).restrictOpen (I := I) (Foundations.targetOpen (I := I) Φ k))
    (gSeq := fun _ t =>
      ((X.term (subseq k)).S.metric t).restrictOpen (I := I) (Foundations.targetOpen (I := I) Φ k))
    (B := B) h1 (Foundations.sourceTargetDiff (I := I) Φ k)
    (V := (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k)))
    (fun _ _ => Set.mem_univ _)
  have h2t := h2 0 t ht
  exact (hrel k).trans h2t

omit [NeZero (Module.finrank ℝ E)] in
theorem sourceShi
    (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real) (N : Nat) (KShi : Real)
    (hShiT : forall k : Nat,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
      letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
      letI : SigmaCompactSpace (X.term (subseq k)).M := (X.term (subseq k)).sigmaCompact
      Bounds.Ricci.MovingShiBoundOn (I := I) (Φ.target k) β ψ
        (fun _ t => (X.term (subseq k)).S.metric t) N KShi)
    (k : Nat) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
    Bounds.Ricci.MovingShiBoundOn (I := I) (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k)) β ψ
      (fun _ t => sourceMetric (I := I) Φ k t) N KShi := by
  let : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
  let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  let : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
  let : SigmaCompactSpace (X.term (subseq k)).M := (X.term (subseq k)).sigmaCompact
  let : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) <= ∞)
  let : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) <= ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) <= ∞)
  let : IsManifold I 2 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) <= ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace ↥(Foundations.targetOpen (I := I) Φ k) := Foundations.targetDomSigmaOf (I := I) Φ k (htgt k)
  let : T2Space ↥(Foundations.targetOpen (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  let : IsManifold I 1 ↥(Foundations.targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(Foundations.targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) <= ∞)
  let : IsManifold I 2 ↥(Foundations.targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(Foundations.targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) <= ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(Foundations.targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(Foundations.targetOpen (I := I) Φ k)
    infer_instance
  let : TopologicalSpace (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomCharted (I := I) Φ k
  let : IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomSigmaOf (I := I) Φ k (htgt k)
  let : T2Space (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  have h1 := Shi.movingShiBoundOn_restrictOpen (I := I)
    (gSeq := fun _ t => (X.term (subseq k)).S.metric t)
    (Foundations.targetOpen (I := I) Φ k) (Φ.target k) β ψ N KShi
    (Set.univ : Set ↥(Foundations.targetOpen (I := I) Φ k))
    (fun x _ => x.2) (hShiT k)
  have h2 := Shi.movingShiBoundOn_pullback (I := I)
    (gSeq := fun _ t =>
      ((X.term (subseq k)).S.metric t).restrictOpen (I := I) (Foundations.targetOpen (I := I) Φ k))
    (Foundations.sourceTargetDiff (I := I) Φ k)
    (Set.univ : Set (Foundations.TargetDomain (I := I) Φ k)) β ψ N KShi
    (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k))
    (fun _ _ => Set.mem_univ _) h1
  exact h2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hbound_of_equiv
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real)
    (gRefT : forall k : Nat,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      letI : IsManifold I ∞ (X.term (subseq k)).M := (X.term (subseq k)).smooth
      SmoothRiemannianMetric I ((X.term (subseq k)).M))
    (B : Real -> Real) (Crel Bmax : Real)
    (hBmax : forall t : Real, t ∈ Set.Icc β ψ -> B t <= Bmax)
    (hCrel1 : 1 <= Crel)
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
        (targetReferenceMetricPullback (I := I) Φ gRefT k) Crel) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
      forall (y : Foundations.SourceDomain (I := I) Φ k)
        (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k;
          letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k;
          TangentSpace I y),
        (Crel * Bmax)⁻¹ * (sourceMetricRestriction (I := I) Φ R k).inner y v v <=
          letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
          letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
          letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
          (sourceMetric (I := I) Φ k t).inner y v v := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro k t ht y v
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  have hEq := sourceEquivOn (I := I) Φ R hsrc htgt β ψ gRefT B Crel hequivT hrel k t ht
  have hBt1 : (1 : Real) <= B t := (hequivT k 0 t ht).1
  have hlow := (hEq.2 y (Set.mem_univ y) v).1
  have hRnn : 0 <= (sourceMetricRestriction (I := I) Φ R k).inner y v v := by
    by_cases hv : v = 0
    · subst hv; simp
    · exact ((sourceMetricRestriction (I := I) Φ R k).pos y v hv).le
  have hmono : (Crel * Bmax)⁻¹ * (sourceMetricRestriction (I := I) Φ R k).inner y v v
      <= (Crel * B t)⁻¹ * (sourceMetricRestriction (I := I) Φ R k).inner y v v := by
    have h1 : (0 : Real) < Crel * B t := by nlinarith
    have h2 : Crel * B t <= Crel * Bmax :=
      mul_le_mul_of_nonneg_left (hBmax t ht) (le_trans zero_le_one hCrel1)
    have hinv : (Crel * Bmax)⁻¹ <= (Crel * B t)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le h1 h2
    exact mul_le_mul_of_nonneg_right hinv hRnn
  exact le_trans hmono hlow

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem conv0_of_cp
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (hsrc : SourceIsSigmaCompact Φ)
    (g0 : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (hcp : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall K : Set P.M, IsCompact K -> forall ε : Real, 0 < ε ->
        exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ Φ.source k /\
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
    letI : TopologicalSpace P.M := P.topology;
    letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
    letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
    forall (x : P.M) (v w : TangentSpace I x) (ε : Real), 0 < ε ->
      exists k0 : Nat, forall k : Nat, k0 <= k -> forall hx : x ∈ Φ.source k,
        |(letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
          letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
          letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
          (sourceMetric (I := I) Φ k 0).inner ⟨x, hx⟩ v w)
          - g0.inner x v w| < ε := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro x v w ε hε
  have hRnn : forall u : TangentSpace I x, 0 <= R.inner x u u := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · exact (R.pos x u hu).le
  set n : Real := (Module.finrank Real E : Real) with hn
  set Cx : Real := R.inner x (v + w) (v + w) + R.inner x v v + R.inner x w w with hCx
  have hn0 : 0 <= n := by rw [hn]; exact Nat.cast_nonneg _
  have hCx0 : 0 <= Cx := by
    have h1 := hRnn (v + w)
    have h2 := hRnn v
    have h3 := hRnn w
    rw [hCx]; linarith
  have hden : (0 : Real) < n * Cx + 1 := by positivity
  obtain ⟨k0, hk0⟩ := hcp {x} isCompact_singleton (ε / (n * Cx + 1)) (by positivity)
  refine ⟨k0, fun k hk hx => ?_⟩
  obtain ⟨-, hsup⟩ := hk0 k hk
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) <= ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
    infer_instance
  let y : Foundations.SourceDomain (I := I) Φ k := ⟨x, hx⟩
  let vSource : TangentSpace I y :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
      (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
  let wSource : TangentSpace I y :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
      (tangentSpaceModelContinuousLinearEquiv (I := I) x w)
  have hsing : Foundations.sourceCompactSet (I := I) Φ k ({x} : Set P.M)
      = ({y} : Set (Foundations.SourceDomain (I := I) Φ k)) := by
    ext z
    constructor
    · intro hz
      have hzx : (z : P.M) = x := hz
      exact Subtype.ext hzx
    · intro hz
      have hzx : z = y := hz
      change (z : P.M) ∈ ({x} : Set P.M)
      rw [hzx]
      rfl
  rw [hsing] at hsup
  have hpt := DifferentialGeometry.Geometry.Metric.Convergence.Window.derivNorm_le_sup_sing (I := I) 0
    (sourceMetric (I := I) Φ k 0)
    (sourceMetricRestriction (I := I) Φ (k := k) g0)
    (sourceMetricRestriction (I := I) Φ R k)
    y 0 le_rfl
  have hlt : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) 0
      (sourceMetric (I := I) Φ k 0)
      (sourceMetricRestriction (I := I) Φ (k := k) g0)
      (sourceMetricRestriction (I := I) Φ R k)
      y < ε / (n * Cx + 1) :=
    lt_of_le_of_lt hpt hsup
  have hbound := DifferentialGeometry.Geometry.Metric.Convergence.metricInnerApply_diff_le (I := I)
    (sourceMetric (I := I) Φ k 0)
    (sourceMetricRestriction (I := I) Φ (k := k) g0)
    (sourceMetricRestriction (I := I) Φ R k)
    y vSource wSource
  have hres0 : (sourceMetricRestriction (I := I) Φ (k := k) g0).inner y vSource wSource =
      g0.inner x v w := by rfl
  have hrefsum : (sourceMetricRestriction (I := I) Φ R k).inner
        y (vSource + wSource) (vSource + wSource)
      + (sourceMetricRestriction (I := I) Φ R k).inner y vSource vSource
      + (sourceMetricRestriction (I := I) Φ R k).inner y wSource wSource = Cx := by rfl
  have hnfin : (Module.finrank Real
      (TangentSpace I y) : Real) = n := by
    rw [hn]
    norm_cast
  rw [hres0, hrefsum, hnfin] at hbound
  have h1 : n * DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) 0
        (sourceMetric (I := I) Φ k 0)
        (sourceMetricRestriction (I := I) Φ (k := k) g0)
        (sourceMetricRestriction (I := I) Φ R k)
        y * Cx
      <= n * (ε / (n * Cx + 1)) * Cx := by
    have hd0 : 0 <= DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) 0
        (sourceMetric (I := I) Φ k 0)
        (sourceMetricRestriction (I := I) Φ (k := k) g0)
        (sourceMetricRestriction (I := I) Φ R k)
        y := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt.le hn0) hCx0
  have h2 : n * (ε / (n * Cx + 1)) * Cx < ε := by
    have hlt2 : n * Cx < n * Cx + 1 := by linarith
    have hεD : (0 : Real) < ε / (n * Cx + 1) := by positivity
    calc n * (ε / (n * Cx + 1)) * Cx
        = (n * Cx) * (ε / (n * Cx + 1)) := by ring
      _ < (n * Cx + 1) * (ε / (n * Cx + 1)) := mul_lt_mul_of_pos_right hlt2 hεD
      _ = ε := by
          rw [mul_comm]
          exact div_mul_cancel₀ ε hden.ne'
  exact lt_of_le_of_lt (le_trans hbound h1) h2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem lipTail_of_source
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (β ψ : Real)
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
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    forall p : Nat, exists Lt : Real, 0 <= Lt /\
      forall (k : Nat) (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
        forall a : Nat, a <= p -> forall z : P.M, z ∈ bf.grow k ->
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc k s)
            (gSeqExt (I := I) Φ R bf hsrc k t) R z <= Lt * |s - t| := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro p
  obtain ⟨Lt, hLt0, hLt⟩ := hlipG p
  refine ⟨Lt, hLt0, fun k s t hs ht a ha z hzgrow => ?_⟩
  have hzsrc : z ∈ Φ.source k := bf.grow_subset k hzgrow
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
  let : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  set y : Foundations.SourceDomain (I := I) Φ k := ⟨z, hzsrc⟩ with hydef
  obtain ⟨W, hWopen, hgrowW, hW1⟩ := bf.chi_one k
  set O : TopologicalSpace.Opens (Foundations.SourceDomain (I := I) Φ k) :=
    ⟨Subtype.val ⁻¹' W, hWopen.preimage continuous_subtype_val⟩ with hOdef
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
  have hyO : y ∈ O := hgrowW hzgrow
  have hdiffO : MetricCompatibility.Tensor.metricTensorField (I := I)
        (((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I)
          (Foundations.sourceOpen (I := I) Φ k)).restrictOpen (I := I) O)
      - MetricCompatibility.Tensor.metricTensorField (I := I)
        (((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
          (Foundations.sourceOpen (I := I) Φ k)).restrictOpen (I := I) O)
      = MetricCompatibility.Tensor.metricTensorField (I := I)
          ((sourceMetric (I := I) Φ k s).restrictOpen (I := I) O)
        - MetricCompatibility.Tensor.metricTensorField (I := I)
          ((sourceMetric (I := I) Φ k t).restrictOpen (I := I) O) := by
    refine DFunLike.ext _ _ (fun w => ?_)
    refine ContinuousMultilinearMap.ext (fun vs => ?_)
    have hwW : (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) ∈ W := w.2
    have hwsrc : (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) ∈ Φ.source k :=
      (w : Foundations.SourceDomain (I := I) Φ k).2
    change (MetricCompatibility.Tensor.metricTensorField (I := I)
          (((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I)
            (Foundations.sourceOpen (I := I) Φ k)).restrictOpen (I := I) O) w
        - MetricCompatibility.Tensor.metricTensorField (I := I)
          (((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
            (Foundations.sourceOpen (I := I) Φ k)).restrictOpen (I := I) O) w) vs
      = (MetricCompatibility.Tensor.metricTensorField (I := I)
            ((sourceMetric (I := I) Φ k s).restrictOpen (I := I) O) w
        - MetricCompatibility.Tensor.metricTensorField (I := I)
            ((sourceMetric (I := I) Φ k t).restrictOpen (I := I) O) w) vs
    rw [sub_apply, sub_apply]
    change
      (gSeqExt (I := I) Φ R bf hsrc k s).inner
          (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) (vs 0) (vs 1)
        - (gSeqExt (I := I) Φ R bf hsrc k t).inner
          (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) (vs 0) (vs 1)
        = (sourceMetric (I := I) Φ k s).inner
            (w : Foundations.SourceDomain (I := I) Φ k) (vs 0) (vs 1)
          - (sourceMetric (I := I) Φ k t).inner
            (w : Foundations.SourceDomain (I := I) Φ k) (vs 0) (vs 1)
    rw [gSeqExt_inner_of_mem (I := I) Φ R bf hsrc k s
        (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) hwsrc (vs 0) (vs 1),
      gSeqExt_inner_of_mem (I := I) Φ R bf hsrc k t
        (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) hwsrc (vs 0) (vs 1),
      hW1 _ hwW]
    simp
  calc DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc k s)
        (gSeqExt (I := I) Φ R bf hsrc k t) R z
      = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
          ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I)
            (Foundations.sourceOpen (I := I) Φ k))
          ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
            (Foundations.sourceOpen (I := I) Φ k))
          (sourceMetricRestriction (I := I) Φ R k) y :=
        (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) _ _ _ (Foundations.sourceOpen (I := I) Φ k) a y).symm
    _ = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
          (((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I)
            (Foundations.sourceOpen (I := I) Φ k)).restrictOpen (I := I) O)
          (((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
            (Foundations.sourceOpen (I := I) Φ k)).restrictOpen (I := I) O)
          ((sourceMetricRestriction (I := I) Φ R k).restrictOpen (I := I) O)
          (⟨y, hyO⟩ : ↥O) :=
        (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) _ _ _ O a (⟨y, hyO⟩ : ↥O)).symm
    _ = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
          ((sourceMetric (I := I) Φ k s).restrictOpen (I := I) O)
          ((sourceMetric (I := I) Φ k t).restrictOpen (I := I) O)
          ((sourceMetricRestriction (I := I) Φ R k).restrictOpen (I := I) O)
          (⟨y, hyO⟩ : ↥O) :=
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_congr_difference (I := I) a _ _ _ _ _ (⟨y, hyO⟩ : ↥O) hdiffO
    _ = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (sourceMetric (I := I) Φ k s)
          (sourceMetric (I := I) Φ k t)
          (sourceMetricRestriction (I := I) Φ R k) y :=
        DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) _ _ _ O a (⟨y, hyO⟩ : ↥O)
    _ <= Lt * |s - t| := hLt k s t hs ht a ha y hzgrow

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem covTail_of_bounds
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (β ψ : Real)
    (hcovSource : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall q : Nat, exists C : Real, 0 <= C /\
        forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
          forall y : Foundations.SourceDomain (I := I) Φ k, (y : P.M) ∈ bf.grow k ->
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
            letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
            letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (sourceMetric (I := I) Φ k t)
              (sourceMetricRestriction (I := I) Φ R k) y <= C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    forall q : Nat, exists C : Real, forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
      forall z : P.M, z ∈ bf.grow k ->
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
          (gSeqExt (I := I) Φ R bf hsrc k t) R z <= C := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro q
  obtain ⟨C, _hC0, hC⟩ := hcovSource q
  refine ⟨C, fun k t ht z hzgrow => ?_⟩
  have hzsrc : z ∈ Φ.source k := bf.grow_subset k hzgrow
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
    Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) :=
    Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  set y : Foundations.SourceDomain (I := I) Φ k := ⟨z, hzsrc⟩ with hydef
  obtain ⟨W, hWopen, hgrowW, hW1⟩ := bf.chi_one k
  set O : TopologicalSpace.Opens (Foundations.SourceDomain (I := I) Φ k) :=
    ⟨Subtype.val ⁻¹' W, hWopen.preimage continuous_subtype_val⟩ with hOdef
  let : ChartedSpace H ↥O :=
    TopologicalSpace.Opens.instChartedSpace (H := H) (M := Foundations.SourceDomain (I := I) Φ k) (s := O)
  let : IsManifold I ∞ ↥O := { O.instHasGroupoid (contDiffGroupoid ∞ I) with }
  let : SigmaCompactSpace ↥O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I O.isOpen)
  let : T2Space ↥O := inferInstance
  have hyO : y ∈ O := hgrowW hzgrow
  have hfieldO : MetricCompatibility.Tensor.metricTensorField (I := I)
        (((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
          (Foundations.sourceOpen (I := I) Φ k)).restrictOpen (I := I) O) =
      MetricCompatibility.Tensor.metricTensorField (I := I)
        ((sourceMetric (I := I) Φ k t).restrictOpen (I := I) O) := by
    refine DFunLike.ext _ _ (fun w => ?_)
    refine ContinuousMultilinearMap.ext (fun vs => ?_)
    have hwW : (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) ∈ W := w.2
    have hwsrc : (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) ∈ Φ.source k :=
      (w : Foundations.SourceDomain (I := I) Φ k).2
    change
      (gSeqExt (I := I) Φ R bf hsrc k t).inner
          (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) (vs 0) (vs 1) =
        (sourceMetric (I := I) Φ k t).inner
          (w : Foundations.SourceDomain (I := I) Φ k) (vs 0) (vs 1)
    rw [gSeqExt_inner_of_mem (I := I) Φ R bf hsrc k t
      (((w : Foundations.SourceDomain (I := I) Φ k)) : P.M) hwsrc (vs 0) (vs 1), hW1 _ hwW]
    simp
  calc
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
        (gSeqExt (I := I) Φ R bf hsrc k t) R z =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
        ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
          (Foundations.sourceOpen (I := I) Φ k))
        (sourceMetricRestriction (I := I) Φ R k) y :=
      (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.covNorm_restrictOpen (I := I) _ _ (Foundations.sourceOpen (I := I) Φ k) q y).symm
    _ = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
        (((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
          (Foundations.sourceOpen (I := I) Φ k)).restrictOpen (I := I) O)
        ((sourceMetricRestriction (I := I) Φ R k).restrictOpen (I := I) O)
        (⟨y, hyO⟩ : ↥O) :=
      (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.covNorm_restrictOpen (I := I) _ _ O q (⟨y, hyO⟩ : ↥O)).symm
    _ = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
        ((sourceMetric (I := I) Φ k t).restrictOpen (I := I) O)
        ((sourceMetricRestriction (I := I) Φ R k).restrictOpen (I := I) O)
        (⟨y, hyO⟩ : ↥O) := by
      unfold DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm
      rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField, hfieldO]
    _ = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
        (sourceMetric (I := I) Φ k t)
        (sourceMetricRestriction (I := I) Φ R k) y :=
      DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.covNorm_restrictOpen (I := I) _ _ O q (⟨y, hyO⟩ : ↥O)
    _ <= C := hC k t ht y hzgrow

omit [NeZero (Module.finrank ℝ E)] in
theorem lipschitz_source_of_solution
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real) (hβψ : β <= ψ)
    (hwin : Set.Icc β ψ ⊆ X.D.regular)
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
          (fun _ t => (X.term (subseq k)).S.metric t) N KShi) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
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
                (sourceMetricRestriction (I := I) Φ R k) y <= Ls * |s - t| := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  choose KShiF hKShiF0 hKShiF using hShiT
  intro k
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) <= ∞)
  let : IsManifold I 2 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) <= ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k); infer_instance
  let : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  have : LocallyCompactSpace E := inferInstance
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
    ChartedSpace.locallyCompactSpace H (Foundations.SourceDomain (I := I) Φ k)
  intro C hC p
  have hequivU : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I)
      (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k)) β ψ
      (sourceMetricRestriction (I := I) Φ R k)
      (fun _ t => sourceMetric (I := I) Φ k t) (fun t => Crel * B t) :=
    fun _ t ht => sourceEquivOn (I := I) Φ R hsrc htgt β ψ gRefT B Crel hequivT hrel k t ht
  have hBmax'1 : (1 : Real) <= Crel * Bmax := by nlinarith
  have hBmax' : forall t : Real, t ∈ Set.Icc β ψ -> Crel * B t <= Crel * Bmax :=
    fun t ht => mul_le_mul_of_nonneg_left (hBmax t ht) (le_trans zero_le_one hCrel1)
  have hShiU : forall N : Nat, Bounds.Ricci.MovingShiBoundOn (I := I)
      (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k)) β ψ
      (fun _ t => sourceMetric (I := I) Φ k t) N (KShiF N) :=
    fun N => sourceShi (I := I) Φ hsrc htgt β ψ N (KShiF N) (hKShiF N) k
  have hS : forall _i : Nat, IsSolutionOn (I := I)
      (Solutions.sourceFlow (I := I) Φ k) _ :=
    fun _ => Solutions.isSolutionOn_sourceFlow (I := I) Φ k (hsrc k) (htgt k)
  have hmet : forall (_i : Nat) (r : Real),
      (Solutions.sourceFlow (I := I) Φ k).metric r
        = sourceMetric (I := I) Φ k r := fun _ _ => rfl
  have hreg : forall _i : Nat, Set.Icc β ψ ⊆ X.D.regular := fun _ => hwin
  have hDreg : forall {t : Real}, t ∈ X.D.regular -> X.D.regular ∈ nhds t :=
    fun {t} ht => X.D.regular_isOpen.mem_nhds ht
  have h0 := Compactness.Metric.Solution.hgLip0Solution (I := I)
    (K := C) (U := (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k)))
    (gSeq := fun _ t => sourceMetric (I := I) Φ k t)
    (gRef := sourceMetricRestriction (I := I) Φ R k)
    (Set.subset_univ C) (fun t => Crel * B t) hequivU
    (Crel * Bmax) hBmax'1 hBmax'
    (KShiF 0) (hKShiF0 0)
    (fun i t ht x hx => hShiU 0 0 le_rfl i t ht x hx)
    (fun _ => X.D) (fun _ => Solutions.sourceFlow (I := I) Φ k)
    hS hmet hreg
  have hswap : Compactness.Metric.Solution.SolutionTimeDerivativeCommutation (I := I) (sourceMetricRestriction (I := I) Φ R k)
      (fun _ => X.D) (fun _ => Solutions.sourceFlow (I := I) Φ k) :=
    fun _i N p' hp V x0 =>
      Compactness.Metric.Solution.solutionTowerSwap_regularity (I := I) (sourceMetricRestriction (I := I) Φ R k)
        (Solutions.sourceFlow (I := I) Φ k)
        (Solutions.isSolutionOn_sourceFlow (I := I) Φ k (hsrc k) (htgt k))
        N hDreg p' hp V x0
  have hpack : forall a : Nat, 1 <= a -> a <= p ->
      exists U : Set (Foundations.SourceDomain (I := I) Φ k), IsOpen U /\ C ⊆ U /\
        exists B' : Real -> Real, exists Bmax' : Real, exists Cg : Nat -> Real,
        exists KShi : Real, exists CN : Real,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ
            (sourceMetricRestriction (I := I) Φ R k)
            (fun _ t => sourceMetric (I := I) Φ k t) B' /\
          1 <= Bmax' /\ (forall t, t ∈ Set.Icc β ψ -> B' t <= Bmax') /\
          (forall r : Nat, 1 <= r -> r < a ->
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ
              (fun _ t => sourceMetric (I := I) Φ k t)
              (sourceMetricRestriction (I := I) Φ R k) r (Cg r)) /\
          0 <= KShi /\
          (forall s : Nat, s <= a -> forall i : Nat,
            forall t : Real, t ∈ Set.Icc β ψ ->
              forall x : Foundations.SourceDomain (I := I) Φ k, x ∈ U ->
                Real.sqrt
                  (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
                    (sourceMetric (I := I) Φ k t) x (2 + s)
                    (Bounds.ricCovTower (I := I) (sourceMetric (I := I) Φ k t)
                      (sourceMetric (I := I) Φ k t) s x)) <= KShi) /\
          0 <= CN /\
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) C β ψ
            (fun _ t => sourceMetric (I := I) Φ k t)
            (sourceMetricRestriction (I := I) Φ R k) a CN := by
    intro a ha1 hap
    obtain ⟨U₁, hU₁o, hCU₁, hU₁c⟩ :=
      exists_isOpen_superset_and_isCompact_closure hC
    obtain ⟨U₂, hU₂o, hclU₂, hU₂c⟩ :=
      exists_isOpen_superset_and_isCompact_closure hU₁c
    have hbd : forall r : Nat, exists c : Real,
        forall z : Foundations.SourceDomain (I := I) Φ k, z ∈ closure U₂ ->
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) r (sourceMetric (I := I) Φ k β)
            (sourceMetricRestriction (I := I) Φ R k) z <= c :=
      fun r => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I) hU₂c r
        (sourceMetric (I := I) Φ k β) (sourceMetricRestriction (I := I) Φ R k)
    choose cInitial hcInitial using hbd
    have horders := Bounds.Ricci.covOrderBound_of_solution (I := I)
      (K := closure U₁) (U := U₂) (β := β) (ψ := ψ) (t0 := β)
      (gSeq := fun _ t => sourceMetric (I := I) Φ k t)
      (gRef := sourceMetricRestriction (I := I) Φ R k)
      hU₁c hU₂o hclU₂ a
      (fun _ => X.D) (fun _ => Solutions.sourceFlow (I := I) Φ k)
      hS hmet hreg
      (fun t => Crel * B t)
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOnWindow_mono (I := I) (Set.subset_univ U₂) hequivU)
      (Crel * Bmax) hBmax'1 hBmax'
      (KShiF a) (hKShiF0 a)
      (fun s hs i t ht x _hx => hShiU a s hs i t ht x (Set.mem_univ x))
      (Set.mem_Icc.mpr ⟨le_refl β, hβψ⟩)
      (fun _i {t} ht => hDreg ht)
      (fun r => max (cInitial r) 0)
      (fun r => le_max_right _ _)
      (fun r _ _ i x hx => le_trans (hcInitial r x (subset_closure hx)) (le_max_left _ _))
      (ψ - β)
      (fun t ht => by
        rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
        exact sub_le_sub_right ht.2 β)
    have hCw : forall r : Nat, exists Cw : Real, 1 <= r -> r <= a ->
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) (closure U₁) β ψ
          (fun _ t => sourceMetric (I := I) Φ k t)
          (sourceMetricRestriction (I := I) Φ R k) r Cw := by
      intro r
      by_cases h : 1 <= r ∧ r <= a
      · obtain ⟨Cw, hCwr⟩ := horders r h.1 h.2
        exact ⟨Cw, fun _ _ => hCwr⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose Cg hCg using hCw
    refine ⟨U₁, hU₁o, hCU₁, (fun t => Crel * B t), Crel * Bmax, Cg,
      KShiF a, max (Cg a) 0, ?_, hBmax'1, hBmax', ?_, hKShiF0 a, ?_, le_max_right _ _, ?_⟩
    · exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOnWindow_mono (I := I) (Set.subset_univ U₁) hequivU
    · intro r hr1 hra i t ht x hx
      exact hCg r hr1 (le_of_lt hra) i t ht x (subset_closure hx)
    · exact fun s hs i t ht x _hx => hShiU a s hs i t ht x (Set.mem_univ x)
    · intro i t ht x hx
      exact le_trans (hCg a ha1 le_rfl i t ht x (subset_closure (hCU₁ hx)))
        (le_max_left _ _)
  obtain ⟨Ls, hLs0, hLs⟩ := Compactness.Metric.Solution.hgLipFinSolution (I := I)
    (K := C) (β := β) (ψ := ψ) (p := p)
    (gSeq := fun _ t => sourceMetric (I := I) Φ k t)
    (gRef := sourceMetricRestriction (I := I) Φ R k)
    (D := fun _ => X.D)
    (S := fun _ => Solutions.sourceFlow (I := I) Φ k)
    hC hS hmet hreg hswap h0 ⟨hpack⟩
  exact ⟨Ls, hLs0, fun s t hs ht b hb y hy => hLs 0 s hs t ht b hb y hy⟩

end ConvergenceField


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

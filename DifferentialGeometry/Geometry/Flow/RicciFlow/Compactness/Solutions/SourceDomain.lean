module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Geometry.Metric.SolutionBasic (SolutionFamily)
open DifferentialGeometry.RicciFlow (IsSolutionOn)

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

noncomputable def sourceFlowOf
    {X : Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (S :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M :=
        (X.term (subseq k)).charted
      letI : IsManifold I ∞ (X.term (subseq k)).M :=
        (X.term (subseq k)).smooth
      SolutionFamily (I := I) (M := (X.term (subseq k)).M)) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    letI : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
      infer_instance
    SolutionFamily (I := I) (M := Foundations.SourceDomain (I := I) Φ k) := by
  letI : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  letI : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  letI : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  letI : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  letI : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  letI : T2Space ↥(Foundations.targetOpen (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  letI : IsManifold I 1 ↥(Foundations.targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(Foundations.targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(Foundations.targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(Foundations.targetOpen (I := I) Φ k)
    infer_instance
  letI : TopologicalSpace (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomTop (I := I) Φ k
  letI : ChartedSpace H (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomCharted (I := I) Φ k
  letI : IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomSmooth (I := I) Φ k
  letI : IsManifold I 1 (Foundations.TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.TargetDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k)
    infer_instance
  letI : T2Space (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  exact
    DifferentialGeometry.RicciFlow.solutionOnPullback (I := I)
      (solutionOnRestrictOpen (I := I) S (Foundations.targetOpen (I := I) Φ k))
      (Foundations.sourceTargetDiff (I := I) Φ k)

noncomputable def sourceFlow
    {X : Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq) (k : Nat) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    letI : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
      infer_instance
    SolutionFamily (I := I) (M := Foundations.SourceDomain (I := I) Φ k) := by
  letI : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  letI : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  letI : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  letI : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  letI : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  letI : T2Space ↥(Foundations.targetOpen (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  letI : IsManifold I 1 ↥(Foundations.targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(Foundations.targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(Foundations.targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(Foundations.targetOpen (I := I) Φ k)
    infer_instance
  letI : TopologicalSpace (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomTop (I := I) Φ k
  letI : ChartedSpace H (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomCharted (I := I) Φ k
  letI : IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomSmooth (I := I) Φ k
  letI : IsManifold I 1 (Foundations.TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.TargetDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k)
    infer_instance
  letI : T2Space (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  exact
    DifferentialGeometry.RicciFlow.solutionOnPullback (I := I)
      (solutionOnRestrictOpen (I := I) (X.term (subseq k)).S (Foundations.targetOpen (I := I) Φ k))
      (Foundations.sourceTargetDiff (I := I) Φ k)

omit [NeZero (Module.finrank ℝ E)] in
theorem isSolutionOn_sourceFlowOf
    {X : Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hσsource : letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k))
    (hσtarget :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      IsSigmaCompact (Φ.target k))
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M :=
        (X.term (subseq k)).charted
      letI : IsManifold I ∞ (X.term (subseq k)).M :=
        (X.term (subseq k)).smooth
      SolutionFamily (I := I) (M := (X.term (subseq k)).M))
    (hS :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M :=
        (X.term (subseq k)).charted
      letI : T2Space (X.term (subseq k)).M :=
        (X.term (subseq k)).t2
      letI : IsManifold I ∞ (X.term (subseq k)).M :=
        (X.term (subseq k)).smooth
      letI : SigmaCompactSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).sigmaCompact
      IsSolutionOn (I := I) S D) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
      Foundations.sourceDomSigmaOf (I := I) Φ k hσsource
    letI : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
      infer_instance
    IsSolutionOn (I := I) (sourceFlowOf (I := I) Φ k S) D := by
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  let : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  let : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  let : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
    Foundations.sourceDomSigmaOf (I := I) Φ k hσsource
  let : SigmaCompactSpace ↥(Foundations.targetOpen (I := I) Φ k) :=
    Foundations.targetDomSigmaOf (I := I) Φ k hσtarget
  let : T2Space ↥(Foundations.targetOpen (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  let : IsManifold I 1 ↥(Foundations.targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(Foundations.targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(Foundations.targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(Foundations.targetOpen (I := I) Φ k)
    infer_instance
  let : TopologicalSpace (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomCharted (I := I) Φ k
  let : T2Space (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomSmooth (I := I) Φ k
  let : IsManifold I 1 (Foundations.TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (Foundations.TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.TargetDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (Foundations.TargetDomain (I := I) Φ k) :=
    Foundations.targetDomSigmaOf (I := I) Φ k hσtarget
  exact
    DifferentialGeometry.RicciFlow.isSolutionOn_pullback (I := I)
      (solutionOnRestrictOpen (I := I) S (Foundations.targetOpen (I := I) Φ k))
      (isSolutionOn_restrictOpen (I := I) S hS (Foundations.targetOpen (I := I) Φ k))
      (Foundations.sourceTargetDiff (I := I) Φ k)

omit [NeZero (Module.finrank ℝ E)] in
theorem isSolutionOn_sourceFlow
    {X : Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hσsource : letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k))
    (hσtarget :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      IsSigmaCompact (Φ.target k)) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
      Foundations.sourceDomSigmaOf (I := I) Φ k hσsource
    letI : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
      infer_instance
    IsSolutionOn (I := I) (sourceFlow (I := I) Φ k) X.D := by
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  let : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  let : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  let : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
    Foundations.sourceDomSigmaOf (I := I) Φ k hσsource
  let : SigmaCompactSpace ↥(Foundations.targetOpen (I := I) Φ k) :=
    Foundations.targetDomSigmaOf (I := I) Φ k hσtarget
  let : T2Space ↥(Foundations.targetOpen (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  let : IsManifold I 1 ↥(Foundations.targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(Foundations.targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(Foundations.targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(Foundations.targetOpen (I := I) Φ k)
    infer_instance
  let : TopologicalSpace (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomCharted (I := I) Φ k
  let : T2Space (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k) := Foundations.targetDomSmooth (I := I) Φ k
  let : IsManifold I 1 (Foundations.TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (Foundations.TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.TargetDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.TargetDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (Foundations.TargetDomain (I := I) Φ k) :=
    Foundations.targetDomSigmaOf (I := I) Φ k hσtarget
  exact
    DifferentialGeometry.RicciFlow.isSolutionOn_pullback (I := I)
      (solutionOnRestrictOpen (I := I) (X.term (subseq k)).S (Foundations.targetOpen (I := I) Φ k))
      (isSolutionOn_restrictOpen (I := I) (X.term (subseq k)).S
        (X.term (subseq k)).isSolution (Foundations.targetOpen (I := I) Φ k))
      (Foundations.sourceTargetDiff (I := I) Φ k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem sourceFlow_metric_eq
    {X : Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hσsource : letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k))
    (referenceMetric :
      letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
      letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
      Real -> SmoothRiemannianMetric I (Foundations.SourceDomain (I := I) Φ k))
    (gInf : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      Real -> SmoothRiemannianMetric I P.M)
    (t : Real) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
      Foundations.sourceDomSigmaOf (I := I) Φ k hσsource
    letI : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
      infer_instance
    (sourceFlow (I := I) Φ k).metric t
      = (Foundations.SourceDomainMetricData.ofRestrictPullback (I := I) hσsource referenceMetric
        gInf).pullbackMetric t := by
  rfl



end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions

end

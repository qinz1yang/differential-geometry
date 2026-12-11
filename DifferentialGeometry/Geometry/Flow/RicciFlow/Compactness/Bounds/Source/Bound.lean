module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.CovariantLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Convergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceEstimates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : Foundations.PointedFlowSeq (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}

noncomputable def metricConvergenceDataOfSourceCovariantLipschitz
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : Fields.BumpFamily (I := I) Φ)
    (hsrc : Fields.SourceIsSigmaCompact Φ)
    {β ψ Bmax : Real}
    (hβψ : β ≤ ψ) (hBmax : 1 ≤ Bmax)
    (hequiv :
      letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : T2Space P.M := P.t2
      letI : IsManifold I ∞ P.M := P.smooth
      letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ k : Nat,
        letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
          Foundations.sourceDomTop (I := I) Φ k
        letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
          Foundations.sourceDomCharted (I := I) Φ k
        letI : T2Space (Foundations.SourceDomain (I := I) Φ k) :=
          Foundations.sourceDomT2 (I := I) Φ k
        letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
          Foundations.sourceDomSmooth (I := I) Φ k
        letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
          Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
        ∀ t : Real, t ∈ Set.Icc β ψ →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
            (Set.univ : Set (Foundations.SourceDomain (I := I) Φ k))
            (Fields.sourceMetricRestriction (I := I) Φ R k)
            (Fields.sourceMetric (I := I) Φ k t) Bmax)
    (source : SourceMetricCovariantLipschitzBounds (I := I) Φ R β ψ) :
    Fields.FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ := by
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : T2Space P.M := P.t2
  letI : IsManifold I ∞ P.M := P.smooth
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  let cLow : Real := Bmax⁻¹
  have hcLow : 0 < cLow := by
    exact inv_pos.mpr (lt_of_lt_of_le one_pos hBmax)
  have hbound : ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
      ∀ (y : Foundations.SourceDomain (I := I) Φ k)
        (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
          letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
          TangentSpace I y),
        cLow * (Fields.sourceMetricRestriction (I := I) Φ R k).inner y v v ≤
          letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
            Foundations.sourceDomTop (I := I) Φ k
          letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
            Foundations.sourceDomCharted (I := I) Φ k
          letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
            Foundations.sourceDomSmooth (I := I) Φ k
          (Fields.sourceMetric (I := I) Φ k t).inner y v v := by
    intro k t ht y v
    simpa only [cLow] using
      ((hequiv k t ht).2 y (Set.mem_univ y) v).1
  have hcovTail : ∀ q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real),
      t ∈ Set.Icc β ψ → ∀ z : P.M, z ∈ bf.grow k →
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
          (Fields.gSeqExt (I := I) Φ R bf hsrc k t) R z ≤ C := by
    have hcovSource : ∀ q : Nat, ∃ C : Real, 0 ≤ C ∧
        ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
          ∀ y : Foundations.SourceDomain (I := I) Φ k, (y : P.M) ∈ bf.grow k →
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            letI : T2Space (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomT2 (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSmooth (I := I) Φ k
            letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
              (Fields.sourceMetric (I := I) Φ k t)
              (Fields.sourceMetricRestriction (I := I) Φ R k) y ≤ C := by
      intro q
      obtain ⟨C, hC, hcov⟩ := source.cov q
      exact ⟨C, hC, fun k t ht y _hy => hcov k t ht y⟩
    exact Fields.covTail_of_bounds (I := I) Φ R bf hsrc β ψ hcovSource
  have hlipTail : ∀ p : Nat, ∃ Lt : Real, 0 ≤ Lt ∧
      ∀ (k : Nat) (s t : Real), s ∈ Set.Icc β ψ → t ∈ Set.Icc β ψ →
        ∀ q : Nat, q ≤ p → ∀ z : P.M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
            (Fields.gSeqExt (I := I) Φ R bf hsrc k s)
            (Fields.gSeqExt (I := I) Φ R bf hsrc k t) R z ≤
              Lt * |s - t| := by
    have hlipG : ∀ p : Nat, ∃ Lt : Real, 0 ≤ Lt ∧
        ∀ (k : Nat) (s t : Real), s ∈ Set.Icc β ψ → t ∈ Set.Icc β ψ →
          ∀ q : Nat, q ≤ p →
            ∀ y : Foundations.SourceDomain (I := I) Φ k, (y : P.M) ∈ bf.grow k →
              letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomTop (I := I) Φ k
              letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomCharted (I := I) Φ k
              letI : T2Space (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomT2 (I := I) Φ k
              letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomSmooth (I := I) Φ k
              letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
                (Fields.sourceMetric (I := I) Φ k s)
                (Fields.sourceMetric (I := I) Φ k t)
                (Fields.sourceMetricRestriction (I := I) Φ R k) y ≤ Lt * |s - t| := by
      intro p
      obtain ⟨Lt, hLt, hlip⟩ := source.lip p
      exact ⟨Lt, hLt, fun k s t hs ht q hq y _hy =>
        hlip k s t hs ht q hq y⟩
    exact Fields.lipTail_of_source (I := I) Φ R bf hsrc β ψ hlipG
  have hlipSource : ∀ k : Nat,
      letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
        Foundations.sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
        Foundations.sourceDomCharted (I := I) Φ k
      letI : T2Space (Foundations.SourceDomain (I := I) Φ k) :=
        Foundations.sourceDomT2 (I := I) Φ k
      letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
        Foundations.sourceDomSmooth (I := I) Φ k
      letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
        Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
      letI : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) :=
        Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
      letI : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) :=
        Foundations.sourceDomT2 (I := I) Φ k
      ∀ C : Set (Foundations.SourceDomain (I := I) Φ k), IsCompact C → ∀ p : Nat,
        ∃ Ls : Real, 0 ≤ Ls ∧
          ∀ (s t : Real), s ∈ Set.Icc β ψ → t ∈ Set.Icc β ψ →
            ∀ q : Nat, q ≤ p →
              ∀ y : Foundations.SourceDomain (I := I) Φ k, y ∈ C →
                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
                  (Fields.sourceMetric (I := I) Φ k s)
                  (Fields.sourceMetric (I := I) Φ k t)
                  (Fields.sourceMetricRestriction (I := I) Φ R k) y ≤ Ls * |s - t| := by
    intro k C _hC p
    obtain ⟨Ls, hLs, hlip⟩ := source.lip p
    exact ⟨Ls, hLs, fun s t hs ht q hq y _hy =>
      hlip k s t hs ht q hq y⟩
  exact Fields.flowMetricConvergenceData (I := I) (Φ := Φ) R bf hsrc β ψ hβψ cLow hcLow
    hbound hcovTail hlipTail hlipSource


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source

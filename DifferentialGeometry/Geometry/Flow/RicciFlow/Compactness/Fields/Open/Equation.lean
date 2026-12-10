module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Equation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.Convergence

public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.OpenMetricConvergenceData


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : Foundations.PointedFlowSeq (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
variable {subseq : Nat -> Nat}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)



theorem gInf_pde
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} (htgt : TargetIsSigmaCompact Φ)
    {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b t₀ ht₀)
    (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc a b t₀)
    (cLow : Nat -> Real) (hcLow : ∀ n, 0 < cLow n)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ n k : Nat, ∀ t : Real,
        t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b t₀ n ->
        ∀ (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow n * R.inner (y : P.M) v v <=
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
        t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b t₀ n ->
        ∀ z : P.M, z ∈ bf.grow k ->
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc k t) R z <= C)
    {t : Real} (ht : t ∈ X.D.regular) (x : P.M)
    (v w : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      TangentSpace I x) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    HasDerivAt (fun s : Real => (co.gInf s).inner x v w)
      ((-2 : Real) * ricciTensor (I := I) (co.gInf t) x v w) t := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  have htOpen : t ∈ Set.Ioo a b := by
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using ht
  obtain ⟨n, hn⟩ := Analysis.TimeInterval.RealTimeInterval.exists_window_nhds ht₀ htOpen
  have htWin : t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b t₀ n :=
    mem_of_mem_nhds hn
  have hwin : Analysis.TimeInterval.RealTimeInterval.openWindow a b t₀ n ⊆ X.D.regular := by
    intro s hs
    have hsOpen := Analysis.TimeInterval.RealTimeInterval.openWindow_subset ht₀ n hs
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using hsOpen
  have hd := FlowMetricConvergenceData.gInf_pde (I := I) (Φ := Φ) R bf hsrc htgt
    (Analysis.TimeInterval.RealTimeInterval.openWindowLeft a t₀ n)
    (Analysis.TimeInterval.RealTimeInterval.openWindowRight b t₀ n) hwin (cLow n) (hcLow n)
    (fun k s hs => hbound n k s hs) (fun q => hcovTail n q)
    (OpenMetricConvergenceData.atWindow Φ co n) x v w htWin
  exact hd.hasDerivAt hn




end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.OpenMetricConvergenceData

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.Convergence

public section

open DifferentialGeometry.RicciFlow


set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.OpenMetricConvergenceData


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

variable {X : Foundations.PointedFlowSeq (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)



omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem gInf_zero_eq
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    {a b t₀ : Real} (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc a b t₀)
    (hzero : (0 : Real) ∈ Set.Ioo a b)
    (g₀ : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (hconv₀ : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : T2Space P.M := P.t2;
      letI : IsManifold I ∞ P.M := P.smooth;
      letI : SigmaCompactSpace P.M := P.sigmaCompact;
      ∀ (x : P.M) (v w : TangentSpace I x) (ε : Real), 0 < ε →
        ∃ k₀ : Nat, ∀ k : Nat, k₀ ≤ k → ∀ hx : x ∈ Φ.source k,
          |(letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
                Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k 0).inner ⟨x, hx⟩ v w) -
              g₀.inner x v w| < ε) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    co.gInf 0 = g₀ := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  obtain ⟨n, hzeroN⟩ := Analysis.TimeInterval.RealTimeInterval.mem_openWindow (t₀ := t₀) hzero
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gInf_zero_eq (I := I) Φ R bf hsrc
    (Analysis.TimeInterval.RealTimeInterval.openWindowLeft a t₀ n)
    (Analysis.TimeInterval.RealTimeInterval.openWindowRight b t₀ n)
    (OpenMetricConvergenceData.atWindow Φ co n) hzeroN g₀ hconv₀



end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.OpenMetricConvergenceData

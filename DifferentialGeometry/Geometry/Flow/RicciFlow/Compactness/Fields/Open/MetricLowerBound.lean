module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MetricLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.Convergence

public section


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
theorem metric_lower
    {R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ}
    {a b t₀ : Real} (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc a b t₀)
    (c : Nat → Real) (hc : ∀ n, 0 < c n)
    (hseq : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      ∀ (n k : Nat) (t : Real),
        t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b t₀ n →
          ∀ (x : P.M) (v : TangentSpace I x),
            c n * R.inner x v v ≤
              (gSeqExt (I := I) Φ R bf hsrc (co.φ k) t).inner x v v)
    {t : Real} (ht : t ∈ Set.Ioo a b) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    ∃ c₀ : Real, 0 < c₀ ∧
      ∀ (x : P.M) (v : TangentSpace I x),
        c₀ * R.inner x v v ≤ (co.gInf t).inner x v v := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  obtain ⟨n, htn⟩ := Analysis.TimeInterval.RealTimeInterval.mem_openWindow (t₀ := t₀) ht
  refine ⟨c n, hc n, ?_⟩
  exact FlowMetricConvergenceData.lower_of (I := I) (Φ := Φ) (OpenMetricConvergenceData.atWindow Φ co n)
    (hseq n) t htn



end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.OpenMetricConvergenceData

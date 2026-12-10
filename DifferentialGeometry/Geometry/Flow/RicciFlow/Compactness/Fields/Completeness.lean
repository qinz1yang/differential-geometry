module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Completeness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MetricLowerBound

public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

variable {X : Foundations.PointedFlowSeq (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)



omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem complete_at
    (hP : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) P)
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ}
    {β ψ c : Real}
    (co : FlowMetricConvergenceData (I := I) Φ P.metric bf hsrc β ψ)
    (hc : 0 < c)
    (hseq : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ (x : P.M) (v : TangentSpace I x),
          c * P.metric.inner x v v ≤
            (gSeqExt (I := I) Φ P.metric bf hsrc (co.φ k) t).inner x v v)
    {t : Real} (ht : t ∈ Set.Icc β ψ) :
    Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf t } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  exact Compactness.CheegerGromov.Pointed.MetricComplete.complete_of_lower P hP (co.gInf t) c hc
    (FlowMetricConvergenceData.lower_of (I := I) (Φ := Φ) co hseq t ht)



end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

public section

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq (I := I)} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
  {subseq : ℕ → ℕ} {Φ : Foundations.PointedCGHMaps (I := I) X P subseq}

theorem isSolutionOn_of_carrier_subset
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ}
    (htgt : TargetIsSigmaCompact Φ)
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc)
    (hreg : Iio 0 ⊆ X.D.regular) {D : Analysis.TimeInterval.RealTimeInterval}
    (hD : D.carrier ⊆ Iio 0) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    IsSolutionOn ({ metric := co.gInf } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) D := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let D₀ : Analysis.TimeInterval.RealTimeInterval := Analysis.TimeInterval.RealTimeInterval.infiniteOpen 0 (-1) (by norm_num)
  have hS : IsSolutionOn ({ metric := co.gInf } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) D₀ := by
    apply isSolutionOn_of_joint_metric D₀ (uniqueDiffOn_Iio 0) co.gInf
      (co.metricCLMSection_smooth (htgt := htgt) (Φ := Φ) hreg)
    intro t ht x v w
    exact (co.metric_hasDerivAt (htgt := htgt) Φ hreg ht x v w).hasDerivWithinAt
  exact isSolutionOn_timeRestrict hS hD (fun t ht => hD (D.regular_subset ht))

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

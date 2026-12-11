module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineRegularity
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

public section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
  {subseq : ℕ → ℕ}
  {Φ : Foundations.PointedCGHMaps (I := I) X P subseq}

theorem metric_smooth_time_sub
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ}
    {hsrc : SourceIsSigmaCompact Φ} (htgt : TargetIsSigmaCompact Φ)
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc)
    (hreg : Set.Iio 0 ⊆ X.D.regular)
    {D : Analysis.TimeInterval.RealTimeInterval} (a : ℝ) (hD : D.carrier ⊆ Set.Ioi a) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) D (fun t => co.gInf (a - t)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  apply DifferentialGeometry.Geometry.Metric.Family.metricFamilySmoothOn_of_contMDiffOn
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × P.M => (a - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hmaps : Set.MapsTo (fun p : ℝ × P.M => (a - p.1, p.2))
      (D.carrier ×ˢ Set.univ) (Set.Iio 0 ×ˢ Set.univ) := by
    intro p hp
    change a - p.1 < 0 ∧ p.2 ∈ Set.univ
    exact ⟨sub_neg.mpr (hD hp.1), hp.2⟩
  exact (co.metricCLMSection_smooth (htgt := htgt) (Φ := Φ) hreg).comp hmap.contMDiffOn hmaps

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

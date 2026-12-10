module

public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineRegularity
public import DifferentialGeometry.Geometry.Metric.Family.GradientCoefficients

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

open _root_.Bundle Set
open Geometry.Operator DifferentialGeometry.Analysis.Integration.Measure.Chart
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq (I := I)} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
  {subseq : ℕ → ℕ} (Φ : Foundations.PointedCGHMaps X P subseq)

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
private theorem continuousOn_chart_pullback
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] {J : Set ℝ} (α : M)
    (f : ℝ × M → F)
    (hf : ContinuousOn f (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)) :
    ContinuousOn (fun z : ℝ × E => f (z.1, (extChartAt I α).symm z.2))
      (J ×ˢ (extChartAt I α).target) := by
  have hchart : ContinuousOn (fun z : ℝ × E => (extChartAt I α).symm z.2)
      (J ×ˢ (extChartAt I α).target) :=
    (continuousOn_extChartAt_symm (I := I) α).comp
      (continuous_snd.continuousOn : ContinuousOn (fun z : ℝ × E => z.2)
        (J ×ˢ (extChartAt I α).target)) (fun _ hz => hz.2)
  have hpair : ContinuousOn (fun z : ℝ × E => (z.1, (extChartAt I α).symm z.2))
      (J ×ˢ (extChartAt I α).target) :=
    continuous_fst.continuousOn.prodMk hchart
  exact hf.comp hpair
    (fun z hz => ⟨hz.1,
      Coordinates.Frame.extChartAt_symm_mem_trivializationAt_baseSet (I := I) α hz.2⟩)

namespace HalfLineMetricConvergenceData

variable {R : SmoothRiemannianMetric I P.M}
  {bf : BumpFamily Φ} {hsrc : SourceIsSigmaCompact Φ} (htgt : TargetIsSigmaCompact Φ)
  (co : HalfLineMetricConvergenceData Φ R bf hsrc)

include htgt in
theorem continuousOn_chartDensity
    (hreg : Iio 0 ⊆ X.D.regular) (α : P.M) :
    ContinuousOn (fun z : ℝ × E =>
      chartDensity (co.gInf z.1) α ((extChartAt I α).symm z.2))
      (Iio 0 ×ˢ (extChartAt I α).target) := by
  have hc : ContinuousOn
      (fun p : ℝ × P.M => chartDensity (I := I) (co.gInf p.1) α p.2)
      (Iio 0 ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    (Analysis.Integration.Measure.chartDensity_family_contMDiffOn (I := I) (M := P.M) co.gInf α
      (gramSmooth (htgt := htgt) (I := I) (Φ := Φ) co hreg α)).continuousOn
  exact continuousOn_chart_pullback (I := I) α _ hc

include htgt in
theorem continuousOn_chartGradientBilin
    (hreg : Iio 0 ⊆ X.D.regular) (α : P.M) :
    ContinuousOn (fun z : ℝ × E =>
      chartGradientBilin (co.gInf z.1) α ((extChartAt I α).symm z.2))
      (Iio 0 ×ˢ (extChartAt I α).target) := by
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := P.M) X.D :=
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) co.gInf).restrict X.D
  have hgram : ContinuousOn (Family.Gram.chartGramOp G α) (Iio 0 ×ˢ (extChartAt I α).target) := by
    apply Family.Gram.continuousOn_chartGramOp
    intro i j
    exact continuousOn_chart_pullback (I := I) α _
      ((gramSmooth (htgt := htgt) (I := I) (Φ := Φ) co hreg α i j).continuousOn)
  have hc := DifferentialGeometry.Geometry.Metric.Family.continuousOn_smul_chartGradientBilin G α
    (fun z hz => by exact hz.2) hgram (fun _ => (1 : ℝ)) continuousOn_const
  simpa only [one_smul, G, DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily.restrict_metric, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily] using hc

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

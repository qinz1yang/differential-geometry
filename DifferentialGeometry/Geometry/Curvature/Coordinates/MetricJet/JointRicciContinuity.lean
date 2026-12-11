module

public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointContinuity
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

public section

open Set Function Bundle
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open scoped _root_.Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet



variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

variable (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma chartRiemannTensor_joint_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j k r : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartRiemannTensor (I := I) (g_DT q.1) α i j k r (extChartAt I α q.2)) Sp := by
  have hjet : ∀ (a b : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 → ContinuousOn (fun q : ℝ × M =>
      iteratedFDeriv ℝ k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b)
        (extChartAt I α q.2)) Sp := by
    intro a b k hk
    interval_cases k
    · exact h0 a b
    · exact h1 a b
    · exact h2 a b
  exact (DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.continuousOn_chart_curvature_tensor_components
    (I := I) (M := M) (P := ℝ) (g := g_DT) (α := α) (S := Sp) hgood hjet).2.1 i j k r

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma chartRicciTensor_joint_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartRicciTensor (I := I) (g_DT q.1) α i k (extChartAt I α q.2)) Sp := by
  have hjet : ∀ (a b : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 → ContinuousOn (fun q : ℝ × M =>
      iteratedFDeriv ℝ k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b)
        (extChartAt I α q.2)) Sp := by
    intro a b k hk
    interval_cases k
    · exact h0 a b
    · exact h1 a b
    · exact h2 a b
  exact (DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.continuousOn_chart_curvature_tensor_components
    (I := I) (M := M) (P := ℝ) (g := g_DT) (α := α) (S := Sp) hgood hjet).2.2 i k

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciChartFrameComp_jointContinuousOn [I.Boundaryless]
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      ricciTensor (I := I) (g_DT q.1) q.2
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i q.2)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j q.2)) Sp :=
  (MetricJet.chartRicciTensor_joint_continuousOn g_DT α Sp hgood h0 h1 h2 i j).congr
    (fun q hq => ricciTensor_chartBasisVec_alpha_eq (I := I) (g_DT q.1) α i j (hgood q hq))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
theorem chartScalar_jointContinuousOn [I.Boundaryless]
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp) :
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g_DT q.1) q.2) Sp := by
  have hjet : ∀ (a b : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
      ContinuousOn (fun q : ℝ × M =>
        iteratedFDeriv ℝ k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b)
          (extChartAt I α q.2)) Sp := by
    intro a b k hk
    interval_cases k
    · exact h0 a b
    · exact h1 a b
    · exact h2 a b
  exact (DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.continuousOn_chart_curvature_components
    (I := I) (M := M) (P := ℝ) (g := g_DT) (α := α) (S := Sp) hgood hjet).2.2.2



end DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet

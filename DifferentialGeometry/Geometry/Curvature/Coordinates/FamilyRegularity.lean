module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.CurvatureRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartMetricJets
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity

public section

noncomputable section

open Set Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

section ChartRiemannTensorRegularity

open _root_.Bundle
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartRiemannTensor_contDiffAt
    (g : Real -> SmoothRiemannianMetric I M)
    (a b : Real) (x0 : M)
    (hsmooth : ∀ x : M, ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x p.2 i j)
        (Set.Ioo a b ×ˢ
          (trivializationAt E (TangentSpace I) x).baseSet))
    {t : Real} {y : E} (ht : t ∈ Set.Ioo a b)
    (hy : y ∈ interior (extChartAt I x0).target)
    (i j k l : Fin (Module.finrank Real E)) :
    ContDiffAt Real ∞
      (fun q : Real × E =>
        chartRiemannTensor (I := I) (g q.1) x0 i j k l q.2) (t, y) := by
  let G : Real -> E -> (Fin (Module.finrank Real E) ->
      Fin (Module.finrank Real E) -> Real) :=
    fun s z => chartGramPi (I := I) (g s) x0 z
  let U : Set (Real × E) :=
    Set.Ioo a b ×ˢ interior (extChartAt I x0).target
  have hG : ContDiffOn Real ∞ (Function.uncurry G) U := by
    refine contDiffOn_pi.mpr fun r => contDiffOn_pi.mpr fun s => ?_
    exact (DifferentialGeometry.Geometry.Metric.chartGramOnE_jointContDiffOn (I := I) g a b x0 hsmooth r s).congr
      fun _ _ => rfl
  have hD1 : ContDiffOn Real ∞
      (Function.uncurry (fun s z => fderiv Real (G s) z)) U :=
    spatialFDeriv_contDiffOn isOpen_Ioo.uniqueDiffOn isOpen_interior hG
  have hD2 : ContDiffOn Real ∞
      (Function.uncurry
        (fun s z => fderiv Real (fun w => fderiv Real (G s) w) z)) U :=
    spatialFDeriv_contDiffOn isOpen_Ioo.uniqueDiffOn isOpen_interior hD1
  have hjetOn : ContDiffOn Real ∞
      (fun q : Real × E => jet2 (G q.1) q.2) U := by
    simpa [jet2, Function.uncurry] using hG.prodMk (hD1.prodMk hD2)
  have hmem : (t, y) ∈ U := ⟨ht, hy⟩
  have hUnhd : U ∈ nhds (t, y) :=
    (isOpen_Ioo.prod isOpen_interior).mem_nhds hmem
  have hjet : ContDiffAt Real ∞
      (fun q : Real × E => jet2 (G q.1) q.2) (t, y) :=
    hjetOn.contDiffAt hUnhd
  have hx :
      (extChartAt I x0).symm y ∈
        (trivializationAt E (TangentSpace I) x0).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source,
      ← extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I x0).map_target (interior_subset hy)
  have hmat :
      Matrix.of (jet2 (G t) y).1 =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g t) x0 ((extChartAt I x0).symm y) := by
    ext r s
    simp [G, jet2, chartGramPi, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
  have hdet : (Matrix.of (jet2 (G t) y).1).det ≠ 0 := by
    rw [hmat]
    exact ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g t) x0 hx)
  have houter : ContDiffAt Real ∞
      (fun p : Coordinates.MetricJet.MatJet E (Module.finrank Real E) =>
        Coordinates.MetricJet.jetRiemann (chartModelBasis E) p i j k l)
      (jet2 (G t) y) :=
    Coordinates.MetricJet.contDiffAt_jetRiemann (chartModelBasis E) hdet i j k l
  have hmodel : ContDiffAt Real ∞
      (fun q : Real × E =>
        Coordinates.MetricJet.jetRiemann (chartModelBasis E) (jet2 (G q.1) q.2) i j k l)
      (t, y) := by
    apply (houter.comp (t, y) hjet).congr_of_eventuallyEq
    · exact Filter.Eventually.of_forall fun _ => rfl
  have heq :
      (fun q : Real × E =>
        chartRiemannTensor (I := I) (g q.1) x0 i j k l q.2) =ᶠ[nhds (t, y)]
      (fun q : Real × E =>
        Coordinates.MetricJet.jetRiemann (chartModelBasis E) (jet2 (G q.1) q.2) i j k l) := by
    filter_upwards [hUnhd] with q hq
    have hStatic : ContDiffOn Real ∞
        (chartGramPi (I := I) (g q.1) x0)
        (interior (extChartAt I x0).target) := by
      refine contDiffOn_pi.mpr fun r => contDiffOn_pi.mpr fun s => ?_
      exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (g q.1) x0 r s).mono
        interior_subset
    have hAt : ContDiffAt Real ∞
        (chartGramPi (I := I) (g q.1) x0) q.2 :=
      hStatic.contDiffAt (isOpen_interior.mem_nhds hq.2)
    have hDiff : DifferentiableAt Real
        (chartGramPi (I := I) (g q.1) x0) q.2 :=
      hAt.differentiableAt (by simp)
    have hDiffNhd : ∀ᶠ z in nhds q.2,
        DifferentiableAt Real (chartGramPi (I := I) (g q.1) x0) z := by
      filter_upwards [isOpen_interior.mem_nhds hq.2] with z hz
      exact (hStatic.contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt
        (by simp)
    have hDiff2 : DifferentiableAt Real
        (fun z => fderiv Real (chartGramPi (I := I) (g q.1) x0) z) q.2 :=
      (hAt.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
    simpa [G] using
      chartRiemann_eq_jet (I := I) (g q.1) x0 hq.2 hDiff hDiffNhd hDiff2 i j k l
  exact hmodel.congr_of_eventuallyEq heq

end ChartRiemannTensorRegularity

end DifferentialGeometry.Geometry.Curvature

module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Metric
public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
public import DifferentialGeometry.Geometry.Geodesic.Equation.Koszul
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle Manifold Set
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Metric.PointwiseInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chart_gram_basis (g : SmoothRiemannianMetric I M) (p x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p x (chartModelBasis E i) (chartModelBasis E j) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g p x i j :=
  (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramBilin_eq_innerJinv g p x _ _).trans
    (chartGramMatrix_eq_innerJinv g p x i j).symm

theorem chartGramBilin_extChartAt_symm_differentiableAt_of_mem_interior_target (g : SmoothRiemannianMetric I M) (p : M)
    {y : E} (hy : y ∈ interior (extChartAt I p).target) :
    DifferentiableAt ℝ (fun u => DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p ((extChartAt I p).symm u)) y := by
  classical
  change DifferentiableAt ℝ (fun u =>
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g p i j u • (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E i).smulRight (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E j)) y
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  refine DifferentiableAt.fun_sum (fun j _ => ?_)
  exact (chartGramOnE_differentiableAt_int g p i j hy).smul_const _

private theorem chart_gram_derivative_basis (g : SmoothRiemannianMetric I M) (p : M)
    {y : E} (hy : y ∈ interior (extChartAt I p).target)
    (i j k : Fin (Module.finrank ℝ E)) :
    fderiv ℝ (fun u => DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p ((extChartAt I p).symm u)) y
        (chartModelBasis E i) (chartModelBasis E j) (chartModelBasis E k) =
      partialDeriv i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g p j k) y := by
  have hscalar : (fun u => DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p ((extChartAt I p).symm u)
      (chartModelBasis E j) (chartModelBasis E k)) = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g p j k :=
    funext (fun u => chart_gram_basis g p ((extChartAt I p).symm u) j k)
  have heval := (((chartGramBilin_extChartAt_symm_differentiableAt_of_mem_interior_target g p hy).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (chartModelBasis E j) y)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (chartModelBasis E k) y)).fderiv
  rw [hscalar] at heval
  have h := DFunLike.congr_fun heval (chartModelBasis E i)
  simpa [partialDeriv] using h.symm

theorem chartChristoffel_lowered_eq (g : SmoothRiemannianMetric I M) (p : M)
    {y : E} (hy : y ∈ interior (extChartAt I p).target)
    (i j k : Fin (Module.finrank ℝ E)) :
    (∑ l : Fin (Module.finrank ℝ E),
      ChartBridge.Christoffel.chartChristoffel g p i j l y * DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g p l k y) =
        (1 / 2 : ℝ) * (partialDeriv i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g p j k) y +
          partialDeriv j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g p i k) y -
          partialDeriv k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g p i j) y) := by
  have hi := Geometry.chartGramOnE_partialDeriv_eq_christoffel_sum_split g p j k i hy
  have hj := Geometry.chartGramOnE_partialDeriv_eq_christoffel_sum_split g p i k j hy
  have hk := Geometry.chartGramOnE_partialDeriv_eq_christoffel_sum_split g p i j k hy
  simp_rw [ChartBridge.chartChristoffel_symm g p j i] at hj
  simp_rw [ChartBridge.chartChristoffel_symm g p k i, ChartBridge.chartChristoffel_symm g p k j] at hk
  linarith

private def chartConnectionBilin (g : SmoothRiemannianMetric I M) (p : M) (y : E) :
    E →L[ℝ] E →L[ℝ] E :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E i).smulRight ((DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E j).smulRight
      (∑ k : Fin (Module.finrank ℝ E), ChartBridge.Christoffel.chartChristoffel g p i j k y • chartModelBasis E k))

private theorem chartConnectionBilin_basis (g : SmoothRiemannianMetric I M)
    (p : M) (y : E) (i j : Fin (Module.finrank ℝ E)) :
    chartConnectionBilin g p y (chartModelBasis E i) (chartModelBasis E j) =
      ∑ k : Fin (Module.finrank ℝ E), ChartBridge.Christoffel.chartChristoffel g p i j k y • chartModelBasis E k := by
  classical
  simp only [chartConnectionBilin, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartCoordCLM_apply, (chartModelBasis E).equivFun_self]
  simp

private theorem chartConnectionBilin_apply (g : SmoothRiemannianMetric I M)
    (p : M) (y v w : E) :
    chartConnectionBilin g p y v w = chartChristoffelContraction g p v w y := by
  classical
  simp only [chartConnectionBilin, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    Finset.smul_sum, smul_smul]
  calc
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E i v * (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E j w * ChartBridge.Christoffel.chartChristoffel g p i j k y)) •
            chartModelBasis E k := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact Finset.sum_comm
    _ = ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E i v * (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E j w * ChartBridge.Christoffel.chartChristoffel g p i j k y)) •
            chartModelBasis E k := Finset.sum_comm
    _ = _ := by
      simp only [chartChristoffelContraction, Finset.sum_smul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
      simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartCoordCLM_apply, chartCoord, Module.Basis.equivFun_apply]
      ring

theorem chartChristoffelContraction_flat_eq_koszul
    (g : SmoothRiemannianMetric I M) (p : M) {y : E}
    (hy : y ∈ interior (extChartAt I p).target) (v w : E) :
    DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p ((extChartAt I p).symm y)
        (chartChristoffelContraction g p v w y) =
      Geodesic.Equation.koszulCov
        (fderiv ℝ (fun u => DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p ((extChartAt I p).symm u)) y) v w := by
  let B := DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p ((extChartAt I p).symm y)
  let D := fderiv ℝ (fun u => DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p ((extChartAt I p).symm u)) y
  have hlin :
      ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) B).comp
        (chartConnectionBilin g p y)) = Geodesic.Equation.koszulCovCLM D := by
    apply ContinuousLinearMap.coe_inj.mp
    apply (chartModelBasis E).ext
    intro i
    apply ContinuousLinearMap.coe_inj.mp
    apply (chartModelBasis E).ext
    intro j
    apply ContinuousLinearMap.coe_inj.mp
    apply (chartModelBasis E).ext
    intro k
    change B (chartConnectionBilin g p y (chartModelBasis E i) (chartModelBasis E j))
      (chartModelBasis E k) = Geodesic.Equation.koszulCov D
        (chartModelBasis E i) (chartModelBasis E j) (chartModelBasis E k)
    rw [chartConnectionBilin_basis]
    simp only [B, map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul, chart_gram_basis]
    rw [Geodesic.Equation.koszul_cov_apply]
    simp only [D, chart_gram_derivative_basis g p hy]
    exact chartChristoffel_lowered_eq g p hy i j k
  have heval := DFunLike.congr_fun (DFunLike.congr_fun hlin v) w
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    Geodesic.Equation.koszul_cov_clm_apply, chartConnectionBilin_apply, B, D] using heval

theorem chartGramBilin_injective_on_source (g : SmoothRiemannianMetric I M) (p : M)
    {x : M} (hx : x ∈ (chartAt H p).source) :
    Function.Injective (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p x) := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hx
  intro u v huv
  have hmap : DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p x (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hzero : DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin g p x (u - v) (u - v) = 0 := by
    rw [hmap]
    rfl
  have hin : g.inner x (trivFromE (I := I) p x (u - v))
      (trivFromE (I := I) p x (u - v)) = 0 := by
    simpa only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramBilin_eq_innerJinv, modelInnerAt_apply, chartJinv_apply,
      ContinuousLinearEquiv.symm_apply_apply] using hzero
  have hz : trivFromE (I := I) p x (u - v) = 0 := by
    by_contra hn
    exact (ne_of_gt (g.pos x _ hn)) hin
  have hback := congrArg (trivToE (I := I) p x) hz
  rw [(trivializationAt E (TangentSpace (I)) (p)).continuousLinearMapAt_symmL (R := ℝ) hbase, map_zero] at hback
  exact sub_eq_zero.mp hback

end DifferentialGeometry.Geometry.Connection

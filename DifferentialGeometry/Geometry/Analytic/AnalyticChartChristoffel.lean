module

public import DifferentialGeometry.Geometry.Analytic.Christoffel
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel

public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Analytic

open DifferentialGeometry.Analysis.Multilinear.Coordinates DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem chartBasisVecFiber_eq_mfderiv (p : M) {y : E} (hy : y ∈ (chartAt E p).target)
    (i : Fin (Module.finrank ℝ E)) :
    Coordinates.Frame.chartBasisVecFiber (I := 𝓘(ℝ, E)) p i ((chartAt E p).symm y) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm y (chartModelBasis E i) := by
  have hx : (chartAt E p).symm y ∈ (chartAt E p).source := (chartAt E p).map_target hy
  rw [Coordinates.Frame.chartBasisVecFiber, TangentBundle.symmL_trivializationAt hx]
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  rw [show extChartAt 𝓘(ℝ, E) p ((chartAt E p).symm y) = y from (chartAt E p).right_inv hy]
  rfl

theorem chartGramOnE_eq_metricCoeff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) (i j : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := 𝓘(ℝ, E)) g p i j y =
      metricCoeff g (chartAt E p) (chartModelBasis E i) (chartModelBasis E j) y := by
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  change g.inner ((chartAt E p).symm y)
      (Coordinates.Frame.chartBasisVecFiber (I := 𝓘(ℝ, E)) p i ((chartAt E p).symm y))
      (Coordinates.Frame.chartBasisVecFiber (I := 𝓘(ℝ, E)) p j ((chartAt E p).symm y)) = _
  rw [chartBasisVecFiber_eq_mfderiv p hy, chartBasisVecFiber_eq_mfderiv p hy]
  rfl

theorem chartChristoffel_eq_christoffel
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) {y : E} (hy : y ∈ (chartAt E p).target)
    (i j k : Fin (Module.finrank ℝ E)) :
    Connection.ChartBridge.Christoffel.chartChristoffel (I := 𝓘(ℝ, E)) g p i j k y =
      christoffel g (chartAt E p) (chartModelBasis E) i j k y := by
  have hgram : chartInvGramMatrix (I := 𝓘(ℝ, E)) g p ((extChartAt 𝓘(ℝ, E) p).symm y) =
      (metricGram g (chartAt E p) (chartModelBasis E) y)⁻¹ := by
    unfold chartInvGramMatrix
    congr 1
    ext a c
    exact chartGramOnE_eq_metricCoeff g p hy a c
  have hpd : ∀ a c d : Fin (Module.finrank ℝ E),
      partialDeriv d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := 𝓘(ℝ, E)) g p a c) y =
        fderiv ℝ (metricCoeff g (chartAt E p) (chartModelBasis E a) (chartModelBasis E c))
          y (chartModelBasis E d) := by
    intro a c d
    have heq : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := 𝓘(ℝ, E)) g p a c =ᶠ[𝓝 y]
        metricCoeff g (chartAt E p) (chartModelBasis E a) (chartModelBasis E c) := by
      filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
      exact chartGramOnE_eq_metricCoeff g p hz a c
    rw [partialDeriv, heq.fderiv_eq]
  rw [Connection.ChartBridge.chartChristoffel_def, christoffel, hgram]
  simp only [hpd]

theorem IsAnalyticMetricOn.analyticOnNhd_chartChristoffel
    {𝒜 : Set (OpenPartialHomeomorph M E)} {P : Set M} {G : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : IsAnalyticMetricOn 𝒜 P G) (hP : IsOpen P)
    (h𝒜 : ∀ e ∈ 𝒜, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : chartAt E p ∈ 𝒜)
    (i j k : Fin (Module.finrank ℝ E)) :
    AnalyticOnNhd ℝ (Connection.ChartBridge.Christoffel.chartChristoffel (I := 𝓘(ℝ, E)) G p i j k)
      ((chartAt E p) '' (P ∩ (chartAt E p).source)) := by
  have hopen : IsOpen ((chartAt E p) '' (P ∩ (chartAt E p).source)) :=
    (chartAt E p).isOpen_image_of_subset_source (hP.inter (chartAt E p).open_source)
      inter_subset_right
  refine (hG.analyticOnNhd_christoffel hP h𝒜 hp (chartModelBasis E) i j k).congr hopen ?_
  rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
  exact (chartChristoffel_eq_christoffel G p ((chartAt E p).map_source hx) i j k).symm

theorem analyticOnNhd_chartChristoffel_of_omega [IsManifold 𝓘(ℝ, E) ω M]
    {P : Set M} (hP : IsOpen P)
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : IsAnalyticMetricOn (IsManifold.maximalAtlas 𝓘(ℝ, E) ω M) P G) (p : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    AnalyticOnNhd ℝ (Connection.ChartBridge.Christoffel.chartChristoffel (I := 𝓘(ℝ, E)) G p i j k)
      ((chartAt E p) '' (P ∩ (chartAt E p).source)) :=
  hG.analyticOnNhd_chartChristoffel hP
    (isAnalyticCompatibleAtlas_maximalAtlas_omega M P).mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas p) i j k

end DifferentialGeometry.Geometry.Analytic

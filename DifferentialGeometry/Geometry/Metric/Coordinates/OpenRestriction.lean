module

public import DifferentialGeometry.Geometry.Bundle.TangentOpenRestriction
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Metric.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartBasisVecFiber_open
    (U : Opens M) (a x : U)
    (hx : (x : M) ∈ (chartAt H (a : M)).source)
    (i : Fin (Module.finrank ℝ E)) :
    Coordinates.Frame.chartBasisVecFiber (I := I) a i x = Coordinates.Frame.chartBasisVecFiber (I := I) (a : M) i (x : M) := by
  let _ : Nonempty U := ⟨a⟩
  have hxU : x ∈ (chartAt H a).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
    exact hx
  change (trivializationAt E (TangentSpace I (M := U)) a).symmL ℝ x (Analysis.Multilinear.Coordinates.chartModelBasis E i) =
    (trivializationAt E (TangentSpace I (M := M)) (a : M)).symmL ℝ (x : M) (Analysis.Multilinear.Coordinates.chartModelBasis E i)
  rw [TangentBundle.symmL_trivializationAt_eq_core (I := I) hxU,
    TangentBundle.symmL_trivializationAt_eq_core (I := I) hx,
    tangentCoordChange_opens (I := I) a x x hx]
  rfl

theorem chartGramMatrix_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : Opens M) [T2Space U] (a x : U)
    (hx : (x : M) ∈ (chartAt H (a : M)).source)
    (i j : Fin (Module.finrank ℝ E)) :
    chartGramMatrix (g.restrictOpen U) a x i j = chartGramMatrix g (a : M) (x : M) i j := by
  rw [chartGramMatrix_apply, chartGramMatrix_apply, SmoothRiemannianMetric.restrictOpen_inner,
    chartBasisVecFiber_open U a x hx i, chartBasisVecFiber_open U a x hx j]

end DifferentialGeometry.Geometry.Metric.Coordinates

namespace DifferentialGeometry.Geometry.Metric.Coordinates


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartGramOnE_eventuallyEq_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : Opens M) [T2Space U] (a : U)
    (i j : Fin (Module.finrank ℝ E)) :
    chartGramOnE (g.restrictOpen U) a i j =ᶠ[𝓝 (extChartAt I a a)]
      chartGramOnE g (a : M) i j := by
  let _ : Nonempty U := ⟨a⟩
  filter_upwards [extChartAt_target_mem_nhds (I := I) a] with y hy
  change chartGramMatrix (g.restrictOpen U) a ((extChartAt I a).symm y) i j =
    chartGramMatrix g (a : M) ((extChartAt I (a : M)).symm y) i j
  have hzU : (extChartAt I a).symm y ∈ (extChartAt I a).source :=
    (extChartAt I a).map_target hy
  have hzM : (((extChartAt I a).symm y : U) : M) ∈
      (chartAt H (a : M)).source := by
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at hzU
    exact hzU
  have hval : (((extChartAt I a).symm y : U) : M) =
      (extChartAt I (a : M)).symm y := by
    have hyTarget : I.symm y ∈ (chartAt H a).target := by
      have hy' : (∃ z, I z = y) ∧ I.symm y ∈ (chartAt H a).target := by
        simpa [extChartAt] using hy
      exact hy'.2
    change ((chartAt H a).symm (I.symm y) : U) =
      (chartAt H (a : M)).symm (I.symm y)
    rw [TopologicalSpace.Opens.chartAt_eq] at hyTarget ⊢
    exact OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hyTarget
  rw [← hval]
  exact chartGramMatrix_restrictOpen g U a ((extChartAt I a).symm y) hzM i j

end DifferentialGeometry.Geometry.Metric.Coordinates

namespace DifferentialGeometry.Geometry.Metric.Coordinates


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartGramOnE_restrictOpen_on_target (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [T2Space U] (p : U) {y : E}
    (hy : y ∈ (extChartAt I p).target) (i j : Fin (Module.finrank ℝ E)) :
    chartGramOnE (I := I) (g.restrictOpen (I := I) U) p i j y =
      chartGramOnE (I := I) g (p : M) i j y := by
  have hz := (extChartAt I p).map_target hy
  have hzM : (((extChartAt I p).symm y : U) : M) ∈ (chartAt H (p : M)).source := by
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at hz
    exact hz
  have hcoe : (((extChartAt I p).symm y : U) : M) =
      (extChartAt I (p : M)).symm y := by
    have hxU : (extChartAt I p).symm y ∈ (chartAt H p).source := by
      rw [← extChartAt_source (I := I) p]
      exact (extChartAt I p).map_target hy
    have hxM : (((extChartAt I p).symm y : U) : M) ∈
        (extChartAt I (p : M)).source := by
      rw [extChartAt_source]
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hxU
      exact hxU
    have hforward : (extChartAt I (p : M)) (((extChartAt I p).symm y : U) : M) = y :=
      (extChartAt I p).right_inv hy
    calc
      (((extChartAt I p).symm y : U) : M) =
          (extChartAt I (p : M)).symm
            ((extChartAt I (p : M)) (((extChartAt I p).symm y : U) : M)) :=
        ((extChartAt I (p : M)).left_inv hxM).symm
      _ = (extChartAt I (p : M)).symm y := congrArg _ hforward
  have hh := chartGramMatrix_restrictOpen (I := I) g U p ((extChartAt I p).symm y) hzM i j
  rw [hcoe] at hh
  rw [chartGramOnE_def, chartGramOnE_def]
  exact hh

end DifferentialGeometry.Geometry.Metric.Coordinates

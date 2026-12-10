module

public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Integration.Measure.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem paramDensity_extChartAt_symm (g : SmoothRiemannianMetric I M) (x : M)
    {w : E} (hw : w ∈ (extChartAt I x).target) :
    Parametric.paramDensity g (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I 1 x).symm w =
      chartDensity g x ((extChartAt I x).symm w) := by
  let Φ := (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I 1 x).symm
  have hsource : w ∈ Φ.source := hw
  have hx : Φ w ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    change (extChartAt I x).symm w ∈ (trivializationAt E (TangentSpace I) x).baseSet
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I x).map_target hw
  have hlocal : Parametric.paramChartMap x Φ =ᶠ[𝓝 w] id := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hw] with z hz
    exact (extChartAt I x).right_inv hz
  have hd : fderiv ℝ (Parametric.paramChartMap x Φ) w = ContinuousLinearMap.id ℝ E := by
    rw [hlocal.fderiv_eq]
    exact fderiv_id
  have hdet : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
  have h := Parametric.paramDensity_eq_abs_det_mul_chartDensity g x Φ hsource hx
  rw [hd, hdet, abs_one, one_mul] at h
  exact h

end DifferentialGeometry.Analysis.Integration.Measure.Chart

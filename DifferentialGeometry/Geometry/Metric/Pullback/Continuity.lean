module

public import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
public import DifferentialGeometry.Geometry.Metric.Pullback.FinitePullbackMetric

@[expose] public section

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {V E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem continuousOn_pullback_metric_coefficients_of_contMDiffOn_one
    (g : SmoothRiemannianMetric I M)
    {f : V → M} {U : Set V} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, V) I 1 f U) :
    ContinuousOn (pullbackMetricCoefficients g f) U := by
  suffices h : ContDiffOn ℝ 0 (pullbackMetricCoefficients g f) U from h.continuousOn
  intro x hx
  have h := DifferentialGeometry.Geometry.contMDiffAt_pullbackMetricCoefficients
    (I := 𝓘(ℝ, V)) (J := I) (M := V) (N := M) (n := ∞) (s := 1) (m := 0)
    g (by norm_num) (by norm_num) ((hf x hx).contMDiffAt (hU.mem_nhds hx))
  rw [contMDiffAt_totalSpace] at h
  refine (h.2.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards with y
  ext v w
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply, hom_trivializationAt_baseSet,
    TangentBundle.trivializationAt_baseSet, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
    PartialEquiv.refl_source, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_baseSet, inter_self, mem_univ,
    Trivialization.coe_linearMapAt_of_mem, Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_comp, pullbackMetricCoefficients_apply]
  change g.inner (f y) (mfderiv 𝓘(ℝ, V) I f y v) (mfderiv 𝓘(ℝ, V) I f y w) =
    g.inner (f y) (mfderiv 𝓘(ℝ, V) I f y v) (mfderiv 𝓘(ℝ, V) I f y w)
  rfl

end DifferentialGeometry.Geometry

end

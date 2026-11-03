module

public import DifferentialGeometry.Geometry.Analytic.Christoffel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Geometry

open DifferentialGeometry.Geometry.Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem christoffel_congr_of_metric_eventuallyEq {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : OpenPartialHomeomorph M E)
    (G' : SmoothRiemannianMetric 𝓘(ℝ, E) M') (e' : OpenPartialHomeomorph M' E)
    (b : Module.Basis ι ℝ E) {y : E}
    (h : ∀ ξ η : E, metricCoeff G e ξ η =ᶠ[𝓝 y] metricCoeff G' e' ξ η) (i j k : ι) :
    christoffel G e b i j k y = christoffel G' e' b i j k y := by
  have hgram : metricGram G e b y = metricGram G' e' b y := by
    ext a c
    exact (h (b a) (b c)).self_of_nhds
  unfold christoffel
  rw [hgram]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(h (b l) (b j)).fderiv_eq, (h (b l) (b i)).fderiv_eq, (h (b i) (b j)).fderiv_eq]

end Geometry
end DifferentialGeometry

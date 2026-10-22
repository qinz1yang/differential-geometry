import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteOrder
import DifferentialGeometry.Geometry.Geodesic.Convergence.FiniteMetricFlow

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

open DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem finite_geodesicFlow_tendsto_of_tendsto {r : ℕ∞} (hr : 1 ≤ r)
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    {p : ℕ → TangentBundle I M} {pInf : TangentBundle I M} (hp : Tendsto p atTop (𝓝 pInf))
    {T : ℝ} (hT : 0 ≤ T) (hdom : ∀ t ∈ Icc 0 T, (pInf, t) ∈ g.geodesicFlowDomain)
    (hdomi : ∀ i, ∀ t ∈ Icc 0 T, (p i, t) ∈ g.geodesicFlowDomain) :
    ∀ t ∈ Icc 0 T, Tendsto (fun i => g.geodesicFlow (p i) t) atTop
      (𝓝 (g.geodesicFlow pInf t)) :=
  tendsto_geodesicFlow_of_chart_C1_tendsto hr (fun _ => g) g
    (fun _ _ _ _ => MapCPConvergenceOn.const_seq _) hp hT hdom hdomi

end DifferentialGeometry.Geometry.Riemannian.Geodesic

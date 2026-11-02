import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalTubeDefs
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SliceOfOrderTangent
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Completeness
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
import DifferentialGeometry.Geometry.Exponential.NormalTube

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.FiniteSoul

section Param

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end Param

section Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_local_normalTube
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} {d : ℕ} (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) d S) {s₀ : M} (hs₀ : s₀ ∈ S) :
    ∃ U : Set M, IsOpen U ∧ ∃ ψ₀ : M → TangentBundle I M,
      ContMDiffOn I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ₀ U ∧
      ∃ δ > 0, ∀ v ∈ normalSetFinite g S, dist s₀ v.proj < δ →
        g.inner v.proj v.snd v.snd < δ ^ 2 → g.expMap v ∈ U ∧ ψ₀ (g.expMap v) = v := by
  obtain ⟨U, hU, -, ψ₀, hψ₀, δ, hδ, h⟩ :=
    DifferentialGeometry.Geometry.exists_local_normal_tube g hr hnorm hS hs₀
  exact ⟨U, hU, ψ₀, hψ₀, δ, hδ, h⟩

end Local

end DifferentialGeometry.Geometry.FiniteSoul

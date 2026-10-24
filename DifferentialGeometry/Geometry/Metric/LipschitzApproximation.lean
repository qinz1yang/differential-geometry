import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Topology.Manifold.PartitionDerivative
import DifferentialGeometry.Geometry.Metric.Approximation.SmoothGradientApproximation

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold BigOperators

namespace DifferentialGeometry.Geometry.Operator

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

theorem exists_contMDiff_approx_with_mvfderiv_bound_of_local
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (L : ℝ)
    (hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ δ : ℝ, 0 < δ → ∃ u : M → ℝ,
        ContMDiffOn I 𝓘(ℝ) ∞ u U ∧
        (∀ y ∈ U, |u y - f y| ≤ δ) ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          |mvfderiv I u y v| ≤ L * Real.sqrt (g.inner y v v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧
      (∀ x, |F x - f x| ≤ ε) ∧
      ∀ x, ∀ v : TangentSpace I x,
        |mvfderiv I F x v| ≤ (L + 1) * Real.sqrt (g.inner x v v) := by
  let _ : I.Boundaryless := ‹I.Boundaryless›
  exact DifferentialGeometry.Geometry.Metric.exists_contMDiff_approximation_with_mvfderiv_bound_of_local
    g f L (fun x => by
      obtain ⟨U, hU, hxU, hloc⟩ := hlocal x
      exact ⟨U, hU.mem_nhds hxU, hloc⟩) hε

end DifferentialGeometry.Geometry.Operator

import DifferentialGeometry.Geometry.Metric.Pullback.DerivativeNorm
import DifferentialGeometry.Topology.Manifold.ImmersionInterior
import DifferentialGeometry.Analysis.Calculus.ImplicitCurve

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry Manifold TopologicalSpace DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem local_curve {M D : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) D] [IsManifold (𝓡 3) ∞ D]
    (Θ : ℝ × M → D) (U : Opens (ℝ × M)) (hΘ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ Θ U)
    {σ1 : ℝ} {x1 : M} (hx : (σ1, x1) ∈ U)
    (hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun x => Θ (σ1, x)) x1)) :
    ∃ c : ℝ → M, c σ1 = x1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioo (σ1 - δ) (σ1 + δ),
      (σ, c σ) ∈ U ∧ Θ (σ, c σ) = Θ (σ1, x1) ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c σ := by
  exact DifferentialGeometry.Analysis.exists_smooth_curve_of_injective_partial_mfderiv
    (I := 𝓡 3) Θ U hΘ hx hinj

end DifferentialGeometry.RicciFlow.LongTime

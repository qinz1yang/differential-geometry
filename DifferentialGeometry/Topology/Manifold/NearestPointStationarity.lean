import Mathlib.Analysis.InnerProductSpace.Calculus
import DifferentialGeometry.Topology.Manifold.LocalExtrema
import DifferentialGeometry.Topology.Manifold.NearestNormalProjector
import DifferentialGeometry.Geometry.Metric.NearestPoint.NearestPointStationarity

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.MetricGeometry

theorem nearestPoint_residual_mem_normal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ} {Z : Set H}
    [ChartedSpace (Fin k → ℝ) Z]
    (hemb : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
      (Subtype.val : Z → H)) (o : H) (y : Z)
    (hmin : IsMinOn (fun w => dist o w) Z (y : H)) :
    o - (y : H) ∈ (actualZeroSetTangentSpace k Z y)ᗮ :=
  DifferentialGeometry.Geometry.Metric.NearestPoint.nearestPoint_residual_mem_normalSpace
    hemb o y hmin

theorem nearestMap_residual_mem_normal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ} {Z : Set H}
    [ChartedSpace (Fin k → ℝ) Z] (Ω : TopologicalSpace.Opens H)
    (p : C^∞⟮𝓘(ℝ, H), Ω; 𝓘(ℝ, Fin k → ℝ), Z⟯)
    (hemb : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
      (Subtype.val : Z → H))
    (hnearest : ∀ z : Ω, IsMinOn (fun y => dist (z : H) y) Z (p z : H))
    (z : Ω) : (z : H) - (p z : H) ∈ (actualZeroSetTangentSpace k Z (p z))ᗮ :=
  nearestPoint_residual_mem_normal hemb z (p z) (hnearest z)

end DifferentialGeometry.MetricGeometry

import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyL1Standard
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SolidTorus

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

structure ModelCycleNormalForm (len : ℕ) (ε : ℝ) extends
    CycleNormalForm (𝓡 3) SphereCarrier.{u} len ε solidTorusSet.{u} where
  ballChart : Fin len →
    PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) SphereCarrier.{u} ∞
  ballChart_source : ∀ k, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ (ballChart k).source
  ballChart_eq : ∀ k x, ball k x = ballChart k (x : EuclideanSpace ℝ (Fin 3))
  handleChart : Fin len → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3)
    (EuclideanSpace ℝ (Fin 2) × ℝ) SphereCarrier.{u} ∞
  handleChart_source : ∀ k, {q : EuclideanSpace ℝ (Fin 2) × ℝ | ‖q.1‖ ≤ 1 ∧ q.2 ∈ Icc (0 : ℝ) 1} ⊆
    (handleChart k).source
  handleChart_eq : ∀ k (q : ClosedCell 2 × Icc (0 : ℝ) 1),
    handle k q = handleChart k ((q.1 : EuclideanSpace ℝ (Fin 2)), (q.2 : ℝ))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

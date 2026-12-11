module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Boundary
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens

@[expose] public section

noncomputable section

open Set _root_.Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.Manifold

universe u

abbrev CapCore.ThreeSpaceModel := Background.ThreeModel

structure ProjectivePresentation
    (Z : Type*) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] where
  quotient : Sphere 3 → Z
  smooth : ContMDiff (𝓡 3) CapCore.ThreeSpaceModel ∞ quotient
  onto : Function.Surjective quotient
  fibers : ∀ a b : Sphere 3,
    quotient a = quotient b ↔ a = b ∨ (a : EuclideanSpace ℝ (Fin 4)) = -(b : EuclideanSpace ℝ (Fin 4))
  local_diffeo : ∀ a, Function.Bijective (mfderiv (𝓡 3) CapCore.ThreeSpaceModel quotient a)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

inductive CapCore (X : Set M) : Type (u + 1)
  | ball (F : PartialDiffeomorph _root_.DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel _root_.DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace M ∞)
      (contains : Metric.closedBall (0 : ThreeSpace) 1 ⊆ F.source)
      (image_eq : F '' Metric.closedBall (0 : ThreeSpace) 1 = X) : CapCore X
  | projective (Z : Type u) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
      [IsManifold _root_.DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Z] [T2Space Z] [CompactSpace Z]
      (presentation : ProjectivePresentation Z)
      (ball : PartialDiffeomorph _root_.DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel _root_.DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace Z ∞)
      (contains_ball : Metric.closedBall (0 : ThreeSpace) 2 ⊆ ball.source)
      (F : PartialDiffeomorph _root_.DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel _root_.DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z M ∞)
      (contains : (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ ⊆ F.source)
      (image_eq : F '' (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ = X) : CapCore X

end DifferentialGeometry.Topology.ThreeManifold

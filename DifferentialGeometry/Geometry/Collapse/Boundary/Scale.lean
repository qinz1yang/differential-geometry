module

public import DifferentialGeometry.Geometry.Boundary.InteriorCompletion
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}

structure BoundaryScale (W : CompactCarrier.{0})
    (g : SmoothRiemannianMetric W.model W.Carrier) (w Λ : ℝ) where
  rho : W.Carrier → ℝ
  rho_pos : ∀ p, 0 < rho p
  smooth : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ rho
  lipschitz : ∀ x y,
    ENNReal.ofReal |rho x - rho y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y
  volume_sandwich : ∀ p,
    Comparison.Volume.firstVolumeScale g p w / 2 < rho p ∧
      rho p < 2 * Comparison.Volume.firstVolumeScale g p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))

def boundaryScaleIndexLower (g : SmoothRiemannianMetric W.model W.Carrier)
    (rho : W.Carrier → ℝ) (n : ℕ) : Prop :=
  ∀ p, 0 < distanceToBoundary W g p →
    (n : ℝ) * (distanceToBoundary W g p).toReal /
        ((distanceToBoundary W g p).toReal + 3) <
      (distanceToBoundary W g p).toReal / rho p

end DifferentialGeometry.Geometry.Collapse

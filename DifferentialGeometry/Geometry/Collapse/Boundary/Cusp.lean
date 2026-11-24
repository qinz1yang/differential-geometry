module

public import DifferentialGeometry.Geometry.Collapse.Boundary.Scale
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier} {w₀ ε : ℝ}

def boundaryScaleCuspBound (β : ℕ → ℝ)
    (P : BoundaryCollar W g K A w₀ ε) (rho : W.Carrier → ℝ) : Prop :=
  ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
    rho ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000

def boundaryCuspSmallRadius (δn w Λ : ℝ)
    (P : BoundaryCollar W g K A w₀ ε) (rho : W.Carrier → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    1000 * δn ^ 2 <
      w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
    ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      rho ((P.cusp.collar i).toFun q) < r

end DifferentialGeometry.Geometry.Collapse

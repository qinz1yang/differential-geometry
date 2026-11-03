module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowThresholds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorOrientation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Rim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem memberRowReady_of_tailIndex {Θ : BoundaryParameterThresholds}
    (E : BoundaryEarlyOver Θ) {n₀ m : ℕ} (hn₀ : 32 * (1000000 * E.Δ) ≤ (n₀ : ℝ))
    (hm : n₀ ≤ m) : MemberRowReady E m := by
  refine ⟨hn₀.trans ?_⟩
  have h1 : (n₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact h1.trans h2

theorem exists_member_orientation (W : CompactCarrier.{0}) :
    Nonempty (ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3) :=
  nonempty_interiorOrientation W

attribute [local instance] BoundaryStandingSequence.conn

end DifferentialGeometry.Geometry.Collapse

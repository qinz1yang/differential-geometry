import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberLabelledCertificateHB
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorOrientation
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryProductBridgeConsumerHB

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

theorem memberRowReady_of_tailIndex_HB {Θ : BoundaryProducerThresholds_BSTD1}
    (E : BoundaryEarlyOver_BSTD1 Θ) {n₀ m : ℕ} (hn₀ : 32 * (1000000 * E.Δ) ≤ (n₀ : ℝ))
    (hm : n₀ ≤ m) : MemberRowReady_RNUM E m := by
  refine ⟨hn₀.trans ?_⟩
  have h1 : (n₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact h1.trans h2

theorem exists_member_orientation_HB (W : CompactCarrier.{0}) :
    Nonempty (ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3) :=
  nonempty_interiorOrientation_BDRY5 W

attribute [local instance] BoundaryStandingSequence_BSTD1.conn

end DifferentialGeometry.Geometry.Collapse

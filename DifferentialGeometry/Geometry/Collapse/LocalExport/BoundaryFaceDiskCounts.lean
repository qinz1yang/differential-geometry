module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem CompactSlimChoice.counts {Bs : Bases C}
    (Kc : CompactSlimChoice Bs) :
    ∀ x ∈ frontier Kc.M₂, ∀ P : Surface.EmbeddedFacePartition
        (connectedComponentIn (frontier Kc.M₂) x),
      (Nonempty (connectedComponentIn (frontier Kc.M₂) x ≃ₜ SphereTwo) → P.diskCount = 2) ∧
        (Nonempty (connectedComponentIn (frontier Kc.M₂) x ≃ₜ Circle × Circle) →
          P.diskCount = 0) :=
  fun _ _ P => ⟨fun ⟨φ⟩ => P.diskCount_eq_two_of_sphere φ, fun ⟨φ⟩ => P.diskCount_eq_zero_of_torus φ⟩

theorem Decomposition.counts_dec (dec : Decomposition C) :
    ∀ x ∈ frontier dec.slim.M₂, ∀ P : Surface.EmbeddedFacePartition
        (connectedComponentIn (frontier dec.slim.M₂) x),
      (Nonempty (connectedComponentIn (frontier dec.slim.M₂) x ≃ₜ SphereTwo) → P.diskCount = 2) ∧
        (Nonempty (connectedComponentIn (frontier dec.slim.M₂) x ≃ₜ Circle × Circle) →
          P.diskCount = 0) :=
  dec.slim.counts

end DifferentialGeometry.Geometry.Collapse

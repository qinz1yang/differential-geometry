module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCompactSlimBundle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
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

theorem BoundaryDecomposition.slim_piece_eq_iUnion_fibre_and_isCompact (dec : BoundaryDecomposition C) :
    dec.slim.piece = ⋃ y ∈ dec.slim.K₃ ∩ dec.bases.slimBaseDomain dec.zero,
        dec.bases.fibre 2 y ∧
      C.stageMap 2 '' dec.slim.piece = dec.slim.K₃ ∩ dec.bases.slimBaseDomain dec.zero ∧
      IsCompact dec.slim.piece :=
  ⟨dec.slim.piece_eq_iUnion_fibre (Bs := dec.bases) (ZC := dec.zero),
    dec.slim.stageMap_image_piece (Bs := dec.bases) (ZC := dec.zero),
    dec.slim.isCompact_piece (Bs := dec.bases) (ZC := dec.zero)⟩

end DifferentialGeometry.Geometry.Collapse

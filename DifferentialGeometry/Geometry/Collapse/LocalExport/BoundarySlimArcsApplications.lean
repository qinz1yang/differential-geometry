module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcsFromIntervals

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
    δn n B oM} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace Decomposition

variable {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} (dec : Decomposition C)

theorem slimStage_relOpen_dec :
    ∀ U ⊆ dec.bases.source 2, IsOpen U → ∃ O : Set (BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧ O ∩ dec.bases.base 2 = C.stageMap 2 '' U :=
  dec.fibres.slimStage_relOpen

theorem slimPiece_regular_dec
    (hreg : dec.slim.K₃ ∩ dec.bases.slimBaseDomain ⊆
      closure (relInterior (dec.bases.base 2) (dec.slim.K₃ ∩ dec.bases.slimBaseDomain))) :
    closure (interior dec.slim.piece) = dec.slim.piece :=
  dec.zero.slimPiece_regular dec.fibres dec.slim.isCompact_K₃
    (iUnion_subset fun k => dec.slim.arc_subset_base k) hreg

end Decomposition

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)

theorem emptySlimChartIntervals_arcs :
    ∃ Kc : CompactSlimChoice (C.emptyBases hc hF),
      Kc.K₃ = (C.emptySlimChartIntervals hc hF (C.emptySlimAtlas hc hF)).K₃ ∧
      Kc.piece = (C.emptyBases hc hF).slimPieceOf
        (C.emptySlimChartIntervals hc hF (C.emptySlimAtlas hc hF)).K₃ :=
  exists_compactSlimChoice_of_intervals (C.emptyWholeFiberSpec hc hF)
    (C.emptySlimChartIntervals hc hF (C.emptySlimAtlas hc hF))

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

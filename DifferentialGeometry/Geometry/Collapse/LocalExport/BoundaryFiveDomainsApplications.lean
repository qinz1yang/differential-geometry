module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryFiveDomains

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
    δn n B oM}

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)
  (hz0 : letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    S.family.zero.centres = ∅)

theorem emptyDecomposition_five_domains_cover_and_disjoint :
    (C.emptyInitialCores hz0).union ∪ C.cuspCores ∪
        (C.emptyBoundarySlimChoice hc hF hz0).piece ∪ (C.emptyBoundarySlimChoice hc hF hz0).edgePiece ∪
        (C.emptyBoundarySlimChoice hc hF hz0).remainder = univ ∧
      Disjoint (interior ((C.emptyInitialCores hz0).union ∪ C.cuspCores))
        (interior (C.emptyBoundarySlimChoice hc hF hz0).piece) ∧
      Disjoint (interior (C.emptyBoundarySlimChoice hc hF hz0).edgePiece)
        (interior (C.emptyBoundarySlimChoice hc hF hz0).remainder) :=
  ⟨(C.emptyBoundarySlimChoice hc hF hz0).five_domains_cover,
    (BoundaryCompactSlimChoice.five_domains_interiors_pairwise_disjoint
      (Z := C.emptyInitialCoresSat hc hF hz0) (C.emptyBoundarySlimChoice hc hF hz0)).1,
    (C.emptyBoundarySlimChoice hc hF hz0).disjoint_interior_edgePiece_remainder⟩

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

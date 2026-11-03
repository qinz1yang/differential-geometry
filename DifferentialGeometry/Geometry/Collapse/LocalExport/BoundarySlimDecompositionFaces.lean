module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutFaces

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

theorem Decomposition.faces_slim {Φ : BoundaryInteriorSlots S}
    {D : BoundaryAugmentedData S Φ} {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    (dec : Decomposition C) :
    (dec.bases.slimPieceOf dec.slim.K₃ ∩ dec.bases.M₂Of dec.slim.K₃ =
        frontier (dec.bases.slimPieceOf dec.slim.K₃) \ frontier C.zeroDomainCuspCoreInteriorComplement ∧
      frontier (dec.bases.M₂Of dec.slim.K₃) =
        (frontier C.zeroDomainCuspCoreInteriorComplement \ dec.bases.slimPieceOf dec.slim.K₃) ∪
          (frontier (dec.bases.slimPieceOf dec.slim.K₃) \ frontier C.zeroDomainCuspCoreInteriorComplement) ∧
      Disjoint (frontier C.zeroDomainCuspCoreInteriorComplement \ dec.bases.slimPieceOf dec.slim.K₃)
        (frontier (dec.bases.slimPieceOf dec.slim.K₃) \ frontier C.zeroDomainCuspCoreInteriorComplement)) ∧
    ∀ Y ⊆ dec.bases.base 2, IsCompact Y → Y.Nonempty →
      ¬ ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
        IsOpen O ∧ O ∩ dec.bases.base 2 = Y :=
  ⟨slimCut_faces dec.zero dec.slim.slimCut, fun _ hY hYc hYne =>
    dec.bases.no_closed_slimBase_component dec.fibres hY hYc hYne⟩

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)

theorem emptyDecomposition_faces
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) :
    (C.emptyBases hc hF).slimPieceOf ∅ ∩ (C.emptyBases hc hF).M₂Of ∅ =
      frontier ((C.emptyBases hc hF).slimPieceOf ∅) \ frontier C.zeroDomainCuspCoreInteriorComplement :=
  (slimCut_faces (C.emptyZeroDomains hc hF hz0) (C.emptySlimCut hc hF)).1

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryNeighbourFrontierOBDe
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRemovalOBDe
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageNewEndOBDe

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section FrontierM2

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryGaf02ChainE

variable (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionV2b C.toChain} {zc : BoundaryZeroCuspExit74b C.toChain dec}
  (P : BoundaryStageGeometry74b zc) (R : StageCutRows74 P.stageGeometry P.cut)

include C in
theorem hfree_of_fibre
    (hexp : ∀ e : R.slimPieces.NewEnd, ∃ y : BoundaryAmbient S.IntTag
        (Fin S.packet.cusp.count),
      y ∉ C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2) ∧
        R.slimPieces.endSet e.1 ⊆ dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y}) :
    ∀ e : R.slimPieces.NewEnd, ∀ x ∈ R.slimPieces.endSet e.1,
      x ∉ frontier (regionM1 P.stageGeometry.zero P.stageGeometry.cusp) := by
  intro e x hx hxf
  obtain ⟨y, hy, hsub⟩ := hexp e
  obtain ⟨hxX, hxy⟩ := hsub hx
  have hxf' : x ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := by
    have h := C.regionM1_eq zc
    rw [← h]
    exact hxf
  exact hy ⟨x, ⟨hxf', hxX⟩, hxy⟩

include C in
theorem slim_M2_rows (geom : BoundaryGeometricExports74b C.toChain dec)
    (cov : CutCoverFacts74 P.stageGeometry P.cut)
    (hfree : ∀ e : R.slimPieces.NewEnd, ∀ x ∈ R.slimPieces.endSet e.1,
      x ∉ frontier (regionM1 P.stageGeometry.zero P.stageGeometry.cusp)) :
    P.cut.slimSet ∩ P.cut.M₂ = ⋃ e : R.slimPieces.NewEnd, R.slimPieces.endSet e.1 :=
  slim R cov (C.hKR geom P) hfree

include C in
theorem frontier_M₂_rows (geom : BoundaryGeometricExports74b C.toChain dec)
    (cov : CutCoverFacts74 P.stageGeometry P.cut)
    (hfree : ∀ e : R.slimPieces.NewEnd, ∀ x ∈ R.slimPieces.endSet e.1,
      x ∉ frontier (regionM1 P.stageGeometry.zero P.stageGeometry.cusp))
    (hend : ∀ x ∈ P.cut.slimSet ∩ frontier (regionM1 P.stageGeometry.zero P.stageGeometry.cusp),
      ∃ e F', R.slimPieces.endKind e = some F' ∧ x ∈ R.slimPieces.endSet e) :
    frontier P.cut.M₂ = R.slimPieces.boundaryM2 :=
  frontier_M₂ R cov (C.hKR geom P) hfree
    (hshare_of_ends R cov (C.neighbourSet_subset_frontier zc geom) hend)
    (C.neighbourSet_subset_frontier zc geom) (C.frontier_subset_neighbours zc geom)

end BoundaryGaf02ChainE

end FrontierM2

end DifferentialGeometry.Geometry.Collapse

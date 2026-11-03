module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesChartRecord
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCoreExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParentExistence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem exists_baseChartCover_of_isEmpty [IsEmpty S.CircleIdx] [IsEmpty S.EdgeIdx]
    [IsEmpty S.SlimIdx] :
    ∃ (σc : S.CircleIdx → ℝ² →
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (σe : S.EdgeIdx → ℝ →
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (σs : S.SlimIdx → ℝ →
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      BoundaryBaseChartCover C σc σe σs := by
  have hsrc : ∀ st, C.baseSource st = ∅ := fun st => C.baseSource_eq_empty_of_isEmpty st
  have hset : ∀ st, C.baseSet st = ∅ := fun st => by
    unfold baseSet
    rw [hsrc st, Set.image_empty]
  have hO : ∀ st, S.ratioSet st = ∅ := fun st => by
    fin_cases st
    · exact Set.iUnion_of_empty _
    · exact Set.iUnion_of_empty _
    · exact Set.iUnion_of_empty _
  have hnat : ∀ st, C.markedPatchUnion st = ∅ := fun st => by
    fin_cases st
    · exact Set.iUnion_of_empty _
    · exact Set.iUnion_of_empty _
    · exact Set.iUnion_of_empty _
  have hbig : ∀ st, C.laterMarkedPatch st = ∅ := fun st => by
    unfold laterMarkedPatch
    rw [hnat st, Set.image_empty]
  have hU : C.edgeParentSet = ∅ := by
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    have h1 : C.toChain.stageMap 1 p ∈ S.ratioSet 1 := hp.1
    rw [hO 1] at h1
    exact h1
  have hemb : ∀ st, IsEmbedding (fun x : C.toChain.nativeStageMap st '' C.baseSource st =>
      C.toChain.later st x) := fun st => by
    have hE : IsEmpty ↥(C.toChain.nativeStageMap st '' C.baseSource st) := by
      rw [hsrc st, Set.image_empty]
      exact inferInstance
    exact Topology.IsEmbedding.of_subsingleton _
  refine ⟨fun i _ => isEmptyElim i, fun i _ => isEmptyElim i, fun i _ => isEmptyElim i, ?_⟩
  exact
    { base_eq := fun st => by rw [hset st, hO st, Set.inter_empty]
      circle_smooth := fun i => isEmptyElim i
      circle_mem := fun i => isEmptyElim i
      circle_inv := fun i => isEmptyElim i
      circle_cover := (le_of_eq (hbig 0)).trans (Set.empty_subset _)
      edge_smooth := fun i => isEmptyElim i
      edge_mem := fun i => isEmptyElim i
      edge_inv := fun i => isEmptyElim i
      edge_cover := (le_of_eq (hbig 1)).trans (Set.empty_subset _)
      slim_smooth := fun i => isEmptyElim i
      slim_mem := fun i => isEmptyElim i
      slim_inv := fun i => isEmptyElim i
      slim_cover := (le_of_eq (hbig 2)).trans (Set.empty_subset _)
      later_isEmbedding := hemb
      edgeParent_sub := (le_of_eq hU).trans (Set.empty_subset _) }

include C in
theorem exists_bases_of_baseChartCover (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    {σc' : S.CircleIdx → ℝ² →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    {σe : S.EdgeIdx → ℝ →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    {σs' : S.SlimIdx → ℝ →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hspec : BoundaryBaseChartCover C σc' σe σs') :
    Nonempty (Bases C.toChain) := by
  obtain ⟨sp⟩ := C.nonempty_boundaryLaterSplit_of_later_isEmbedding hspec.later_isEmbedding
  obtain ⟨par⟩ := C.nonempty_boundaryEdgeParent_of_basesCore hβ2 hγ hσ hb hc hC hε0 hε hγc hγc1 hβc1
    hspec.edgeParent_sub
  exact ⟨{ toBoundaryStageBasesCore := C.basesCore hβ2 hγ hσ hb
           split := sp
           parent := par }⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

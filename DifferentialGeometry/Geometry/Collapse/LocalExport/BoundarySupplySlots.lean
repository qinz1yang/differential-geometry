module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlot
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageNativeOutput

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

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

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def isSlimEdgeOrZero : S.IntTag → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def isSlimOrZero : S.IntTag → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def stageTags : Fin 3 → Finset S.IntTag :=
  ![Finset.univ, Finset.univ.filter fun t => S.isSlimEdgeOrZero t = true,
    Finset.univ.filter fun t => S.isSlimOrZero t = true]

variable {S} in
theorem mem_stageTags_one {t : S.IntTag} :
    t ∈ S.stageTags 1 ↔ S.isSlimEdgeOrZero t = true := by
  change t ∈ Finset.univ.filter _ ↔ _
  simp

variable {S} in
theorem mem_stageTags_two {t : S.IntTag} :
    t ∈ S.stageTags 2 ↔ S.isSlimOrZero t = true := by
  change t ∈ Finset.univ.filter _ ↔ _
  simp

theorem stageTags_two_subset_one : S.stageTags 2 ⊆ S.stageTags 1 := by
  intro t ht
  have ht' := mem_stageTags_two.mp ht
  refine mem_stageTags_one.mpr ?_
  rcases t with t | t | t | t | t <;> simp_all [isSlimEdgeOrZero, isSlimOrZero]

theorem scaleTag_notMem_stageTags {st : Fin 3} (hst : st ≠ 0) :
    S.scaleTag ∉ S.stageTags st := by
  fin_cases st
  · exact absurd rfl hst
  · exact fun h => absurd (mem_stageTags_one.mp h) (by simp [isSlimEdgeOrZero])
  · exact fun h => absurd (mem_stageTags_two.mp h) (by simp [isSlimOrZero])

theorem edgeTag_notMem_stageTags {st : Fin 3} (hst : st ≠ 0) :
    S.edgeTag ∉ S.stageTags st := by
  fin_cases st
  · exact absurd rfl hst
  · exact fun h => absurd (mem_stageTags_one.mp h) (by simp [isSlimEdgeOrZero])
  · exact fun h => absurd (mem_stageTags_two.mp h) (by simp [isSlimOrZero])

theorem circleTag_notMem_stageTags {st : Fin 3} (hst : st ≠ 0)
    (j : S.CircleIdx) : (.inl j : S.IntTag) ∉ S.stageTags st := by
  fin_cases st
  · exact absurd rfl hst
  · exact fun h => absurd (mem_stageTags_one.mp h) (by simp [isSlimEdgeOrZero])
  · exact fun h => absurd (mem_stageTags_two.mp h) (by simp [isSlimOrZero])

theorem edgeBTag_notMem_stageTags_two (j : S.EdgeIdx) :
    (.inr (.inr (.inl j)) : S.IntTag) ∉ S.stageTags 2 :=
  fun h => absurd (mem_stageTags_two.mp h) (by simp [isSlimOrZero])

theorem slimTag_mem_stageTags (st : Fin 3) (j : S.SlimIdx) :
    (.inr (.inl j) : S.IntTag) ∈ S.stageTags st := by
  refine Fin.cases ?_
    (fun i => Fin.cases ?_ (fun k => Fin.cases ?_ (fun q => Fin.elim0 q) k) i) st
  · exact Finset.mem_univ _
  · exact mem_stageTags_one.mpr rfl
  · exact mem_stageTags_two.mpr rfl

end BoundarySupplyCore

def actualSlots (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr
    e T V vs ζ Λz θ W g δn n B oM) : BoundaryInteriorSlots S where
  stageTags := S.stageTags
  stageCore := fun st =>
    ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore7 m
  stageEnlargement := fun st =>
    ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore8 m
  cutoff := ![S.cutoffZero, S.cutoffOne, S.cutoffTwo]

section Slot

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem actualSlots_stageCore (st : Fin 3) :
    (actualSlots S).stageCore st =
      ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore7 m :=
  rfl

theorem actualSlots_stageEnlargement (st : Fin 3) :
    (actualSlots S).stageEnlargement st =
      ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore8 m :=
  rfl

theorem actualSlots_stageTags : (actualSlots S).stageTags = S.stageTags :=
  rfl

theorem actualSlots_cutoff :
    (actualSlots S).cutoff 0 = S.cutoffZero ∧
      (actualSlots S).cutoff 1 = S.cutoffOne ∧
      (actualSlots S).cutoff 2 = S.cutoffTwo :=
  ⟨rfl, rfl, rfl⟩

theorem actualSlots_eq_cores :
    (actualSlots S).stageCore = (markerStageSlotsWithScale S).stageCore ∧
      (actualSlots S).stageEnlargement = (markerStageSlotsWithScale S).stageEnlargement ∧
      (actualSlots S).cutoff = (markerStageSlotsWithScale S).cutoff :=
  ⟨rfl, rfl, rfl⟩

theorem actualSlots_cloud_subset (hΔ : 0 ≤ Δ) (st : Fin 3) :
    (actualSlots S).stageCore st ⊆ (actualSlots S).stageEnlargement st :=
  markerStageSlotsWithScale_stageCore_subset_stageEnlargement S hΔ st

theorem actualSlots_stageCloud_subset (hΔ : 0 ≤ Δ) (st : Fin 3) :
    (actualSlots S).stageCloud st ⊆ (actualSlots S).stageCloudEnlarged st :=
  Set.image_mono (actualSlots_cloud_subset S hΔ st)

theorem actualSlots_scale_kept :
    S.scaleTag ∈ (actualSlots S).stageTags 0 :=
  Finset.mem_univ _

theorem mem_actualSlots_stageCore_circle {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 0)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 200 * S.rho j)
    (hη : ‖S.circleEta j q‖ ≤ 7) : q ∈ (actualSlots S).stageCore 0 :=
  mem_markerStageSlotsWithScale_stageCore_circle S hj hd hη

theorem mem_actualSlots_stageCore_edge {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 1)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 100 * Δ * S.rho j)
    (hη : |S.edgeEta j q| ≤ 7 * Δ) (ht : S.edgeHeightRaw q ≤ 7 * Δ) :
    q ∈ (actualSlots S).stageCore 1 :=
  mem_markerStageSlotsWithScale_stageCore_edge S hj hd hη ht

theorem mem_actualSlots_stageCore_slim {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 2)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 1000000 * Δ * S.rho j)
    (hη : |S.slimEta j q| ≤ 7 * (100000 * Δ)) : q ∈ (actualSlots S).stageCore 2 :=
  mem_markerStageSlotsWithScale_stageCore_slim S hj hd hη

theorem actualSlots_eq_empty_of_stageCentres {st : Fin 3}
    (h : S.stageCentres st = ∅) :
    (actualSlots S).stageCore st = ∅ ∧
      (actualSlots S).stageEnlargement st = ∅ :=
  markerStageSlotsWithScale_eq_empty_of_stageCentres S h

def actualSlots_inactiveSlot {D : BoundaryAugmentedData S (actualSlots S)}
    {st : Fin 3} (h : S.stageCentres st = ∅) (Kj : ℕ) (Ξ sg cw : ℝ) :
    BoundaryStageSlot D st Kj Ξ sg cw :=
  .inactive (actualSlots_eq_empty_of_stageCentres S h).1
    (actualSlots_eq_empty_of_stageCentres S h).2

theorem slimVector_stageProj (st : Fin 3) (j : S.SlimIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.slimVector j ((actualSlots S).stageProj st y) = S.slimVector j y := by
  have hmem : (Sum.inl (.inr (.inl j)) : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug st :=
    Finset.inl_mem_disjSum.mpr (S.slimTag_mem_stageTags st j)
  simp only [BoundarySupplyCore.slimVector, blockVectorCLM_apply,
    BoundaryInteriorSlots.stageProj, blockRestrict_apply, hmem, ite_true]

theorem slimMarker_stageProj (st : Fin 3) (j : S.SlimIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.slimMarker j ((actualSlots S).stageProj st y) = S.slimMarker j y := by
  have hmem : (Sum.inl (.inr (.inl j)) : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug st :=
    Finset.inl_mem_disjSum.mpr (S.slimTag_mem_stageTags st j)
  exact blockMarkerCLM_blockRestrict _ hmem y

theorem cutoffTwo_stageProj (st : Fin 3)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.cutoffTwo ((actualSlots S).stageProj st y) = S.cutoffTwo y := by
  simp only [BoundarySupplyCore.cutoffTwo, cfsUniformAxisCutoff, cfsAxisGate,
    slimVector_stageProj, slimMarker_stageProj]

end Slot

end DifferentialGeometry.Geometry.Collapse

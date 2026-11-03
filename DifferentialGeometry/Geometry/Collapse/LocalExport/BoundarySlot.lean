module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpec
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceChain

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

def isStageOneTag : S.IntTag → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr t))) => !t

def isStageTwoTag : S.IntTag → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr t))) => !t

def stageTagsWithScale : Fin 3 → Finset S.IntTag :=
  ![Finset.univ, Finset.univ.filter fun t => S.isStageOneTag t = true,
    Finset.univ.filter fun t => S.isStageTwoTag t = true]

theorem scaleTag_mem_stageTags (st : Fin 3) : S.scaleTag ∈ S.stageTagsWithScale st := by
  fin_cases st
  · exact Finset.mem_univ _
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

def markerCore8 (m : S.MarkerIdx) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  match m with
  | .inl j => {p | dist p j.1 < 200 * S.rho j.1 ∧ ‖S.circleEta j.1 p‖ ≤ 8}
  | .inr (.inl j) => {p | dist p j.1 < 1000000 * Δ * S.rho j.1 ∧
      |S.slimEta j.1 p| ≤ 8 * (100000 * Δ)}
  | .inr (.inr j) => {p | dist p j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta j.1 p| ≤ 8 * Δ ∧
      S.edgeHeightRaw p ≤ 8 * Δ}

theorem markerCore7_subset_markerCore8 (hΔ : 0 ≤ Δ) (m : S.MarkerIdx) :
    S.markerCore7 m ⊆ S.markerCore8 m := by
  rcases m with j | j | j
  · rintro p ⟨h1, h2⟩
    exact ⟨h1, h2.trans (by norm_num)⟩
  · rintro p ⟨h1, h2⟩
    exact ⟨h1, h2.trans (by nlinarith)⟩
  · rintro p ⟨h1, h2, h3⟩
    exact ⟨h1, h2.trans (by nlinarith), h3.trans (by nlinarith)⟩

abbrev CircleIdx : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.circle.finite_centres.toFinset

abbrev SlimIdx : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.slim.finite_centres.toFinset

abbrev EdgeIdx : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.edgeB.finite_centres.toFinset

def circleVector (j : S.CircleIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) (Sum.inl (.inl j))

def circleMarker (j : S.CircleIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) (Sum.inl (.inl j))

def edgeVector (j : S.EdgeIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl (.inr (.inr (.inl j))))

def edgeMarker (j : S.EdgeIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl (.inr (.inr (.inl j))))

def slimVector (j : S.SlimIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl (.inr (.inl j)))

def slimMarker (j : S.SlimIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl (.inr (.inl j)))

def heightVector :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl S.edgeTag)

def heightMarker :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl S.edgeTag)

def cutoffZero : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ :=
  markerLocalitySourceCutoff edgeTransition
    (fun j : S.CircleIdx => S.rho j.1) S.circleVector
    S.circleMarker

def cutoffOne : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ :=
  cfsBufferedEdgeCutoff edgeTransition Δ
    (fun j : S.EdgeIdx => S.rho j.1) S.edgeVector
    S.edgeMarker S.scaleMarker S.heightVector S.heightMarker

def cutoffTwo : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ :=
  cfsUniformAxisCutoff edgeTransition (10 ^ 5 * Δ)
    (fun j : S.SlimIdx => S.rho j.1) S.slimVector
    S.slimMarker

end BoundarySupplyCore

def markerStageSlotsWithScale (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz θ W g δn n B oM) : BoundaryInteriorSlots S where
  stageTags := S.stageTagsWithScale
  stageCore := fun st =>
    ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore7 m
  stageEnlargement := fun st =>
    ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore8 m
  cutoff := ![S.cutoffZero, S.cutoffOne, S.cutoffTwo]

section Slot

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem markerStageSlotsWithScale_stageCore (st : Fin 3) :
    (markerStageSlotsWithScale S).stageCore st =
      ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore7 m :=
  rfl

theorem markerStageSlotsWithScale_stageEnlargement (st : Fin 3) :
    (markerStageSlotsWithScale S).stageEnlargement st =
      ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore8 m :=
  rfl

theorem markerStageSlotsWithScale_stageTags : (markerStageSlotsWithScale S).stageTags = S.stageTagsWithScale :=
  rfl

theorem markerStageSlotsWithScale_cutoff :
    (markerStageSlotsWithScale S).cutoff 0 = S.cutoffZero ∧
      (markerStageSlotsWithScale S).cutoff 1 = S.cutoffOne ∧
      (markerStageSlotsWithScale S).cutoff 2 = S.cutoffTwo :=
  ⟨rfl, rfl, rfl⟩

theorem markerStageSlotsWithScale_stageCore_subset_stageEnlargement (hΔ : 0 ≤ Δ) (st : Fin 3) :
    (markerStageSlotsWithScale S).stageCore st ⊆ (markerStageSlotsWithScale S).stageEnlargement st :=
  biUnion_mono subset_rfl fun m _ => S.markerCore7_subset_markerCore8 hΔ m

theorem scaleTag_mem_markerStageSlotsWithScale_stageTags (st : Fin 3) :
    S.scaleTag ∈ (markerStageSlotsWithScale S).stageTags st :=
  S.scaleTag_mem_stageTags st

theorem markerCore7_subset_actualSlots_stageCore (m : S.MarkerIdx) :
    S.markerCore7 m ⊆ (markerStageSlotsWithScale S).stageCore (S.markerStage m) :=
  subset_biUnion_of_mem (u := S.markerCore7) (show m ∈ {m' : S.MarkerIdx |
    S.markerStage m' = S.markerStage m} from rfl)

theorem mem_markerStageSlotsWithScale_stageCore_circle {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 0)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 200 * S.rho j)
    (hη : ‖S.circleEta j q‖ ≤ 7) : q ∈ (markerStageSlotsWithScale S).stageCore 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.circle.centres := hj
  exact markerCore7_subset_actualSlots_stageCore S
    (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩) ⟨hd, hη⟩

theorem mem_markerStageSlotsWithScale_stageCore_edge {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 1)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 100 * Δ * S.rho j)
    (hη : |S.edgeEta j q| ≤ 7 * Δ) (ht : S.edgeHeightRaw q ≤ 7 * Δ) :
    q ∈ (markerStageSlotsWithScale S).stageCore 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.edgeB.centres := hj
  exact markerCore7_subset_actualSlots_stageCore S
    (.inr (.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩)) ⟨hd, hη, ht⟩

theorem mem_markerStageSlotsWithScale_stageCore_slim {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 2)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 1000000 * Δ * S.rho j)
    (hη : |S.slimEta j q| ≤ 7 * (100000 * Δ)) : q ∈ (markerStageSlotsWithScale S).stageCore 2 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.slim.centres := hj
  exact markerCore7_subset_actualSlots_stageCore S
    (.inr (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩)) ⟨hd, hη⟩

theorem stageProj_mem_actualSlots_stageCloud_circle {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 0)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 200 * S.rho j)
    (hη : ‖S.circleEta j q‖ ≤ 7) :
    (markerStageSlotsWithScale S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
      (markerStageSlotsWithScale S).stageCloud 0 :=
  ⟨q, mem_markerStageSlotsWithScale_stageCore_circle S hj hd hη, rfl⟩

theorem markerCentre_mem_stageCentres (m : S.MarkerIdx) :
    S.markerCentre m ∈ S.stageCentres (S.markerStage m) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  rcases m with j | j | j
  · exact (Set.Finite.mem_toFinset _).mp j.2
  · exact (Set.Finite.mem_toFinset _).mp j.2
  · exact (Set.Finite.mem_toFinset _).mp j.2

theorem markerStageSlotsWithScale_eq_empty_of_stageCentres {st : Fin 3} (h : S.stageCentres st = ∅) :
    (markerStageSlotsWithScale S).stageCore st = ∅ ∧ (markerStageSlotsWithScale S).stageEnlargement st = ∅ := by
  have hm : ∀ m : S.MarkerIdx, S.markerStage m ≠ st := by
    intro m hm
    have := markerCentre_mem_stageCentres S m
    rw [hm, h] at this
    exact this
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_,
    Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
  · obtain ⟨m, hmst, -⟩ := Set.mem_iUnion₂.mp hp
    exact hm m hmst
  · obtain ⟨m, hmst, -⟩ := Set.mem_iUnion₂.mp hp
    exact hm m hmst

def markerStageSlotsWithScale_inactiveSlot {D : BoundaryAugmentedData S (markerStageSlotsWithScale S)} {st : Fin 3}
    (h : S.stageCentres st = ∅) (Kj : ℕ) (Ξ sg cw : ℝ) : BoundaryStageSlot D st Kj Ξ sg cw :=
  .inactive (markerStageSlotsWithScale_eq_empty_of_stageCentres S h).1
    (markerStageSlotsWithScale_eq_empty_of_stageCentres S h).2

theorem markerStageSlotsWithScale_stageCloud_subset (hΔ : 0 ≤ Δ) (st : Fin 3) :
    (markerStageSlotsWithScale S).stageCloud st ⊆ (markerStageSlotsWithScale S).stageCloudEnlarged st :=
  Set.image_mono (markerStageSlotsWithScale_stageCore_subset_stageEnlargement S hΔ st)

end Slot

end DifferentialGeometry.Geometry.Collapse

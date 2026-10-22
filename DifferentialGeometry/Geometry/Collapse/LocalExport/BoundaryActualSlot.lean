import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpec
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceChain
import DifferentialGeometry.Analysis.Calculus.Cutoff.MarkerLocalitySourceCutoff
import DifferentialGeometry.Analysis.Calculus.Cutoff.BufferedEdgeCutoff
import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def inQ2_BAUGD : S.IntTag_BAUGA → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr t))) => !t

def inQ3_BAUGD : S.IntTag_BAUGA → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr t))) => !t

def stageTags_BAUGD : Fin 3 → Finset S.IntTag_BAUGA :=
  ![Finset.univ, Finset.univ.filter fun t => S.inQ2_BAUGD t = true,
    Finset.univ.filter fun t => S.inQ3_BAUGD t = true]

theorem scaleTag_mem_stageTags_BAUGD (st : Fin 3) : S.scaleTag_BAUGA ∈ S.stageTags_BAUGD st := by
  fin_cases st
  · exact Finset.mem_univ _
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

def markerCore8_BAUGD (m : S.MarkerIdx_BAUGC) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  match m with
  | .inl j => {p | dist p j.1 < 200 * S.rho j.1 ∧ ‖S.circleEta_BIF j.1 p‖ ≤ 8}
  | .inr (.inl j) => {p | dist p j.1 < 1000000 * Δ * S.rho j.1 ∧
      |S.slimEta_BIF j.1 p| ≤ 8 * (100000 * Δ)}
  | .inr (.inr j) => {p | dist p j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta_BIF j.1 p| ≤ 8 * Δ ∧
      S.edgeHeightRaw p ≤ 8 * Δ}

theorem markerCore7_subset_markerCore8_BAUGD (hΔ : 0 ≤ Δ) (m : S.MarkerIdx_BAUGC) :
    S.markerCore7_BAUGC m ⊆ S.markerCore8_BAUGD m := by
  rcases m with j | j | j
  · rintro p ⟨h1, h2⟩
    exact ⟨h1, h2.trans (by norm_num)⟩
  · rintro p ⟨h1, h2⟩
    exact ⟨h1, h2.trans (by nlinarith)⟩
  · rintro p ⟨h1, h2, h3⟩
    exact ⟨h1, h2.trans (by nlinarith), h3.trans (by nlinarith)⟩

abbrev CircleIdx_BAUGD : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.circle.finite_centres.toFinset

abbrev SlimIdx_BAUGD : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.slim.finite_centres.toFinset

abbrev EdgeIdx_BAUGD : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.edgeB.finite_centres.toFinset

def circleVector_BAUGD (j : S.CircleIdx_BAUGD) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²) (Sum.inl (.inl j))

def circleMarker_BAUGD (j : S.CircleIdx_BAUGD) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²) (Sum.inl (.inl j))

def edgeVector_BAUGD (j : S.EdgeIdx_BAUGD) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl (.inr (.inr (.inl j))))

def edgeMarker_BAUGD (j : S.EdgeIdx_BAUGD) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl (.inr (.inr (.inl j))))

def slimVector_BAUGD (j : S.SlimIdx_BAUGD) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl (.inr (.inl j)))

def slimMarker_BAUGD (j : S.SlimIdx_BAUGD) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl (.inr (.inl j)))

def heightVector_BAUGD :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl S.edgeTag_BAUGA)

def heightMarker_BAUGD :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl S.edgeTag_BAUGA)

def cutoffZero_BAUGD : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) → ℝ :=
  markerLocalitySourceCutoff lc87EdgeTransition
    (fun j : S.CircleIdx_BAUGD => S.rho j.1) S.circleVector_BAUGD
    S.circleMarker_BAUGD

def cutoffOne_BAUGD : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) → ℝ :=
  cfsBufferedEdgeCutoff lc87EdgeTransition Δ
    (fun j : S.EdgeIdx_BAUGD => S.rho j.1) S.edgeVector_BAUGD
    S.edgeMarker_BAUGD S.scaleMarker_BIF S.heightVector_BAUGD S.heightMarker_BAUGD

def cutoffTwo_BAUGD : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) → ℝ :=
  cfsUniformAxisCutoff lc87EdgeTransition (10 ^ 5 * Δ)
    (fun j : S.SlimIdx_BAUGD => S.rho j.1) S.slimVector_BAUGD
    S.slimMarker_BAUGD

end BoundarySupplyCore

def actualSlots_BAUGD (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz θ W g δn n B oM) : BoundaryInteriorSlots_BIF S where
  stageTags := S.stageTags_BAUGD
  stageCore := fun st =>
    ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st}, S.markerCore7_BAUGC m
  stageEnlargement := fun st =>
    ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st}, S.markerCore8_BAUGD m
  cutoff := ![S.cutoffZero_BAUGD, S.cutoffOne_BAUGD, S.cutoffTwo_BAUGD]

section Slot

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem actualSlots_stageCore_BAUGD (st : Fin 3) :
    (actualSlots_BAUGD S).stageCore st =
      ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st}, S.markerCore7_BAUGC m :=
  rfl

theorem actualSlots_stageEnlargement_BAUGD (st : Fin 3) :
    (actualSlots_BAUGD S).stageEnlargement st =
      ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st}, S.markerCore8_BAUGD m :=
  rfl

theorem actualSlots_stageTags_BAUGD : (actualSlots_BAUGD S).stageTags = S.stageTags_BAUGD :=
  rfl

theorem actualSlots_cutoff_BAUGD :
    (actualSlots_BAUGD S).cutoff 0 = S.cutoffZero_BAUGD ∧
      (actualSlots_BAUGD S).cutoff 1 = S.cutoffOne_BAUGD ∧
      (actualSlots_BAUGD S).cutoff 2 = S.cutoffTwo_BAUGD :=
  ⟨rfl, rfl, rfl⟩

theorem actualSlots_cloud_subset_BAUGD (hΔ : 0 ≤ Δ) (st : Fin 3) :
    (actualSlots_BAUGD S).stageCore st ⊆ (actualSlots_BAUGD S).stageEnlargement st :=
  biUnion_mono subset_rfl fun m _ => S.markerCore7_subset_markerCore8_BAUGD hΔ m

theorem actualSlots_scale_kept_BAUGD (st : Fin 3) :
    S.scaleTag_BAUGA ∈ (actualSlots_BAUGD S).stageTags st :=
  S.scaleTag_mem_stageTags_BAUGD st

theorem markerCore7_subset_actualSlots_stageCore_BAUGD (m : S.MarkerIdx_BAUGC) :
    S.markerCore7_BAUGC m ⊆ (actualSlots_BAUGD S).stageCore (S.markerStage_BAUGC m) :=
  subset_biUnion_of_mem (u := S.markerCore7_BAUGC) (show m ∈ {m' : S.MarkerIdx_BAUGC |
    S.markerStage_BAUGC m' = S.markerStage_BAUGC m} from rfl)

theorem mem_actualSlots_stageCore_circle_BAUGD {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres_BIF 0)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 200 * S.rho j)
    (hη : ‖S.circleEta_BIF j q‖ ≤ 7) : q ∈ (actualSlots_BAUGD S).stageCore 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.circle.centres := hj
  exact markerCore7_subset_actualSlots_stageCore_BAUGD S
    (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩) ⟨hd, hη⟩

theorem mem_actualSlots_stageCore_edge_BAUGD {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres_BIF 1)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 100 * Δ * S.rho j)
    (hη : |S.edgeEta_BIF j q| ≤ 7 * Δ) (ht : S.edgeHeightRaw q ≤ 7 * Δ) :
    q ∈ (actualSlots_BAUGD S).stageCore 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.edgeB.centres := hj
  exact markerCore7_subset_actualSlots_stageCore_BAUGD S
    (.inr (.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩)) ⟨hd, hη, ht⟩

theorem mem_actualSlots_stageCore_slim_BAUGD {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres_BIF 2)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 1000000 * Δ * S.rho j)
    (hη : |S.slimEta_BIF j q| ≤ 7 * (100000 * Δ)) : q ∈ (actualSlots_BAUGD S).stageCore 2 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.slim.centres := hj
  exact markerCore7_subset_actualSlots_stageCore_BAUGD S
    (.inr (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩)) ⟨hd, hη⟩

theorem stageProj_mem_actualSlots_stageCloud_circle_BAUGD {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres_BIF 0)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 200 * S.rho j)
    (hη : ‖S.circleEta_BIF j q‖ ≤ 7) :
    (actualSlots_BAUGD S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
      (actualSlots_BAUGD S).stageCloud 0 :=
  ⟨q, mem_actualSlots_stageCore_circle_BAUGD S hj hd hη, rfl⟩

theorem markerCentre_mem_stageCentres_BAUGD (m : S.MarkerIdx_BAUGC) :
    S.markerCentre_BAUGC m ∈ S.stageCentres_BIF (S.markerStage_BAUGC m) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  rcases m with j | j | j
  · exact (Set.Finite.mem_toFinset _).mp j.2
  · exact (Set.Finite.mem_toFinset _).mp j.2
  · exact (Set.Finite.mem_toFinset _).mp j.2

theorem actualSlots_eq_empty_of_stageCentres_BAUGD {st : Fin 3} (h : S.stageCentres_BIF st = ∅) :
    (actualSlots_BAUGD S).stageCore st = ∅ ∧ (actualSlots_BAUGD S).stageEnlargement st = ∅ := by
  have hm : ∀ m : S.MarkerIdx_BAUGC, S.markerStage_BAUGC m ≠ st := by
    intro m hm
    have := markerCentre_mem_stageCentres_BAUGD S m
    rw [hm, h] at this
    exact this
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_,
    Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
  · obtain ⟨m, hmst, -⟩ := Set.mem_iUnion₂.mp hp
    exact hm m hmst
  · obtain ⟨m, hmst, -⟩ := Set.mem_iUnion₂.mp hp
    exact hm m hmst

def actualSlots_inactiveSlot_BAUGD {D : BoundaryAugmentedData S (actualSlots_BAUGD S)} {st : Fin 3}
    (h : S.stageCentres_BIF st = ∅) (Kj : ℕ) (Ξ sg cw : ℝ) : BoundaryStageSlot_BIF D st Kj Ξ sg cw :=
  .inactive (actualSlots_eq_empty_of_stageCentres_BAUGD S h).1
    (actualSlots_eq_empty_of_stageCentres_BAUGD S h).2

theorem actualSlots_stageCloud_subset_BAUGD (hΔ : 0 ≤ Δ) (st : Fin 3) :
    (actualSlots_BAUGD S).stageCloud st ⊆ (actualSlots_BAUGD S).stageCloudEnlarged st :=
  Set.image_mono (actualSlots_cloud_subset_BAUGD S hΔ st)

end Slot

end DifferentialGeometry.Geometry.Collapse

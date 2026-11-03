module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition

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

theorem BoundarySupplyCore.slimSlabs_eq_empty (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ
    b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM)
    (h : S.stageCentres 2 = ∅) : S.slimSlabs = ∅ := by
  ext q
  simp only [Collapse.BoundarySupplyCore.slimSlabs, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨j, hj, -⟩
  rw [h] at hj
  exact notMem_empty j hj

theorem BoundarySupplyCore.continuous_heightCoord (S : BoundarySupplyCore K A β βd εN Λ w Δ σs
    σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM) :
    Continuous S.heightCoord :=
  (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
    (blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl S.edgeTag)).continuous

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

def emptySlots : BoundaryInteriorSlots S where
  stageTags := fun _ => ∅
  stageCore := fun _ => ∅
  stageEnlargement := fun _ => ∅
  cutoff := fun _ _ => 0

theorem emptySlots_adjust (st : Fin 3)
    (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.emptySlots.adjust st a = id := by
  funext x
  simp [BoundaryInteriorSlots.adjust, adjustmentMap, emptySlots]

theorem isEmpty_emptySlots_stageCloud (st : Fin 3) :
    IsEmpty (S.emptySlots.stageCloud st) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, -⟩ := x.2
  exact notMem_empty p hp

theorem isEmpty_emptySlots_stageCloudEnlarged (st : Fin 3) :
    IsEmpty (S.emptySlots.stageCloudEnlarged st) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, -⟩ := x.2
  exact notMem_empty p hp

open Classical in
def emptyStageReferences (st : Fin 3) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ) :
    BoundaryStageReferences S.emptySlots st E eta row where
  planes :=
    { rpre := fun x => (S.isEmpty_emptySlots_stageCloudEnlarged st).elim x
      pre := fun x => (S.isEmpty_emptySlots_stageCloud st).elim x
      ref := fun x => (S.isEmpty_emptySlots_stageCloud st).elim x
      model := fun a z => WithLp.toLp 2 (Sum.elim (fun _ => 0) fun i =>
        if i ∈ S.boundaryList st a then
          planeBlockEmbed (boundaryModel (S.boundaryCollar.height i a) (S.rho a) (row a i)
            (eta a a) z)
        else 0)
      prune := fun _ => ContinuousLinearMap.id ℝ _
      coord := eta }
  ref_mem := fun x => (S.isEmpty_emptySlots_stageCloud st).elim x
  coord_eq := fun _ _ => rfl
  rpre_spec := fun x => (S.isEmpty_emptySlots_stageCloudEnlarged st).elim x
  pre_spec := fun x => (S.isEmpty_emptySlots_stageCloud st).elim x
  model_listed := fun a _ i hi z => by simp [hi]
  model_unlisted := fun a _ i hi z => by simp [hi]
  prune_boundary := fun _ _ _ => rfl

def emptyAugmentedData (hsep : S.SeparatedCollarZero) :
    BoundaryAugmentedData S S.emptySlots where
  separated := hsep
  circle := S.emptyStageReferences 0 ℝ² S.circleEta S.circleRow
  edge := S.emptyStageReferences 1 ℝ S.edgeEta S.edgeRow
  slim := S.emptyStageReferences 2 ℝ S.slimEta S.slimRow

theorem product_or_augmentedData :
    S.LabelledWholeProduct ∨ Nonempty (BoundaryAugmentedData S S.emptySlots) := by
  rcases S.labelledWholeProduct_or_separatedCollarZero with h | h
  · exact Or.inl h
  · exact Or.inr ⟨S.emptyAugmentedData h⟩

end BoundarySupply

def emptyChainXi : Fin 3 → ℝ :=
  fun _ => 1 / 10

def emptyChainSg : Fin 3 → ℝ :=
  ![1 / 100000000, 1 / 10000000, 1 / 1000000]

theorem emptyChain_numbers :
    (∀ j, 0 < emptyChainXi j ∧ 0 < emptyChainSg j ∧
      128 * (emptyChainXi j)⁻¹ * emptyChainSg j ≤ 1 / 5 ∧ 0 ≤ (fun _ : Fin 3 => (0 : ℝ)) j ∧
      emptyChainSg j ≤ emptyChainXi j / 10000 ∧ 0 ≤ (fun _ : Fin 3 => (0 : ℝ)) j) ∧
    5 / 3 * emptyChainXi 0 * emptyChainSg 0 < emptyChainSg 0 ∧
    emptyChainSg 0 ≤ 1 / 512 ∧
    (5 / 3 * emptyChainXi 0 * emptyChainSg 0 * 0 * 0 + emptyChainXi 0 * 0 +
        (fun _ : Fin 3 => (0 : ℝ)) 0) < emptyChainSg 0 ∧
    emptyChainSg 0 ≤ 4 * 1 / 5 ∧ emptyChainSg 0 ≤ 3 * emptyChainSg 1 / 10 ∧
    (emptyChainSg 0 + (5 / 3 * emptyChainXi 1 * emptyChainSg 1 +
        (1 + emptyChainXi 1) * emptyChainSg 0)) < emptyChainSg 1 ∧
    emptyChainSg 1 ≤ 1 / 512 ∧
    ((5 / 3 * emptyChainXi 1 * emptyChainSg 1 +
          (1 + emptyChainXi 1) * emptyChainSg 0) * 0 * (0 + emptyChainSg 0) +
        emptyChainXi 1 * (0 + emptyChainSg 0) + (fun _ : Fin 3 => (0 : ℝ)) 1 +
        2 * emptyChainSg 0) < emptyChainSg 1 ∧
    emptyChainSg 1 ≤ 4 * 1 / 5 ∧ emptyChainSg 1 ≤ 3 * emptyChainSg 2 / 10 ∧
    (emptyChainSg 1 + (5 / 3 * emptyChainXi 2 * emptyChainSg 2 +
        (1 + emptyChainXi 2) * emptyChainSg 1)) < emptyChainSg 2 ∧
    emptyChainSg 2 ≤ 1 / 512 ∧
    ((5 / 3 * emptyChainXi 2 * emptyChainSg 2 +
          (1 + emptyChainXi 2) * emptyChainSg 1) * 0 * (0 + emptyChainSg 1) +
        emptyChainXi 2 * (0 + emptyChainSg 1) + (fun _ : Fin 3 => (0 : ℝ)) 2 +
        2 * emptyChainSg 1) < emptyChainSg 2 := by
  have h0 : emptyChainSg 0 = (1 : ℝ) / 100000000 := rfl
  have h1 : emptyChainSg 1 = (1 : ℝ) / 10000000 := rfl
  have h2 : emptyChainSg 2 = (1 : ℝ) / 1000000 := rfl
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    · change
        0 < (1 : ℝ) / 10 ∧ 0 < (1 : ℝ) / 100000000 ∧
          128 * ((1 : ℝ) / 10)⁻¹ * ((1 : ℝ) / 100000000) ≤ 1 / 5 ∧ 0 ≤ (0 : ℝ) ∧
          (1 : ℝ) / 100000000 ≤ ((1 : ℝ) / 10) / 10000 ∧ 0 ≤ (0 : ℝ)
      norm_num only [and_true, true_and]
    · change
        0 < (1 : ℝ) / 10 ∧ 0 < (1 : ℝ) / 10000000 ∧
          128 * ((1 : ℝ) / 10)⁻¹ * ((1 : ℝ) / 10000000) ≤ 1 / 5 ∧ 0 ≤ (0 : ℝ) ∧
          (1 : ℝ) / 10000000 ≤ ((1 : ℝ) / 10) / 10000 ∧ 0 ≤ (0 : ℝ)
      norm_num only [and_true, true_and]
    · change
        0 < (1 : ℝ) / 10 ∧ 0 < (1 : ℝ) / 1000000 ∧
          128 * ((1 : ℝ) / 10)⁻¹ * ((1 : ℝ) / 1000000) ≤ 1 / 5 ∧ 0 ≤ (0 : ℝ) ∧
          (1 : ℝ) / 1000000 ≤ ((1 : ℝ) / 10) / 10000 ∧ 0 ≤ (0 : ℝ)
      norm_num only [and_true, true_and]
  · norm_num only [emptyChainXi, h0, h1, h2, and_true, true_and]

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM}

namespace BoundaryAugmentedData

def emptyChain (D : BoundaryAugmentedData S S.emptySlots)
    (hc : ∀ st, S.stageCentres st = ∅) (Kj : ℕ) :
    BoundaryStageChain D Kj emptyChainXi emptyChainSg (fun _ => 0) emptyChainSg
      (fun _ => 0) 0 0 1 where
  numbers := emptyChain_numbers
  slot := fun _ => .inactive rfl rfl
  cutoff_bindings := by
    have hnot : ∀ st (j : W.pieceInterior ⊤), j ∉ S.stageCentres st := fun st j hj => by
      rw [hc st] at hj
      exact notMem_empty j hj
    have hts : tsupport (fun _ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
        (0 : ℝ)) = ∅ := tsupport_zero
    have hseg : ∀ (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (t : ℝ),
        (1 - t) • x + t • x = x := fun x t => by
      rw [← add_smul, sub_add_cancel, one_smul]
    simp only [BoundarySupply.emptySlots_adjust, id, hseg]
    refine ⟨⟨contDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun p ⟨j, hj, _⟩ => (hnot 0 j hj).elim,
      fun p hp => ?_, fun p => ?_⟩, ⟨contDiffOn_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun p ⟨j, hj, _⟩ => (hnot 1 j hj).elim, fun p hp => ?_, fun p t _ => ⟨?_, ?_⟩⟩,
      ⟨contDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun p ⟨j, hj, _⟩ => (hnot 2 j hj).elim,
      fun p hp => ?_, fun p t _ => ?_⟩⟩
    · exact absurd (hts ▸ hp : _ ∈ (∅ : Set _)) (notMem_empty _)
    · simp [BoundarySupply.emptySlots]
    · exact absurd (hts ▸ hp : _ ∈ (∅ : Set _)) (notMem_empty _)
    · rw [S.scaleMarker_boundaryOriginalMap p]
      exact S.rho_pos p
    · simp [BoundarySupply.emptySlots]
    · exact absurd (hts ▸ hp : _ ∈ (∅ : Set _)) (notMem_empty _)
    · simp [BoundarySupply.emptySlots]

end BoundaryAugmentedData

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

theorem E_eq_of_emptySlots : C.E = S.boundaryOriginalMap := by
  rw [C.E_eq]
  simp [BoundaryStageChain.Ψ, BoundarySupply.emptySlots_adjust]

theorem continuous_heightRatio_of_emptySlots (hF : Continuous S.boundaryOriginalMap) :
    Continuous C.heightRatio := by
  have hE := C.E_eq_of_emptySlots
  have h : C.heightRatio = fun p => S.heightCoord (S.boundaryOriginalMap p) /
      S.scaleMarker (S.boundaryOriginalMap p) := by
    funext p
    simp only [BoundaryStageChain.heightRatio, BoundaryStageChain.height,
      BoundaryStageChain.scale, hE]
  rw [h]
  exact (S.continuous_heightCoord.comp hF).div (S.scaleMarker.continuous.comp hF)
    fun p => by
      rw [S.scaleMarker_boundaryOriginalMap p]
      exact (S.rho_pos p).ne'

def emptyBoundaryBases (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap) :
    BoundaryStageBases C where
  source := fun _ => ∅
  isOpen_source := fun _ _ => isOpen_empty
  base := fun _ => ∅
  image_eq := fun _ => image_empty _
  circle_source_eq := by simp
  edge_source_eq := by simp
  slim_source_eq := by simp
  circle_original_subset := fun _ j hj => by
    rw [hc 0] at hj
    exact (notMem_empty j hj).elim
  edge_original_subset := fun _ j hj => by
    rw [hc 1] at hj
    exact (notMem_empty j hj).elim
  slim_original_subset := fun _ j hj => by
    rw [hc 2] at hj
    exact (notMem_empty j hj).elim
  edge_entry := fun _ j hj => by
    rw [hc 1] at hj
    exact (notMem_empty j hj).elim
  heightRatio_continuous := C.continuous_heightRatio_of_emptySlots hF
  circle_localization := fun p hp => (notMem_empty p hp).elim
  edge_localization := fun p hp => (notMem_empty p hp).elim
  slim_localization := fun p hp => (notMem_empty p hp).elim
  proper := fun _ _ _ _ => by simp
  rank_eq := fun _ p hp => (notMem_empty p hp).elim
  base_subset_zeroSet := fun _ _ _ => empty_subset _
  inactive_empty := fun _ _ _ _ => ⟨rfl, rfl⟩

theorem emptyBoundaryWholeFiberSpec : BoundaryWholeFiberSpec C (C.emptyBoundaryBases hc hF) where
  circle_fibre := fun y hy => (notMem_empty y hy).elim
  slim_fibre := fun y hy => (notMem_empty y hy).elim
  edge_fibre := fun y hy => (notMem_empty y hy).elim
  source_buffered := fun _ => empty_subset _

def emptyInitialCores (hz0 : letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    S.family.zero.centres = ∅) : BoundaryInitialCoresSpec C where
  count := 0
  core := fun k => k.elim0
  centre := fun k => k.elim0
  centre_mem := fun k => k.elim0
  core_subset_ball := fun k => k.elim0
  zero_cover := fun z hz => by
    rw [hz0] at hz
    exact (notMem_empty z hz).elim
  isCompact_core := fun k => k.elim0
  pairwise_disjoint := fun k => k.elim0
  face_type := fun k => k.elim0

def emptyBoundarySlimChoice :
    BoundaryCompactSlimChoice (C.emptyBoundaryBases hc hF) (C.emptyInitialCores hz0) where
  arcCount := 0
  arc := fun k => k.elim0
  arc_isEmbedding := fun k => k.elim0
  arc_disjoint := fun k => k.elim0
  arc_subset_base := fun k => k.elim0
  slabs_subset := by
    rw [S.slimSlabs_eq_empty (hc 2)]
    simp
  faces_subset := by
    change C.stageMap 2 '' (frontier _ ∩ ∅) ⊆ _
    simp

def emptyBoundaryEdgeRestriction :
    BoundaryRelativeEdgeRestriction (C.emptyBoundaryBases hc hF) (C.emptyInitialCores hz0)
      (C.emptyBoundarySlimChoice hc hF hz0) where
  faceCount := 0
  faceFun := fun k => k.elim0
  saturated := by
    change _ ∩ (∅ : Set W.Carrier) = (∅ : Set W.Carrier) ∩ _
    simp
  base_eq := by
    change C.stageMap 1 '' (_ ∩ (∅ : Set W.Carrier)) = {y | y ∈ (∅ : Set _) ∧ _}
    simp
  face_continuousOn := fun k => k.elim0
  face_smooth := fun k => k.elim0
  regular := fun k => k.elim0
  transverse := fun k => k.elim0

def emptyBoundaryDecomposition : BoundaryDecomposition C where
  bases := C.emptyBoundaryBases hc hF
  fibres := C.emptyBoundaryWholeFiberSpec hc hF
  zero := C.emptyInitialCores hz0
  slim := C.emptyBoundarySlimChoice hc hF hz0
  edge := C.emptyBoundaryEdgeRestriction hc hF hz0

end BoundaryStageChain

theorem nonempty_boundaryGeometricOutput (hc : ∀ st, S.stageCentres st = ∅)
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10)
    (Kj : ℕ) :
    Nonempty (BoundaryGeometricOutput S S.emptySlots Kj emptyChainXi emptyChainSg
      (fun _ => 0) emptyChainSg (fun _ => 0) 0 0 1) := by
  have hF : Continuous S.boundaryOriginalMap :=
    (S.boundaryOriginalMap_smooth hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he).continuous
  rcases S.labelledWholeProduct_or_separatedCollarZero with h | h
  · exact ⟨.product h⟩
  · exact ⟨.separated (S.emptyAugmentedData h)
      ((S.emptyAugmentedData h).emptyChain hc Kj)
      (((S.emptyAugmentedData h).emptyChain hc Kj).emptyBoundaryDecomposition hc hF hz0)⟩

end DifferentialGeometry.Geometry.Collapse

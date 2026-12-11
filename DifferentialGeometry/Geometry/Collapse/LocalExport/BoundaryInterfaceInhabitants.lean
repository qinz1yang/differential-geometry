module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpec
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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

section InterfaceBaseSplittingBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryStageChain

def nativeStageMap (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (st : Fin 3) :
    W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
  fun p => Φ.stageProj st (C.stage st.succ p)

theorem nativeStageMap_two (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) :
    C.nativeStageMap 2 = C.stageMap 2 := by
  have hstage : C.stage (2 : Fin 3).succ = C.E := rfl
  exact congrArg
    (fun f : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
      fun p => Φ.stageProj 2 (f p))
    hstage

def stageRank (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (st : Fin 3)
    (p : W.Carrier) : ℕ :=
  Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (C.stageMap st) p :
        TangentSpace W.model p →L[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
      TangentSpace W.model p →ₗ[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))

def edgePairRank (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (p : W.Carrier) : ℕ :=
  Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (fun q => (C.stageMap 1 q, C.heightRatio q)) p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) × ℝ) :
      TangentSpace W.model p →ₗ[ℝ]
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) × ℝ))

end BoundaryStageChain

structure BoundaryStageBasesCore (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  source : Fin 3 → Set W.Carrier
  isOpen_source : ∀ st, st ≠ 1 → IsOpen (source st)
  base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
  image_eq : ∀ st, C.stageMap st '' source st = base st
  circle_source_eq : source 0 = C.stageMap 0 ⁻¹' base 0
  edge_source_eq : source 1 = C.stageMap 1 ⁻¹' base 1 ∩ {p | C.heightRatio p ≤ 4 * Δ}
  slim_source_eq : source 2 = C.stageMap 2 ⁻¹' base 2
  circle_original_subset :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 0, dist q j < 200 * S.rho j →
      ‖S.circleEta j q‖ ≤ 7 / 2 → q.val ∈ source 0
  edge_original_subset :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 1, dist q j < 100 * Δ * S.rho j →
      |S.edgeEta j q| ≤ 7 / 2 * Δ → S.edgeHeightRaw q ≤ 7 / 2 * Δ → q.val ∈ interior (source 1)
  slim_original_subset :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 2, dist q j < 1000000 * Δ * S.rho j →
      |S.slimEta j q| ≤ 350000 * Δ → q.val ∈ source 2
  edge_entry :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 1, dist q j < 100 * Δ * S.rho j →
      |S.edgeEta j q| ≤ 7 / 2 * Δ → S.edgeHeightRaw q < 5 * Δ →
      C.heightRatio q.val ≤ 4 * Δ → q.val ∈ source 1
  heightRatio_continuous : Continuous C.heightRatio
  circle_localization :
    letI := inducedMetricSpace S.completion.metric
    ∀ p ∈ source 0, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 0,
      dist q j < 200 * S.rho j ∧ ‖S.circleEta j q‖ < 401 / 100
  edge_localization :
    letI := inducedMetricSpace S.completion.metric
    ∀ p ∈ source 1, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 1,
      dist q j < 100 * Δ * S.rho j ∧ |S.edgeEta j q| < 401 / 100 * Δ ∧
        S.edgeHeightRaw q < 401 / 100 * Δ
  slim_localization :
    letI := inducedMetricSpace S.completion.metric
    ∀ p ∈ source 2, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 2,
      dist q j < 1000000 * Δ * S.rho j ∧ |S.slimEta j q| < 401 / 100 * (10 ^ 5 * Δ)
  proper : ∀ st, ∀ Kc ⊆ base st, IsCompact Kc → IsCompact (source st ∩ C.stageMap st ⁻¹' Kc)
  rank_eq : ∀ st, ∀ p ∈ source st, Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (C.stageMap st) p :
        TangentSpace W.model p →L[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
      TangentSpace W.model p →ₗ[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) =
    gafStageDim st
  inactive_empty : ∀ st (hc : Φ.stageCore st = ∅) (he : Φ.stageEnlargement st = ∅),
    C.slot st = .inactive hc he → source st = ∅ ∧ base st = ∅

structure BoundaryLaterSplit (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (source : Fin 3 → Set W.Carrier) (base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) : Type where
  nativeBase : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
  later : Fin 3 → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)
  native_image_eq : ∀ st, C.nativeStageMap st '' source st = nativeBase st
  native_scope : ∀ st (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      (Φ.stageCloud st) (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st)),
    C.slot st = .active O →
      nativeBase st ⊆ cloudZeroSet (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI
  base_eq : ∀ st, base st = later st '' nativeBase st
  stageMap_eq_later_nativeStageMap : ∀ st p, C.stageMap st p = later st (C.nativeStageMap st p)
  later_last : later 2 = id
  later_isEmbedding : ∀ st, IsEmbedding (fun x : nativeBase st => later st x)
  later_contDiffAt : ∀ st, ∀ y ∈ nativeBase st, ContDiffAt ℝ ∞ (later st) y
  later_retains : ∀ st (m : S.MarkerIdx), S.markerStage m = st →
    ∀ x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
      later st x (Sum.inl (S.markerTag m)) = x (Sum.inl (S.markerTag m))

structure BoundaryEdgeParent (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (source : Fin 3 → Set W.Carrier) (base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) : Type where
  edgeParent : Set W.Carrier
  isOpen_edgeParent : IsOpen edgeParent
  edgeParent_cut : source 1 = edgeParent ∩ {p | C.heightRatio p ≤ 4 * Δ}
  edgeParent_subset : edgeParent ⊆ C.stageMap 1 ⁻¹' base 1
  edgeParent_smooth : ∀ p ∈ edgeParent,
    ContMDiffAt W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      (C.stageMap 1) p ∧ ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ C.heightRatio p
  edgeParent_rank : ∀ p ∈ edgeParent, C.stageRank 1 p = 1
  edgeParent_rank_two : ∀ p ∈ edgeParent, C.heightRatio p = 4 * Δ → C.edgePairRank p = 2

structure Bases (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) : Type
    extends BoundaryStageBasesCore C where
  split : BoundaryLaterSplit C source base
  parent : BoundaryEdgeParent C source base

namespace Bases

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} (Bs : Collapse.Bases C)

abbrev nativeBase : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  Bs.split.nativeBase

abbrev later : Fin 3 → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
  Bs.split.later

abbrev edgeParent : Set W.Carrier :=
  Bs.parent.edgeParent

def fibre (st : Fin 3) (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    Set W.Carrier :=
  Bs.source st ∩ C.stageMap st ⁻¹' {y}

theorem base_two_eq_nativeBase : Bs.base 2 = Bs.nativeBase 2 := by
  rw [Bs.split.base_eq, Bs.split.later_last, image_id]

theorem base_subset_zeroSet_last (O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2)
    (Φ.stageCloud 2) (Φ.stageCloudEnlarged 2) (D.stageRadius 2 (Sg 2)) (D.stagePlane 2))
    (h : C.slot 2 = .active O) :
    Bs.base 2 ⊆ cloudZeroSet (Ξ 2) (D.stageRadius 2 (Sg 2)) (D.stagePlane 2) O.hI := by
  calc
    Bs.base 2 = Bs.nativeBase 2 := Bs.base_two_eq_nativeBase
    _ ⊆ cloudZeroSet (Ξ 2) (D.stageRadius 2 (Sg 2)) (D.stagePlane 2) O.hI :=
      Bs.split.native_scope 2 O h

theorem later_injOn (st : Fin 3) : InjOn (Bs.later st) (Bs.nativeBase st) := by
  intro x hx y hy hxy
  have h := (Bs.split.later_isEmbedding st).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy
  exact congrArg Subtype.val h

theorem image_later_native (st : Fin 3) :
    Bs.later st '' (C.nativeStageMap st '' Bs.source st) = Bs.base st := by
  rw [Bs.split.native_image_eq, Bs.split.base_eq]

theorem source_one_subset_edgeParent : Bs.source 1 ⊆ Bs.edgeParent := by
  rw [Bs.parent.edgeParent_cut]
  exact inter_subset_left

def toBoundaryBases (h : ∀ st (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      (Φ.stageCloud st) (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st)),
    C.slot st = .active O →
      Bs.base st ⊆ cloudZeroSet (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI) :
    BoundaryStageBases C where
  source := Bs.source
  isOpen_source := Bs.isOpen_source
  base := Bs.base
  image_eq := Bs.image_eq
  circle_source_eq := Bs.circle_source_eq
  edge_source_eq := Bs.edge_source_eq
  slim_source_eq := Bs.slim_source_eq
  circle_original_subset := Bs.circle_original_subset
  edge_original_subset := Bs.edge_original_subset
  slim_original_subset := Bs.slim_original_subset
  edge_entry := Bs.edge_entry
  heightRatio_continuous := Bs.heightRatio_continuous
  circle_localization := Bs.circle_localization
  edge_localization := Bs.edge_localization
  slim_localization := Bs.slim_localization
  proper := Bs.proper
  rank_eq := Bs.rank_eq
  base_subset_zeroSet := h
  inactive_empty := Bs.inactive_empty

theorem to_source (h : ∀ st (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      (Φ.stageCloud st) (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st)),
    C.slot st = .active O →
      Bs.base st ⊆ cloudZeroSet (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI) :
    (Bs.toBoundaryBases h).source = Bs.source ∧ (Bs.toBoundaryBases h).base = Bs.base :=
  ⟨rfl, rfl⟩

theorem base_subset_zeroSet_of_later_id (hid : ∀ st, Bs.later st = id) (st : Fin 3)
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      (Φ.stageCloud st) (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st))
    (h : C.slot st = .active O) :
    Bs.base st ⊆ cloudZeroSet (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI := by
  calc
    Bs.base st = Bs.split.later st '' Bs.split.nativeBase st := Bs.split.base_eq st
    _ = id '' Bs.split.nativeBase st :=
      congrArg (fun f => f '' Bs.split.nativeBase st) (hid st)
    _ = Bs.split.nativeBase st := image_id _
    _ ⊆ cloudZeroSet (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI :=
      Bs.split.native_scope st O h

end Bases

namespace BoundaryStageBases

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

def toBases (Bs : BoundaryStageBases C)
    (hfac : ∀ st p, C.stageMap st p = C.nativeStageMap st p)
    (U : Set W.Carrier) (hU : IsOpen U)
    (hcut : Bs.source 1 = U ∩ {p | C.heightRatio p ≤ 4 * Δ})
    (hsub : U ⊆ C.stageMap 1 ⁻¹' Bs.base 1)
    (hsm : ∀ p ∈ U,
      ContMDiffAt W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
        (C.stageMap 1) p ∧ ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ C.heightRatio p)
    (hrk : ∀ p ∈ U, C.stageRank 1 p = 1)
    (hrk2 : ∀ p ∈ U, C.heightRatio p = 4 * Δ → C.edgePairRank p = 2) :
    Bases C where
  toBoundaryStageBasesCore :=
    { source := Bs.source
      isOpen_source := Bs.isOpen_source
      base := Bs.base
      image_eq := Bs.image_eq
      circle_source_eq := Bs.circle_source_eq
      edge_source_eq := Bs.edge_source_eq
      slim_source_eq := Bs.slim_source_eq
      circle_original_subset := Bs.circle_original_subset
      edge_original_subset := Bs.edge_original_subset
      slim_original_subset := Bs.slim_original_subset
      edge_entry := Bs.edge_entry
      heightRatio_continuous := Bs.heightRatio_continuous
      circle_localization := Bs.circle_localization
      edge_localization := Bs.edge_localization
      slim_localization := Bs.slim_localization
      proper := Bs.proper
      rank_eq := Bs.rank_eq
      inactive_empty := Bs.inactive_empty }
  split :=
    { nativeBase := Bs.base
      later := fun _ => id
      native_image_eq := fun st => by
        rw [← Bs.image_eq st]
        exact image_congr fun p _ => (hfac st p).symm
      native_scope := Bs.base_subset_zeroSet
      base_eq := fun st => (image_id _).symm
      stageMap_eq_later_nativeStageMap := hfac
      later_last := rfl
      later_isEmbedding := fun _ => IsEmbedding.subtypeVal
      later_contDiffAt := fun _ _ _ => contDiffAt_id
      later_retains := fun _ _ _ _ => rfl }
  parent :=
    { edgeParent := U
      isOpen_edgeParent := hU
      edgeParent_cut := hcut
      edgeParent_subset := hsub
      edgeParent_smooth := hsm
      edgeParent_rank := hrk
      edgeParent_rank_two := hrk2 }

end BoundaryStageBases

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem stage_eq_of_emptySlots (k : Fin 4) : C.stage k = S.boundaryOriginalMap := by
  simp only [BoundaryStageChain.stage,
    BoundaryStageChain.g₁, BoundaryStageChain.g₂, BoundaryStageChain.E,
    BoundaryStageChain.Ψ, BoundarySupply.emptySlots_adjust, id_comp]
  fin_cases k <;> rfl

theorem stageMap_eq_native_of_emptySlots (st : Fin 3) (p : W.Carrier) :
    C.stageMap st p = C.nativeStageMap st p := by
  simp only [BoundaryStageChain.stageMap, BoundaryStageChain.nativeStageMap,
    C.stage_eq_of_emptySlots, C.E_eq_of_emptySlots]

def emptyBases (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap) :
    Bases C :=
  (C.emptyBoundaryBases hc hF).toBases C.stageMap_eq_native_of_emptySlots ∅ isOpen_empty
    (by simp [emptyBoundaryBases]) (empty_subset _) (fun p hp => (notMem_empty p hp).elim)
    (fun p hp => (notMem_empty p hp).elim) (fun p hp => (notMem_empty p hp).elim)

theorem emptyBases_eq (hc : ∀ st, S.stageCentres st = ∅)
    (hF : Continuous S.boundaryOriginalMap) (st : Fin 3) :
    (C.emptyBases hc hF).source st = ∅ ∧ (C.emptyBases hc hF).base st = ∅ ∧
      (C.emptyBases hc hF).nativeBase st = ∅ ∧ (C.emptyBases hc hF).edgeParent = ∅ :=
  ⟨rfl, rfl, rfl, rfl⟩

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

end InterfaceBaseSplittingBody

section InterfaceCorollariesBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem relInterior_subset_right {X : Type*} [TopologicalSpace X] (Y Z : Set X) :
    relInterior Y Z ⊆ Z := by
  rintro _ ⟨y, hy, rfl⟩
  exact (interior_subset hy : y ∈ Subtype.val ⁻¹' Z)

theorem relInterior_subset_left {X : Type*} [TopologicalSpace X] (Y Z : Set X) :
    relInterior Y Z ⊆ Y := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
    W g δn n B oM} {Φ : BoundaryInteriorSlots S}

theorem BoundaryInteriorSlots.boundaryCoord_stageProj (Φ : BoundaryInteriorSlots S)
    (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    augmentedBoundaryCoord i (Φ.stageProj st x) = augmentedBoundaryCoord i x := by
  have hmem : (Sum.inr i : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈ Φ.stageTagsAug st := by
    simp [BoundaryInteriorSlots.stageTagsAug]
  have h : Φ.stageProj st x (Sum.inr i) = x (Sum.inr i) := by
    simp [BoundaryInteriorSlots.stageProj, blockRestrict_apply, hmem]
  simp only [augmentedBoundaryCoord, h]

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem Ψ_sub_mem_stageQ (st : Fin 3)
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.Ψ st z - z ∈ Φ.stageQ st := by
  simp only [BoundaryStageChain.Ψ, BoundaryInteriorSlots.adjust, adjustmentMap_apply,
    add_sub_cancel_left]
  exact (Φ.stageQ st).smul_mem _ ((Φ.stageQ st).sub_mem
    ((Φ.stageQ st).starProjection_apply_mem _) ((Φ.stageQ st).starProjection_apply_mem _))

theorem cuspFront_saturated (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count) {p q : W.Carrier}
    (hp : p ∈ C.cuspFront i) (hpq : C.stageMap st q = C.stageMap st p) :
    q ∈ C.cuspFront i := by
  have hJ : C.markerPair i q = C.markerPair i p := by
    have h := congrArg (augmentedBoundaryCoord i) hpq
    simp only [BoundaryStageChain.stageMap, Φ.boundaryCoord_stageProj] at h
    exact h
  change (9 / 10 : ℝ) ≤ (C.markerPair i q).2 ∧ (C.markerPair i q).1 = 40 * (C.markerPair i q).2
  rw [hJ]
  exact hp

end BoundaryStageChain

variable {D : BoundaryAugmentedData S Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem BoundaryInitialCoresSpec.isCompact_M₁ (ZC : BoundaryInitialCoresSpec C) :
    IsCompact ZC.M₁ :=
  isOpen_interior.isClosed_compl.isCompact

namespace BoundaryCompactSlimChoice

variable {Bs : BoundaryStageBases C} {ZC : BoundaryInitialCoresSpec C}
  (Kc : BoundaryCompactSlimChoice Bs ZC)

theorem cover : ZC.union ∪ C.cuspCores ∪ Kc.piece ∪ Kc.M₂ = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases h1 : x ∈ interior (ZC.union ∪ C.cuspCores)
  · exact Or.inl (Or.inl (interior_subset h1))
  · have hM₁ : x ∈ ZC.M₁ := h1
    by_cases h2 : x ∈ relInterior ZC.M₁ Kc.piece
    · exact Or.inl (Or.inr (relInterior_subset_right _ _ h2))
    · exact Or.inr ⟨hM₁, h2⟩

theorem M₂_eq_edgePiece_union_remainder : Kc.M₂ = Kc.edgePiece ∪ Kc.remainder := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => hx.1) fun x hx => hx.1)
  by_cases h : x ∈ relInterior Kc.M₂ Kc.edgePiece
  · exact Or.inl (relInterior_subset_right _ _ h)
  · exact Or.inr ⟨hx, h⟩

end BoundaryCompactSlimChoice

theorem emptyDecomposition_corollaries {D : BoundaryAugmentedData S S.emptySlots}
    (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) :
    (C.emptyBoundaryDecomposition hc hF hz0).zero.union ∪ C.cuspCores ∪
        (C.emptyBoundaryDecomposition hc hF hz0).slim.piece ∪
        (C.emptyBoundaryDecomposition hc hF hz0).slim.M₂ = univ ∧
      IsCompact (C.emptyBoundaryDecomposition hc hF hz0).zero.M₁ ∧
      (C.emptyBoundaryDecomposition hc hF hz0).slim.M₂ =
        (C.emptyBoundaryDecomposition hc hF hz0).slim.edgePiece ∪
          (C.emptyBoundaryDecomposition hc hF hz0).slim.remainder :=
  ⟨(C.emptyBoundaryDecomposition hc hF hz0).slim.cover,
    (C.emptyBoundaryDecomposition hc hF hz0).zero.isCompact_M₁,
    (C.emptyBoundaryDecomposition hc hF hz0).slim.M₂_eq_edgePiece_union_remainder⟩

end DifferentialGeometry.Geometry.Collapse

end InterfaceCorollariesBody

import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCoresSat
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpec
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.MixedBoundary
import DifferentialGeometry.Topology.Handle.Manifold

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryGaf02Chain

def nativeStageMap_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) (st : Fin 3) :
    W.Carrier → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  fun p => Φ.stageProj st (C.stage st.succ p)

theorem nativeStageMap_two_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    C.nativeStageMap_BIFc 2 = C.stageMap 2 := by
  have hstage : C.stage (2 : Fin 3).succ = C.E := rfl
  exact congrArg
    (fun f : W.Carrier → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) =>
      fun p => Φ.stageProj 2 (f p))
    hstage

def stageRank_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) (st : Fin 3)
    (p : W.Carrier) : ℕ :=
  Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (C.stageMap st) p :
        TangentSpace W.model p →L[ℝ] BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :
      TangentSpace W.model p →ₗ[ℝ] BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)))

def edgePairRank_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) (p : W.Carrier) : ℕ :=
  Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (fun q => (C.stageMap 1 q, C.heightRatio q)) p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) × ℝ) :
      TangentSpace W.model p →ₗ[ℝ]
        BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) × ℝ))

end BoundaryGaf02Chain

structure BoundaryGaf02BasesCore_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  source : Fin 3 → Set W.Carrier
  isOpen_source : ∀ st, st ≠ 1 → IsOpen (source st)
  base : Fin 3 → Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))
  image_eq : ∀ st, C.stageMap st '' source st = base st
  circle_source_eq : source 0 = C.stageMap 0 ⁻¹' base 0
  edge_source_eq : source 1 = C.stageMap 1 ⁻¹' base 1 ∩ {p | C.heightRatio p ≤ 4 * Δ}
  slim_source_eq : source 2 = C.stageMap 2 ⁻¹' base 2
  circle_original_subset :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres_BIF 0, dist q j < 200 * S.rho j →
      ‖S.circleEta_BIF j q‖ ≤ 7 / 2 → q.val ∈ source 0
  edge_original_subset :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres_BIF 1, dist q j < 100 * Δ * S.rho j →
      |S.edgeEta_BIF j q| ≤ 7 / 2 * Δ → S.edgeHeightRaw q ≤ 7 / 2 * Δ → q.val ∈ interior (source 1)
  slim_original_subset :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres_BIF 2, dist q j < 1000000 * Δ * S.rho j →
      |S.slimEta_BIF j q| ≤ 350000 * Δ → q.val ∈ source 2
  edge_entry :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres_BIF 1, dist q j < 100 * Δ * S.rho j →
      |S.edgeEta_BIF j q| ≤ 7 / 2 * Δ → S.edgeHeightRaw q < 5 * Δ →
      C.heightRatio q.val ≤ 4 * Δ → q.val ∈ source 1
  heightRatio_continuous : Continuous C.heightRatio
  circle_localization :
    letI := inducedMetricSpace S.completion.metric
    ∀ p ∈ source 0, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres_BIF 0,
      dist q j < 200 * S.rho j ∧ ‖S.circleEta_BIF j q‖ < 401 / 100
  edge_localization :
    letI := inducedMetricSpace S.completion.metric
    ∀ p ∈ source 1, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres_BIF 1,
      dist q j < 100 * Δ * S.rho j ∧ |S.edgeEta_BIF j q| < 401 / 100 * Δ ∧
        S.edgeHeightRaw q < 401 / 100 * Δ
  slim_localization :
    letI := inducedMetricSpace S.completion.metric
    ∀ p ∈ source 2, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres_BIF 2,
      dist q j < 1000000 * Δ * S.rho j ∧ |S.slimEta_BIF j q| < 401 / 100 * (10 ^ 5 * Δ)
  proper : ∀ st, ∀ Kc ⊆ base st, IsCompact Kc → IsCompact (source st ∩ C.stageMap st ⁻¹' Kc)
  rank_eq : ∀ st, ∀ p ∈ source st, Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (C.stageMap st) p :
        TangentSpace W.model p →L[ℝ] BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :
      TangentSpace W.model p →ₗ[ℝ] BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))) =
    gafStageDim st
  inactive_empty : ∀ st (hc : Φ.stageCore st = ∅) (he : Φ.stageEnlargement st = ∅),
    C.slot st = .inactive hc he → source st = ∅ ∧ base st = ∅

structure BoundaryLaterSplit_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (source : Fin 3 → Set W.Carrier) (base : Fin 3 → Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))) : Type where
  nativeBase : Fin 3 → Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))
  later : Fin 3 → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)
  native_image_eq : ∀ st, C.nativeStageMap_BIFc st '' source st = nativeBase st
  native_scope : ∀ st (O : Cfs15StageOutput (gafStageDim st) Kj (Ξ st) (cw st)
      (Φ.stageCloud st) (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st)),
    C.slot st = .active O →
      nativeBase st ⊆ cfs15ZeroSet_C15 (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI
  base_eq : ∀ st, base st = later st '' nativeBase st
  final_factor : ∀ st p, C.stageMap st p = later st (C.nativeStageMap_BIFc st p)
  later_last : later 2 = id
  later_isEmbedding : ∀ st, IsEmbedding (fun x : nativeBase st => later st x)
  later_contDiffAt : ∀ st, ∀ y ∈ nativeBase st, ContDiffAt ℝ ∞ (later st) y
  later_retains : ∀ st (m : S.MarkerIdx_BAUGC), S.markerStage_BAUGC m = st →
    ∀ x : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count),
      later st x (Sum.inl (S.markerTag_BAUGC m)) = x (Sum.inl (S.markerTag_BAUGC m))

structure BoundaryEdgeParent_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (source : Fin 3 → Set W.Carrier) (base : Fin 3 → Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))) : Type where
  edgeParent : Set W.Carrier
  isOpen_edgeParent : IsOpen edgeParent
  edgeParent_cut : source 1 = edgeParent ∩ {p | C.heightRatio p ≤ 4 * Δ}
  edgeParent_subset : edgeParent ⊆ C.stageMap 1 ⁻¹' base 1
  edgeParent_smooth : ∀ p ∈ edgeParent,
    ContMDiffAt W.model 𝓘(ℝ, BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) ∞
      (C.stageMap 1) p ∧ ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ C.heightRatio p
  edgeParent_rank : ∀ p ∈ edgeParent, C.stageRank_BIFc 1 p = 1
  edgeParent_rank_two : ∀ p ∈ edgeParent, C.heightRatio p = 4 * Δ → C.edgePairRank_BIFc p = 2

structure BoundaryGaf02BasesV2 (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) : Type
    extends BoundaryGaf02BasesCore_BIFc C where
  split : BoundaryLaterSplit_BIFc C source base
  parent : BoundaryEdgeParent_BIFc C source base

namespace BoundaryGaf02BasesV2

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ} (Bs : BoundaryGaf02BasesV2 C)

abbrev nativeBase : Fin 3 → Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  Bs.split.nativeBase

abbrev later : Fin 3 → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  Bs.split.later

abbrev edgeParent : Set W.Carrier :=
  Bs.parent.edgeParent

def fibre (st : Fin 3) (y : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :
    Set W.Carrier :=
  Bs.source st ∩ C.stageMap st ⁻¹' {y}

theorem base_two_eq_nativeBase_BIFc : Bs.base 2 = Bs.nativeBase 2 := by
  rw [Bs.split.base_eq, Bs.split.later_last, image_id]

theorem base_subset_zeroSet_last_BIFc (O : Cfs15StageOutput (gafStageDim 2) Kj (Ξ 2) (cw 2)
    (Φ.stageCloud 2) (Φ.stageCloudEnlarged 2) (D.stageRadius 2 (Sg 2)) (D.stagePlane 2))
    (h : C.slot 2 = .active O) :
    Bs.base 2 ⊆ cfs15ZeroSet_C15 (Ξ 2) (D.stageRadius 2 (Sg 2)) (D.stagePlane 2) O.hI := by
  rw [Bs.base_two_eq_nativeBase_BIFc]
  exact Bs.split.native_scope 2 O h

theorem later_injOn_BIFc (st : Fin 3) : InjOn (Bs.later st) (Bs.nativeBase st) := by
  intro x hx y hy hxy
  have h := (Bs.split.later_isEmbedding st).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy
  exact congrArg Subtype.val h

theorem image_later_native_BIFc (st : Fin 3) :
    Bs.later st '' (C.nativeStageMap_BIFc st '' Bs.source st) = Bs.base st := by
  rw [Bs.split.native_image_eq, Bs.split.base_eq]

theorem source_one_subset_edgeParent_BIFc : Bs.source 1 ⊆ Bs.edgeParent := by
  rw [Bs.parent.edgeParent_cut]
  exact inter_subset_left

def toV1_BIFc (h : ∀ st (O : Cfs15StageOutput (gafStageDim st) Kj (Ξ st) (cw st)
      (Φ.stageCloud st) (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st)),
    C.slot st = .active O →
      Bs.base st ⊆ cfs15ZeroSet_C15 (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI) :
    BoundaryGaf02Bases C where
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

theorem toV1_source_BIFc (h : ∀ st (O : Cfs15StageOutput (gafStageDim st) Kj (Ξ st) (cw st)
      (Φ.stageCloud st) (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st)),
    C.slot st = .active O →
      Bs.base st ⊆ cfs15ZeroSet_C15 (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI) :
    (Bs.toV1_BIFc h).source = Bs.source ∧ (Bs.toV1_BIFc h).base = Bs.base :=
  ⟨rfl, rfl⟩

theorem base_subset_zeroSet_of_later_id_BIFc (hid : ∀ st, Bs.later st = id) (st : Fin 3)
    (O : Cfs15StageOutput (gafStageDim st) Kj (Ξ st) (cw st)
      (Φ.stageCloud st) (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st))
    (h : C.slot st = .active O) :
    Bs.base st ⊆ cfs15ZeroSet_C15 (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI := by
  rw [Bs.split.base_eq, show Bs.split.later st = id from hid st, image_id]
  exact Bs.split.native_scope st O h

end BoundaryGaf02BasesV2

namespace BoundaryGaf02Bases

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}

def ofV1_BIFc (Bs : BoundaryGaf02Bases C)
    (hfac : ∀ st p, C.stageMap st p = C.nativeStageMap_BIFc st p)
    (U : Set W.Carrier) (hU : IsOpen U)
    (hcut : Bs.source 1 = U ∩ {p | C.heightRatio p ≤ 4 * Δ})
    (hsub : U ⊆ C.stageMap 1 ⁻¹' Bs.base 1)
    (hsm : ∀ p ∈ U,
      ContMDiffAt W.model 𝓘(ℝ, BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) ∞
        (C.stageMap 1) p ∧ ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ C.heightRatio p)
    (hrk : ∀ p ∈ U, C.stageRank_BIFc 1 p = 1)
    (hrk2 : ∀ p ∈ U, C.heightRatio p = 4 * Δ → C.edgePairRank_BIFc p = 2) :
    BoundaryGaf02BasesV2 C where
  toBoundaryGaf02BasesCore_BIFc :=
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
      final_factor := hfac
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

end BoundaryGaf02Bases

namespace BoundaryGaf02Chain

variable {D : BoundaryAugmentedData S S.emptySlots_BIF}
  (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem stage_eq_of_emptySlots_BIFc (k : Fin 4) : C.stage k = S.boundaryOriginalMap := by
  simp only [BoundaryGaf02Chain.stage, Matrix.cons_val_zero, Matrix.cons_val_succ,
    BoundaryGaf02Chain.g₁, BoundaryGaf02Chain.g₂, BoundaryGaf02Chain.E,
    BoundaryGaf02Chain.Ψ, BoundarySupply.emptySlots_adjust_BIF, id_comp]
  fin_cases k <;> rfl

theorem stageMap_eq_native_of_emptySlots_BIFc (st : Fin 3) (p : W.Carrier) :
    C.stageMap st p = C.nativeStageMap_BIFc st p := by
  simp only [BoundaryGaf02Chain.stageMap, BoundaryGaf02Chain.nativeStageMap_BIFc,
    C.stage_eq_of_emptySlots_BIFc, C.E_eq_of_emptySlots_BIF]

def emptyBasesV2_BIFc (hc : ∀ st, S.stageCentres_BIF st = ∅) (hF : Continuous S.boundaryOriginalMap) :
    BoundaryGaf02BasesV2 C :=
  (C.emptyBases_BIF hc hF).ofV1_BIFc C.stageMap_eq_native_of_emptySlots_BIFc ∅ isOpen_empty
    (by simp [emptyBases_BIF]) (empty_subset _) (fun p hp => (notMem_empty p hp).elim)
    (fun p hp => (notMem_empty p hp).elim) (fun p hp => (notMem_empty p hp).elim)

theorem emptyBasesV2_eq_BIFc (hc : ∀ st, S.stageCentres_BIF st = ∅)
    (hF : Continuous S.boundaryOriginalMap) (st : Fin 3) :
    (C.emptyBasesV2_BIFc hc hF).source st = ∅ ∧ (C.emptyBasesV2_BIFc hc hF).base st = ∅ ∧
      (C.emptyBasesV2_BIFc hc hF).nativeBase st = ∅ ∧ (C.emptyBasesV2_BIFc hc hF).edgeParent = ∅ :=
  ⟨rfl, rfl, rfl, rfl⟩

end BoundaryGaf02Chain

end DifferentialGeometry.Geometry.Collapse

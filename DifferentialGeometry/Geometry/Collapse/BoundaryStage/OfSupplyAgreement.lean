module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.OfSupply
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Decomposition
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

namespace Chain

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}
  {D : BoundaryAugmentedData (S := S) Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

theorem newΨ_apply (P : BoundaryCollarWithProductOrSeparation W g K A δn
      (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (Φ' : Slots P M F) {D' : AugmentedData P M Bscale F Φ'} {Kj' : ℕ}
    {Ξ' Sg' eg' c' cw' : Fin 3 → ℝ} {bcut' bder' κ' : ℝ}
    (C : Chain D' Kj' Ξ' Sg' eg' c' cw' bcut' bder' κ') (st : Fin 3) :
    C.Ψ st = Φ'.adjust st (C.slot st).map := by
  unfold Chain.Ψ
  rfl

theorem legacyΨ_apply (Φ' : BoundaryInteriorSlots S)
    {D' : BoundaryAugmentedData (S := S) Φ'} {Kj' : ℕ}
    {Ξ' Sg' eg' c' cw' : Fin 3 → ℝ} {bcut' bder' κ' : ℝ}
    (C : Collapse.BoundaryStageChain (S := S) D' Kj' Ξ' Sg' eg' c' cw' bcut' bder' κ')
    (st : Fin 3) :
    C.Ψ st = Φ'.adjust st (C.slot st).map := by
  unfold Collapse.BoundaryStageChain.Ψ
  rfl

theorem Ψ_ofSupply (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (st : Fin 3) :
    (Chain.ofSupply S Φ C).Ψ st = C.Ψ st := by
  rw [newΨ_apply S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion)
    (OfSupply.BoundaryScale.ofSupply S) (OfSupply.BoundaryCharts.ofSupply S) (Slots.ofSupply S Φ)
    (Chain.ofSupply S Φ C)]
  rw [Chain.slot_ofSupply, StageSlot.map_ofSupply, Slots.adjust_ofSupply, legacyΨ_apply Φ C]

theorem E_ofSupply (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    (Chain.ofSupply S Φ C).E = C.E := by
  funext p
  simp only [Chain.E, Chain.g₁, Chain.g₂, Ψ_ofSupply, boundaryOriginalMap_ofSupply]
  rfl

theorem stage_ofSupply (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (k : Fin 4) : (Chain.ofSupply S Φ C).stage k = C.stage k := by
  fin_cases k <;>
    simp [Chain.stage, Collapse.BoundaryStageChain.stage, Chain.g₁, Chain.g₂,
      Collapse.BoundaryStageChain.g₁, Collapse.BoundaryStageChain.g₂,
      Ψ_ofSupply, E_ofSupply, boundaryOriginalMap_ofSupply] <;> rfl

theorem stageMap_ofSupply (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (st : Fin 3) : (Chain.ofSupply S Φ C).stageMap st = C.stageMap st := by
  funext p
  simp only [Chain.stageMap, Slots.stageProj_ofSupply, E_ofSupply]
  rfl

theorem nativeStageMap_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) (st : Fin 3) :
    (Chain.ofSupply S Φ C).nativeStageMap st = C.nativeStageMap st := by
  funext p
  simp only [Chain.nativeStageMap, Chain.stage_ofSupply, Slots.stageProj_ofSupply]
  rfl

theorem heightCoord_ofSupply
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      θ W g δn n B oM)
    (z : BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
      (Fin S.boundaryCollar.cusp.count)) :
    heightCoord (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) S.boundaryCollar z = S.heightCoord z :=
  rfl

theorem scale_ofSupply (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    (Chain.ofSupply S Φ C).scale = C.scale := by
  funext p
  simp only [Chain.scale, E_ofSupply, BoundaryStage.scaleMarker_ofSupply]
  rfl

theorem height_ofSupply (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    (Chain.ofSupply S Φ C).height = C.height := by
  funext p
  simp only [Chain.height, E_ofSupply]
  rfl

theorem heightRatio_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    (Chain.ofSupply S Φ C).heightRatio = C.heightRatio := by
  funext p
  simp only [Chain.heightRatio, height_ofSupply, scale_ofSupply]
  rfl

theorem edgePairRank_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) (p : W.Carrier) :
    (Chain.ofSupply S Φ C).edgePairRank p = C.edgePairRank p := by
  have hpair : (fun q => ((Chain.ofSupply S Φ C).stageMap 1 q,
      (Chain.ofSupply S Φ C).heightRatio q)) =
      (fun q => (C.stageMap 1 q, C.heightRatio q)) := by
    funext q
    rw [Chain.stageMap_ofSupply, Chain.heightRatio_ofSupply]
    rfl
  unfold Chain.edgePairRank Collapse.BoundaryStageChain.edgePairRank
  exact congrArg (fun f => Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model f p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
            (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
            (Fin S.boundaryCollar.cusp.count) × ℝ) :
        TangentSpace W.model p →ₗ[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
            (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
            (Fin S.boundaryCollar.cusp.count) × ℝ))) hpair

theorem stageRank_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (st : Fin 3) (p : W.Carrier) :
    (Chain.ofSupply S Φ C).stageRank st p = C.stageRank st p := by
  unfold Chain.stageRank Collapse.BoundaryStageChain.stageRank
  exact congrArg (fun f => Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model f p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
            (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
            (Fin S.boundaryCollar.cusp.count)) :
      TangentSpace W.model p →ₗ[ℝ]
        BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
          (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
          (Fin S.boundaryCollar.cusp.count)))) (Chain.stageMap_ofSupply C st)

theorem zeroMarker_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (k : ZeroIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    (Chain.ofSupply S Φ C).zeroMarker k = C.zeroMarker k := by
  funext p
  simp only [Chain.zeroMarker, E_ofSupply]
  rfl

theorem zeroCoord_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (k : ZeroIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    (Chain.ofSupply S Φ C).zeroCoord k = C.zeroCoord k := by
  funext p
  simp only [Chain.zeroCoord, E_ofSupply]
  rfl

theorem cuspCore_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (i : Fin S.boundaryCollar.cusp.count) :
    (Chain.ofSupply S Φ C).cuspCore i = C.cuspCore i := by
  simp only [Chain.cuspCore, Chain.markerPair, E_ofSupply]
  rfl

theorem cuspFront_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (i : Fin S.boundaryCollar.cusp.count) :
    (Chain.ofSupply S Φ C).cuspFront i = C.cuspFront i := by
  simp only [Chain.cuspFront, Chain.markerPair, E_ofSupply]
  rfl

theorem cuspCores_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    (Chain.ofSupply S Φ C).cuspCores = C.cuspCores := by
  simp only [Chain.cuspCores, cuspCore_ofSupply]
  rfl

theorem actualZeroDomain_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (k : ZeroIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    (Chain.ofSupply S Φ C).actualZeroDomain k = C.actualZeroDomain k := by
  ext p
  unfold Chain.actualZeroDomain Collapse.BoundaryStageChain.actualZeroDomain
  rw [zeroMarker_ofSupply, zeroCoord_ofSupply, zeroRadius_ofSupply]
  rfl

theorem actualZeroFace_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ)
    (k : ZeroIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    (Chain.ofSupply S Φ C).actualZeroFace k = C.actualZeroFace k := by
  ext p
  unfold Chain.actualZeroFace Collapse.BoundaryStageChain.actualZeroFace
  rw [zeroMarker_ofSupply, zeroCoord_ofSupply, zeroRadius_ofSupply]

theorem zeroDomainCuspCoreInteriorComplement_ofSupply
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    (Chain.ofSupply S Φ C).zeroDomainCuspCoreInteriorComplement =
      C.zeroDomainCuspCoreInteriorComplement := by
  simp only [Chain.zeroDomainCuspCoreInteriorComplement, actualZeroDomain_ofSupply,
    cuspCores_ofSupply]
  rfl

end Chain

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}
  {D : BoundaryAugmentedData (S := S) Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ}

namespace Chain

theorem slot_eq_inactive_of_ofSupply {st : Fin 3} {hc : Φ.stageCore st = ∅}
    {he : Φ.stageEnlargement st = ∅}
    (h : (Chain.ofSupply S Φ C).slot st = StageSlot.inactive hc he) :
    C.slot st = Collapse.BoundaryStageSlot.inactive hc he := by
  rw [Chain.slot_ofSupply] at h
  cases hσ : C.slot st with
  | active O =>
    rw [hσ] at h
    cases h
  | inactive _ _ => rfl

end Chain

namespace BasesCore

def ofSupply (Bs : Collapse.BoundaryStageBasesCore C) : BasesCore (Chain.ofSupply S Φ C) where
  source := Bs.source
  isOpen_source := Bs.isOpen_source
  base := Bs.base
  image_eq st := by
    rw [Chain.stageMap_ofSupply]
    exact Bs.image_eq st
  circle_source_eq := by
    rw [Chain.stageMap_ofSupply]
    exact Bs.circle_source_eq
  edge_source_eq := by
    rw [Chain.stageMap_ofSupply, Chain.heightRatio_ofSupply]
    exact Bs.edge_source_eq
  slim_source_eq := by
    rw [Chain.stageMap_ofSupply]
    exact Bs.slim_source_eq
  circle_original_subset := Bs.circle_original_subset
  edge_original_subset := Bs.edge_original_subset
  slim_original_subset := Bs.slim_original_subset
  edge_entry := by
    rw [Chain.heightRatio_ofSupply]
    exact Bs.edge_entry
  heightRatio_continuous := by
    rw [Chain.heightRatio_ofSupply]
    exact Bs.heightRatio_continuous
  circle_localization := Bs.circle_localization
  edge_localization := Bs.edge_localization
  slim_localization := Bs.slim_localization
  proper st Kc hK hKc := by
    rw [Chain.stageMap_ofSupply]
    exact Bs.proper st Kc hK hKc
  rank_eq st p hp := by
    rw [Chain.stageMap_ofSupply]
    exact Bs.rank_eq st p hp
  inactive_empty st hc he h := Bs.inactive_empty st hc he (Chain.slot_eq_inactive_of_ofSupply h)

theorem source_ofSupply (Bs : Collapse.BoundaryStageBasesCore C) :
    (ofSupply Bs).source = Bs.source :=
  rfl

theorem base_ofSupply (Bs : Collapse.BoundaryStageBasesCore C) :
    (ofSupply Bs).base = Bs.base :=
  rfl

end BasesCore

namespace LaterSplit

def ofSupply {source : Fin 3 → Set W.Carrier}
    {base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (L : Collapse.BoundaryLaterSplit C source base) :
    LaterSplit (Chain.ofSupply S Φ C) source base where
  nativeBase := L.nativeBase
  later := L.later
  native_image_eq st := by
    rw [Chain.nativeStageMap_ofSupply]
    exact L.native_image_eq st
  base_eq := L.base_eq
  stageMap_eq_later_nativeStageMap st p := by
    rw [Chain.stageMap_ofSupply, Chain.nativeStageMap_ofSupply]
    exact L.stageMap_eq_later_nativeStageMap st p
  later_last := L.later_last
  later_isEmbedding := L.later_isEmbedding
  later_contDiffAt := L.later_contDiffAt
  later_retains st m hm x := by
    rw [markerTag_ofSupply S m]
    exact L.later_retains st m ((markerStage_ofSupply S m).symm.trans hm) x

theorem nativeBase_ofSupply {source : Fin 3 → Set W.Carrier}
    {base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (L : Collapse.BoundaryLaterSplit C source base) :
    (ofSupply L).nativeBase = L.nativeBase :=
  rfl

theorem later_ofSupply {source : Fin 3 → Set W.Carrier}
    {base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (L : Collapse.BoundaryLaterSplit C source base) :
    (ofSupply L).later = L.later :=
  rfl

end LaterSplit

namespace EdgeParent

def ofSupply {source : Fin 3 → Set W.Carrier}
    {base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (E : Collapse.BoundaryEdgeParent C source base) :
    EdgeParent (Chain.ofSupply S Φ C) source base where
  edgeParent := E.edgeParent
  isOpen_edgeParent := E.isOpen_edgeParent
  edgeParent_cut := by
    rw [Chain.heightRatio_ofSupply]
    exact E.edgeParent_cut
  edgeParent_subset := by
    rw [Chain.stageMap_ofSupply]
    exact E.edgeParent_subset
  edgeParent_smooth p hp := by
    obtain ⟨h1, h2⟩ := E.edgeParent_smooth p hp
    refine ⟨?_, ?_⟩
    · rw [Chain.stageMap_ofSupply]
      exact h1
    · rw [Chain.heightRatio_ofSupply]
      exact h2
  edgeParent_rank p hp := (Chain.stageRank_ofSupply C 1 p).trans (E.edgeParent_rank p hp)
  edgeParent_rank_two p hp h :=
    (Chain.edgePairRank_ofSupply C p).trans
      (E.edgeParent_rank_two p hp ((congrFun (Chain.heightRatio_ofSupply C) p).symm.trans h))

theorem edgeParent_ofSupply {source : Fin 3 → Set W.Carrier}
    {base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (E : Collapse.BoundaryEdgeParent C source base) :
    (ofSupply E).edgeParent = E.edgeParent :=
  rfl

end EdgeParent

namespace Bases

def ofSupply (Bs : Collapse.Bases C) : Bases (Chain.ofSupply S Φ C) where
  toBasesCore := BasesCore.ofSupply Bs.toBoundaryStageBasesCore
  split := LaterSplit.ofSupply Bs.split
  parent := EdgeParent.ofSupply Bs.parent

variable (Bs : Collapse.Bases C)

theorem toBasesCore_ofSupply :
    (ofSupply Bs).toBasesCore = BasesCore.ofSupply Bs.toBoundaryStageBasesCore :=
  rfl

theorem split_ofSupply : (ofSupply Bs).split = LaterSplit.ofSupply Bs.split :=
  rfl

theorem parent_ofSupply : (ofSupply Bs).parent = EdgeParent.ofSupply Bs.parent :=
  rfl

theorem source_ofSupply : (ofSupply Bs).source = Bs.source :=
  rfl

theorem base_ofSupply : (ofSupply Bs).base = Bs.base :=
  rfl

theorem nativeBase_ofSupply : (ofSupply Bs).nativeBase = Bs.nativeBase :=
  rfl

theorem later_ofSupply : (ofSupply Bs).later = Bs.later :=
  rfl

theorem edgeParent_ofSupply : (ofSupply Bs).edgeParent = Bs.edgeParent :=
  rfl

theorem fibre_ofSupply (st : Fin 3)
    (y : BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
      (Fin S.boundaryCollar.cusp.count)) :
    (ofSupply Bs).fibre st y = Bs.fibre st y := by
  rw [Bases.fibre, Chain.stageMap_ofSupply]
  rfl

theorem slimBaseDomain_ofSupply : (ofSupply Bs).slimBaseDomain = Bs.slimBaseDomain := by
  rw [Bases.slimBaseDomain, Chain.stageMap_ofSupply,
    Chain.zeroDomainCuspCoreInteriorComplement_ofSupply]
  rfl

end Bases

namespace BoundaryZeroDefining

def ofSupply (Zd : Collapse.BoundaryZeroDefining C) :
    BoundaryZeroDefining (Chain.ofSupply S Φ C) where
  defFn := Zd.defFn
  defFn_smooth := Zd.defFn_smooth
  defFn_regular := Zd.defFn_regular
  domain_eq k := by
    rw [Chain.actualZeroDomain_ofSupply]
    exact Zd.domain_eq k
  face_eq k := by
    rw [Chain.actualZeroFace_ofSupply]
    exact Zd.face_eq k
  frontier_eq k := by
    rw [Chain.actualZeroDomain_ofSupply, Chain.actualZeroFace_ofSupply]
    exact Zd.frontier_eq k
  ratio_near k := by
    rw [Chain.actualZeroFace_ofSupply, Chain.zeroMarker_ofSupply, Chain.zeroCoord_ofSupply]
    exact Zd.ratio_near k
  transport k := by
    rw [Chain.actualZeroDomain_ofSupply, Chain.actualZeroFace_ofSupply]
    exact Zd.transport k

theorem defFn_ofSupply (Zd : Collapse.BoundaryZeroDefining C) :
    (ofSupply Zd).defFn = Zd.defFn :=
  rfl

end BoundaryZeroDefining

namespace BoundaryZeroDomains

def ofSupply {Bs : Collapse.Bases C} (Z : Collapse.BoundaryZeroDomains C Bs) :
    BoundaryZeroDomains (Chain.ofSupply S Φ C) (Bases.ofSupply Bs) where
  toBoundaryZeroDefining := BoundaryZeroDefining.ofSupply Z.toBoundaryZeroDefining
  domain_subset_ball k := by
    rw [Chain.actualZeroDomain_ofSupply]
    exact Z.domain_subset_ball k
  zero_cover k q hq := by
    rw [Chain.actualZeroDomain_ofSupply]
    exact Z.zero_cover k q hq
  isCompact_domain k := by
    rw [Chain.actualZeroDomain_ofSupply]
    exact Z.isCompact_domain k
  pairwise_disjoint := by
    rw [show (Chain.ofSupply S Φ C).actualZeroDomain = C.actualZeroDomain from
      funext (Chain.actualZeroDomain_ofSupply C)]
    exact Z.pairwise_disjoint
  face_param k := by
    rw [Chain.actualZeroFace_ofSupply]
    exact Z.face_param k
  face_saturated st hst p hp q hq hpq hpM := by
    rw [Chain.stageMap_ofSupply] at hpq
    rw [show (Chain.ofSupply S Φ C).actualZeroDomain = C.actualZeroDomain from
      funext (Chain.actualZeroDomain_ofSupply C), Chain.cuspCores_ofSupply] at hpM ⊢
    exact Z.face_saturated st hst p hp q hq hpq hpM

theorem toBoundaryZeroDefining_ofSupply {Bs : Collapse.Bases C}
    (Z : Collapse.BoundaryZeroDomains C Bs) :
    (ofSupply Z).toBoundaryZeroDefining =
      BoundaryZeroDefining.ofSupply Z.toBoundaryZeroDefining :=
  rfl

theorem defFn_ofSupply {Bs : Collapse.Bases C} (Z : Collapse.BoundaryZeroDomains C Bs) :
    (ofSupply Z).defFn = Z.defFn :=
  rfl

end BoundaryZeroDomains

namespace BoundarySmoothWholeFiberSpec

theorem ofSupply {Bs : Collapse.Bases C} (WF : Collapse.BoundarySmoothWholeFiberSpec C Bs) :
    BoundarySmoothWholeFiberSpec (Chain.ofSupply S Φ C) (Bases.ofSupply Bs) where
  circle_chart y hy := by
    rw [Chain.stageMap_ofSupply]
    exact WF.circle_chart y hy
  slim_chart y hy := by
    rw [Chain.stageMap_ofSupply]
    exact WF.slim_chart y hy
  edge_chart y hy := by
    rw [Chain.stageMap_ofSupply, Chain.heightRatio_ofSupply]
    exact WF.edge_chart y hy
  source_buffered := WF.source_buffered

end BoundarySmoothWholeFiberSpec

namespace CompactSlimChoice

def ofSupply {Bs : Collapse.Bases C} (Kc : Collapse.CompactSlimChoice Bs) :
    CompactSlimChoice (Bases.ofSupply Bs) where
  arcCount := Kc.arcCount
  arc := Kc.arc
  arc_smooth := Kc.arc_smooth
  arc_injOn := Kc.arc_injOn
  arc_deriv := Kc.arc_deriv
  arc_disjoint := Kc.arc_disjoint
  arc_subset_base := Kc.arc_subset_base
  slabs_subset := by
    rw [Chain.stageMap_ofSupply]
    exact Kc.slabs_subset
  faces_subset := by
    rw [Chain.stageMap_ofSupply, Chain.zeroDomainCuspCoreInteriorComplement_ofSupply]
    exact Kc.faces_subset
  piece_regular := by
    rw [Chain.stageMap_ofSupply, Bases.slimBaseDomain_ofSupply]
    exact Kc.piece_regular

variable {Bs : Collapse.Bases C} (Kc : Collapse.CompactSlimChoice Bs)

theorem arcCount_ofSupply : (ofSupply Kc).arcCount = Kc.arcCount :=
  rfl

theorem arc_ofSupply : (ofSupply Kc).arc = Kc.arc :=
  rfl

theorem K₃_ofSupply : (ofSupply Kc).K₃ = Kc.K₃ :=
  rfl

theorem piece_ofSupply : (ofSupply Kc).piece = Kc.piece := by
  rw [CompactSlimChoice.piece, Chain.stageMap_ofSupply, Bases.slimBaseDomain_ofSupply]
  rfl

theorem M₂_ofSupply : (ofSupply Kc).M₂ = Kc.M₂ := by
  rw [CompactSlimChoice.M₂, Chain.zeroDomainCuspCoreInteriorComplement_ofSupply, piece_ofSupply]
  rfl

theorem edgePiece_ofSupply : (ofSupply Kc).edgePiece = Kc.edgePiece := by
  rw [CompactSlimChoice.edgePiece, M₂_ofSupply]
  rfl

theorem remainder_ofSupply : (ofSupply Kc).remainder = Kc.remainder := by
  rw [CompactSlimChoice.remainder, M₂_ofSupply, edgePiece_ofSupply]
  rfl

theorem verticalFace_ofSupply : (ofSupply Kc).verticalFace = Kc.verticalFace := by
  rw [CompactSlimChoice.verticalFace, edgePiece_ofSupply, Chain.heightRatio_ofSupply]
  rfl

theorem horizontalFace_ofSupply : (ofSupply Kc).horizontalFace = Kc.horizontalFace := by
  rw [CompactSlimChoice.horizontalFace, M₂_ofSupply]
  rfl

theorem edgeFaceSet_ofSupply (ℓ : (ofSupply Kc).EdgeFaceLabel) :
    (ofSupply Kc).edgeFaceSet ℓ = Kc.edgeFaceSet ℓ := by
  rcases ℓ with k | i | je
  · exact Chain.actualZeroFace_ofSupply C k
  · exact Chain.cuspFront_ofSupply C i
  · exact Bases.fibre_ofSupply Bs 2 _

end CompactSlimChoice

namespace RelativeEdgeRestriction

def ofSupply {Bs : Collapse.Bases C} {Kc : Collapse.CompactSlimChoice Bs}
    (er : Collapse.RelativeEdgeRestriction Kc) :
    RelativeEdgeRestriction (CompactSlimChoice.ofSupply Kc) where
  faceFun := er.faceFun
  saturated := by
    rw [CompactSlimChoice.M₂_ofSupply, Chain.stageMap_ofSupply]
    exact er.saturated
  base_eq := by
    rw [CompactSlimChoice.M₂_ofSupply, Chain.stageMap_ofSupply]
    exact er.base_eq
  face_continuousOn ℓ := by
    rw [Chain.stageMap_ofSupply]
    exact er.face_continuousOn ℓ
  face_smooth ℓ p hp h := by
    rw [Chain.stageMap_ofSupply] at h ⊢
    exact er.face_smooth ℓ p hp h
  regular ℓ p hp h := by
    rw [Chain.stageMap_ofSupply] at h ⊢
    exact er.regular ℓ p hp h
  transverse ℓ p hp h hT := by
    rw [Chain.stageMap_ofSupply] at h ⊢
    rw [Chain.heightRatio_ofSupply] at hT ⊢
    exact er.transverse ℓ p hp h hT
  face_label ℓ p hp h := by
    rw [CompactSlimChoice.M₂_ofSupply] at hp
    rw [Chain.stageMap_ofSupply] at h
    rw [CompactSlimChoice.edgeFaceSet_ofSupply]
    exact er.face_label ℓ p hp h
  face_complete p hp := by
    rw [CompactSlimChoice.horizontalFace_ofSupply] at hp
    rw [Chain.stageMap_ofSupply]
    exact er.face_complete p hp
  local_single y hy ℓ h := by
    rw [CompactSlimChoice.M₂_ofSupply, Chain.stageMap_ofSupply] at hy
    exact er.local_single y hy ℓ h

theorem faceFun_ofSupply {Bs : Collapse.Bases C} {Kc : Collapse.CompactSlimChoice Bs}
    (er : Collapse.RelativeEdgeRestriction Kc) :
    (ofSupply er).faceFun = er.faceFun :=
  rfl

end RelativeEdgeRestriction

namespace Decomposition

def ofSupply (dec : Collapse.Decomposition C) : Decomposition (Chain.ofSupply S Φ C) where
  bases := Bases.ofSupply dec.bases
  fibres := BoundarySmoothWholeFiberSpec.ofSupply dec.fibres.toBoundarySmoothWholeFiberSpec
  zero := BoundaryZeroDomains.ofSupply dec.zero
  slim := CompactSlimChoice.ofSupply dec.slim
  edge := RelativeEdgeRestriction.ofSupply dec.edge

variable (dec : Collapse.Decomposition C)

theorem bases_ofSupply : (ofSupply dec).bases = Bases.ofSupply dec.bases :=
  rfl

theorem zero_ofSupply : (ofSupply dec).zero = BoundaryZeroDomains.ofSupply dec.zero :=
  rfl

theorem slim_ofSupply : (ofSupply dec).slim = CompactSlimChoice.ofSupply dec.slim :=
  rfl

theorem edge_ofSupply : (ofSupply dec).edge = RelativeEdgeRestriction.ofSupply dec.edge :=
  rfl

end Decomposition

namespace BoundaryDecompositionSourceBufferedFive

def ofSupply (dec : Collapse.BoundaryDecompositionSourceBufferedFive C) :
    BoundaryDecompositionSourceBufferedFive (Chain.ofSupply S Φ C) where
  bases := Bases.ofSupply dec.bases
  fibres := BoundarySmoothWholeFiberSpec.ofSupply dec.fibres
  zero := BoundaryZeroDomains.ofSupply dec.zero
  slim := CompactSlimChoice.ofSupply dec.slim
  edge := RelativeEdgeRestriction.ofSupply dec.edge

variable (dec : Collapse.BoundaryDecompositionSourceBufferedFive C)

theorem bases_ofSupply : (ofSupply dec).bases = Bases.ofSupply dec.bases :=
  rfl

theorem zero_ofSupply : (ofSupply dec).zero = BoundaryZeroDomains.ofSupply dec.zero :=
  rfl

theorem slim_ofSupply : (ofSupply dec).slim = CompactSlimChoice.ofSupply dec.slim :=
  rfl

theorem edge_ofSupply : (ofSupply dec).edge = RelativeEdgeRestriction.ofSupply dec.edge :=
  rfl

theorem fibre_ofSupply (st : Fin 3)
    (y : BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
      (Fin S.boundaryCollar.cusp.count)) :
    (ofSupply dec).bases.fibre st y = dec.bases.fibre st y :=
  Bases.fibre_ofSupply dec.bases st y

theorem piece_ofSupply : (ofSupply dec).slim.piece = dec.slim.piece :=
  CompactSlimChoice.piece_ofSupply dec.slim

theorem M₂_ofSupply : (ofSupply dec).slim.M₂ = dec.slim.M₂ :=
  CompactSlimChoice.M₂_ofSupply dec.slim

theorem edgePiece_ofSupply : (ofSupply dec).slim.edgePiece = dec.slim.edgePiece :=
  CompactSlimChoice.edgePiece_ofSupply dec.slim

theorem remainder_ofSupply : (ofSupply dec).slim.remainder = dec.slim.remainder :=
  CompactSlimChoice.remainder_ofSupply dec.slim

theorem verticalFace_ofSupply : (ofSupply dec).slim.verticalFace = dec.slim.verticalFace :=
  CompactSlimChoice.verticalFace_ofSupply dec.slim

theorem horizontalFace_ofSupply :
    (ofSupply dec).slim.horizontalFace = dec.slim.horizontalFace :=
  CompactSlimChoice.horizontalFace_ofSupply dec.slim

theorem faceFun_ofSupply : (ofSupply dec).edge.faceFun = dec.edge.faceFun :=
  rfl

end BoundaryDecompositionSourceBufferedFive

theorem circleFaceSet_ofSupply {Bs : Collapse.Bases C} (Kc : Collapse.CompactSlimChoice Bs)
    (f : CircleFaceLabel (CompactSlimChoice.ofSupply Kc)) :
    circleFaceSet (CompactSlimChoice.ofSupply Kc) f = Collapse.circleFaceSet Kc f := by
  rcases f with ℓ | _
  · exact CompactSlimChoice.edgeFaceSet_ofSupply Kc ℓ
  · exact CompactSlimChoice.verticalFace_ofSupply Kc

theorem CircleBaseCornerCharts.ofSupply {Bs : Collapse.Bases C}
    {Kc : Collapse.CompactSlimChoice Bs} (h : Collapse.CircleBaseCornerCharts Kc) :
    CircleBaseCornerCharts (CompactSlimChoice.ofSupply Kc) := by
  have hF : (Bases.ofSupply Bs).fibre = Bs.fibre :=
    funext fun st => funext fun y => Bases.fibre_ofSupply Bs st y
  have hL : circleFaceSet (CompactSlimChoice.ofSupply Kc) = Collapse.circleFaceSet Kc :=
    funext (circleFaceSet_ofSupply Kc)
  unfold CircleBaseCornerCharts
  rw [Chain.stageMap_ofSupply, CompactSlimChoice.remainder_ofSupply, hF, hL]
  exact h

theorem CircleBaseCorners.ofSupply {Bs : Collapse.Bases C}
    {Kc : Collapse.CompactSlimChoice Bs} (h : Collapse.CircleBaseCorners Kc) :
    CircleBaseCorners (CompactSlimChoice.ofSupply Kc) := by
  have hF : (Bases.ofSupply Bs).fibre = Bs.fibre :=
    funext fun st => funext fun y => Bases.fibre_ofSupply Bs st y
  have hL : circleFaceSet (CompactSlimChoice.ofSupply Kc) = Collapse.circleFaceSet Kc :=
    funext (circleFaceSet_ofSupply Kc)
  unfold CircleBaseCorners
  rw [Chain.stageMap_ofSupply, CompactSlimChoice.remainder_ofSupply, hF, hL]
  exact h

namespace Chain

theorem boundaryCuspCoreSpec_ofSupply
    (h : BoundaryCollar.BoundaryCuspCoreSpec S.boundaryCollar.toBoundaryCollar
      (chainBoundaryU C.E) (chainBoundaryV C.E) S.zeroBall) :
    BoundaryCollar.BoundaryCuspCoreSpec S.boundaryCollar.toBoundaryCollar
      (chainBoundaryU (Chain.ofSupply S Φ C).E) (chainBoundaryV (Chain.ofSupply S Φ C).E)
      (Chain.zeroBall (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
        (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) := by
  rw [Chain.E_ofSupply]
  exact
    { h with
      disjoint_original_zero_balls := fun i k =>
        h.disjoint_original_zero_balls i
          (Subtype.mk k.1 ((Set.Finite.mem_toFinset _).mp k.2)) }

end Chain

theorem BoundaryGeometricExportsSourceBufferedFive.ofSupply
    {dec : Collapse.BoundaryDecompositionSourceBufferedFive C}
    (geom : Collapse.BoundaryGeometricExportsSourceBufferedFive C dec) :
    BoundaryGeometricExportsSourceBufferedFive (Chain.ofSupply S Φ C)
      (BoundaryDecompositionSourceBufferedFive.ofSupply dec) := by
  have hF : (BoundaryDecompositionSourceBufferedFive.ofSupply dec).bases.fibre =
      dec.bases.fibre :=
    funext fun st => funext fun y =>
      BoundaryDecompositionSourceBufferedFive.fibre_ofSupply dec st y
  have hZ : (Chain.ofSupply S Φ C).actualZeroFace = C.actualZeroFace :=
    funext (Chain.actualZeroFace_ofSupply C)
  have hCore : (Chain.ofSupply S Φ C).cuspCore = C.cuspCore :=
    funext (Chain.cuspCore_ofSupply C)
  have hFront : (Chain.ofSupply S Φ C).cuspFront = C.cuspFront :=
    funext (Chain.cuspFront_ofSupply C)
  have hMap : (Chain.ofSupply S Φ C).stageMap = C.stageMap :=
    funext (Chain.stageMap_ofSupply C)
  refine
    { edgeFacesSmooth := geom.edgeFacesSmooth
      zeroSlim := ?_
      cusp := Chain.boundaryCuspCoreSpec_ofSupply geom.cusp
      cuspProduct := ?_
      cuspCollar := ?_
      diskRim := ?_
      buffer := ?_
      frontierM₁ := ?_
      frontSlim := ?_
      faces := ?_
      pieces := ?_
      circleCorners := CircleBaseCornerCharts.ofSupply geom.circleCorners
      partition := ?_
      cuspFace := ?_ }
  · rw [hZ, hF]
    exact geom.zeroSlim
  · rw [hCore, hFront]
    exact geom.cuspProduct
  · rw [hCore, hFront]
    exact geom.cuspCollar
  · rw [hF, Chain.heightRatio_ofSupply, hMap]
    exact geom.diskRim
  · rw [Chain.zeroDomainCuspCoreInteriorComplement_ofSupply]
    exact geom.buffer
  · rw [Chain.zeroDomainCuspCoreInteriorComplement_ofSupply, hZ, hFront]
    exact geom.frontierM₁
  · rw [hFront, hF]
    exact geom.frontSlim
  · rw [BoundaryDecompositionSourceBufferedFive.piece_ofSupply,
      BoundaryDecompositionSourceBufferedFive.M₂_ofSupply,
      Chain.zeroDomainCuspCoreInteriorComplement_ofSupply]
    exact geom.faces
  · rw [BoundaryDecompositionSourceBufferedFive.edgePiece_ofSupply,
      BoundaryDecompositionSourceBufferedFive.remainder_ofSupply,
      BoundaryDecompositionSourceBufferedFive.M₂_ofSupply,
      BoundaryDecompositionSourceBufferedFive.verticalFace_ofSupply,
      BoundaryDecompositionSourceBufferedFive.horizontalFace_ofSupply, hMap]
    exact geom.pieces
  · rw [BoundaryDecompositionSourceBufferedFive.M₂_ofSupply,
      BoundaryDecompositionSourceBufferedFive.horizontalFace_ofSupply,
      BoundaryDecompositionSourceBufferedFive.remainder_ofSupply, hMap, hF]
    exact geom.partition
  · rw [hFront, hF, BoundaryDecompositionSourceBufferedFive.piece_ofSupply,
      BoundaryDecompositionSourceBufferedFive.remainder_ofSupply,
      BoundaryDecompositionSourceBufferedFive.edgePiece_ofSupply]
    exact geom.cuspFace

theorem BoundaryGeometricExportsWithCircleCorners.ofSupply
    {dec : Collapse.BoundaryDecompositionSourceBufferedFive C}
    (geom : Collapse.BoundaryGeometricExportsWithCircleCorners C dec) :
    BoundaryGeometricExportsWithCircleCorners (Chain.ofSupply S Φ C)
      (BoundaryDecompositionSourceBufferedFive.ofSupply dec) :=
  BoundaryGeometricExportsWithCircleCorners.ofExportsWithSmoothFibres
    (BoundaryGeometricExportsSourceBufferedFive.ofSupply geom.toExportsWithSmoothFibres)
    (CircleBaseCorners.ofSupply geom.circleCorners)

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlas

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
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace Bases

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} (Bs : Bases C)

def slimPieceOf (Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) :
    Set W.Carrier :=
  Bs.source 2 ∩ C.stageMap 2 ⁻¹' (Kset ∩ Bs.slimBaseDomain)

def M₂Of (Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) :
    Set W.Carrier :=
  C.zeroDomainCuspCoreInteriorComplement \ relInterior C.zeroDomainCuspCoreInteriorComplement (Bs.slimPieceOf Kset)

end Bases

structure BoundarySlimCut {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : Bases C)
    (Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) : Prop where
  subset_base : Kset ⊆ Bs.base 2
  isCompact : IsCompact Kset
  slabs_subset : C.stageMap 2 '' (Subtype.val '' S.slimSlabs) ⊆ relInterior (Bs.base 2) Kset
  faces_subset : C.stageMap 2 '' (frontier C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) ⊆
    relInterior (Bs.base 2) Kset
  piece_regular : closure (interior (Bs.slimPieceOf Kset)) = Bs.slimPieceOf Kset

structure BoundarySlimChartIntervals {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : Bases C) {ι : Type*} (At : GraphAtlas1 ι (Bs.base 2)) : Type _ where
  count : ℕ
  chart : Fin count → ι
  lo : Fin count → ℝ
  hi : Fin count → ℝ
  lo_lt_hi : ∀ r, lo r < hi r
  Icc_subset : ∀ r, Icc (lo r) (hi r) ⊆ At.dom (chart r)
  ends_distinct : Injective fun e : Fin count × Bool =>
    At.param (chart e.1) (if e.2 then hi e.1 else lo e.1)
  slabs_subset : C.stageMap 2 '' (Subtype.val '' S.slimSlabs) ⊆
    relInterior (Bs.base 2) (⋃ r, At.param (chart r) '' Icc (lo r) (hi r))
  faces_subset : C.stageMap 2 '' (frontier C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) ⊆
    relInterior (Bs.base 2) (⋃ r, At.param (chart r) '' Icc (lo r) (hi r))
  piece_regular : closure (interior (Bs.slimPieceOf
      (⋃ r, At.param (chart r) '' Icc (lo r) (hi r)))) =
    Bs.slimPieceOf (⋃ r, At.param (chart r) '' Icc (lo r) (hi r))

namespace BoundarySlimChartIntervals

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  {ι : Type*} {At : GraphAtlas1 ι (Bs.base 2)} (Ki : Collapse.BoundarySlimChartIntervals Bs At)

def K₃ : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ⋃ r, At.param (Ki.chart r) '' Icc (Ki.lo r) (Ki.hi r)

theorem slimCut : BoundarySlimCut Bs Ki.K₃ where
  subset_base := iUnion_subset fun r => by
    rintro _ ⟨t, ht, rfl⟩
    exact At.param_mem (Ki.Icc_subset r ht)
  isCompact := isCompact_iUnion fun r => isCompact_Icc.image_of_continuousOn
    ((At.param_smooth (Ki.chart r)).continuousOn.mono (Ki.Icc_subset r))
  slabs_subset := Ki.slabs_subset
  faces_subset := Ki.faces_subset
  piece_regular := Ki.piece_regular

end BoundarySlimChartIntervals

namespace CompactSlimChoice

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (Kc : CompactSlimChoice Bs)

theorem piece_eq_slimPieceOf : Kc.piece = Bs.slimPieceOf Kc.K₃ :=
  rfl

theorem M₂_eq_M₂Of : Kc.M₂ = Bs.M₂Of Kc.K₃ :=
  rfl

theorem slimCut : BoundarySlimCut Bs Kc.K₃ where
  subset_base := iUnion_subset fun k => Kc.arc_subset_base k
  isCompact := Kc.isCompact_K₃
  slabs_subset := Kc.slabs_subset
  faces_subset := Kc.faces_subset
  piece_regular := Kc.piece_regular

end CompactSlimChoice

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)

theorem emptySlimCut : BoundarySlimCut (C.emptyBases hc hF) ∅ := by
  have hK : (C.emptySlimChoice hc hF).K₃ = ∅ := by
    change (⋃ k : Fin 0, _) = ∅
    exact iUnion_of_empty _
  exact hK ▸ (C.emptySlimChoice hc hF).slimCut

def emptySlimChartIntervals {ι : Type*}
    (At : GraphAtlas1 ι ((C.emptyBases hc hF).base 2)) :
    BoundarySlimChartIntervals (C.emptyBases hc hF) At where
  count := 0
  chart := fun r => r.elim0
  lo := fun r => r.elim0
  hi := fun r => r.elim0
  lo_lt_hi := fun r => r.elim0
  Icc_subset := fun r => r.elim0
  ends_distinct := fun x => x.1.elim0
  slabs_subset := by
    rw [S.slimSlabs_eq_empty (hc 2)]
    simp only [image_empty, empty_subset]
  faces_subset := by
    change C.stageMap 2 '' (frontier _ ∩ ∅) ⊆ _
    simp only [inter_empty, image_empty, empty_subset]
  piece_regular := by
    change closure (interior ((∅ : Set W.Carrier) ∩ _)) = (∅ : Set W.Carrier) ∩ _
    simp only [empty_inter, interior_empty, closure_empty]

def emptySlimAtlas : GraphAtlas1 Empty ((C.emptyBases hc hF).base 2) where
  coord := fun j => j.elim
  param := fun j => j.elim
  dom := fun j => j.elim
  isOpen_dom := fun j => j.elim
  param_smooth := fun j => j.elim
  coord_param := fun j => j.elim
  piece_relOpen := fun j => j.elim
  cover := by
    change (∅ : Set _) = _
    simp only [iUnion_of_empty]

theorem emptyDecomposition_slimCut :
    BoundarySlimCut (C.emptyBases hc hF) (C.emptySlimChoice hc hF).K₃ ∧
      BoundarySlimCut (C.emptyBases hc hF)
        (C.emptySlimChartIntervals hc hF (C.emptySlimAtlas hc hF)).K₃ ∧
      (C.emptySlimChoice hc hF).K₃ = ∅ ∧
      (C.emptySlimChartIntervals hc hF (C.emptySlimAtlas hc hF)).K₃ = ∅ ∧
      (C.emptySlimChoice hc hF).M₂ = (C.emptyBases hc hF).M₂Of ∅ := by
  have h1 : (C.emptySlimChoice hc hF).K₃ = ∅ := by
    change (⋃ k : Fin 0, _) = ∅
    exact iUnion_of_empty _
  have h2 : (C.emptySlimChartIntervals hc hF (C.emptySlimAtlas hc hF)).K₃ = ∅ := by
    change (⋃ k : Fin 0, _) = ∅
    exact iUnion_of_empty _
  refine ⟨(C.emptySlimChoice hc hF).slimCut,
    (C.emptySlimChartIntervals hc hF (C.emptySlimAtlas hc hF)).slimCut, h1, h2, ?_⟩
  rw [CompactSlimChoice.M₂_eq_M₂Of, h1]

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

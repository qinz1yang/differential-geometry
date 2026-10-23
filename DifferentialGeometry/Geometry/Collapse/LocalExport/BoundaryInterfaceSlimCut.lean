import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecompositionV2
import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlasCoverBCF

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

namespace BoundaryGaf02BasesV2

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ} (Bs : BoundaryGaf02BasesV2 C)

def slimPieceOf_BIFc (Kset : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))) :
    Set W.Carrier :=
  Bs.source 2 ∩ C.stageMap 2 ⁻¹' (Kset ∩ Bs.slimBaseDomain_BIFc)

def M₂Of_BIFc (Kset : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))) :
    Set W.Carrier :=
  C.M₁_BIFc \ relInterior_BIF C.M₁_BIFc (Bs.slimPieceOf_BIFc Kset)

end BoundaryGaf02BasesV2

structure BoundarySlimCut_BIFc {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : BoundaryGaf02BasesV2 C)
    (Kset : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))) : Prop where
  subset_base : Kset ⊆ Bs.base 2
  isCompact : IsCompact Kset
  slabs_subset : C.stageMap 2 '' (Subtype.val '' S.slimSlabs_BIF) ⊆ relInterior_BIF (Bs.base 2) Kset
  faces_subset : C.stageMap 2 '' (frontier C.M₁_BIFc ∩ Bs.source 2) ⊆
    relInterior_BIF (Bs.base 2) Kset
  piece_regular : closure (interior (Bs.slimPieceOf_BIFc Kset)) = Bs.slimPieceOf_BIFc Kset

structure BoundarySlimChartIntervals_BIFc {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : BoundaryGaf02BasesV2 C) {ι : Type*} (At : GraphAtlas1_BCF ι (Bs.base 2)) : Type _ where
  count : ℕ
  chart : Fin count → ι
  lo : Fin count → ℝ
  hi : Fin count → ℝ
  lo_lt_hi : ∀ r, lo r < hi r
  Icc_subset : ∀ r, Icc (lo r) (hi r) ⊆ At.dom (chart r)
  ends_distinct : Injective fun e : Fin count × Bool =>
    At.param (chart e.1) (if e.2 then hi e.1 else lo e.1)
  slabs_subset : C.stageMap 2 '' (Subtype.val '' S.slimSlabs_BIF) ⊆
    relInterior_BIF (Bs.base 2) (⋃ r, At.param (chart r) '' Icc (lo r) (hi r))
  faces_subset : C.stageMap 2 '' (frontier C.M₁_BIFc ∩ Bs.source 2) ⊆
    relInterior_BIF (Bs.base 2) (⋃ r, At.param (chart r) '' Icc (lo r) (hi r))
  piece_regular : closure (interior (Bs.slimPieceOf_BIFc
      (⋃ r, At.param (chart r) '' Icc (lo r) (hi r)))) =
    Bs.slimPieceOf_BIFc (⋃ r, At.param (chart r) '' Icc (lo r) (hi r))

namespace BoundarySlimChartIntervals_BIFc

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryGaf02BasesV2 C}
  {ι : Type*} {At : GraphAtlas1_BCF ι (Bs.base 2)} (Ki : BoundarySlimChartIntervals_BIFc Bs At)

def K₃ : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  ⋃ r, At.param (Ki.chart r) '' Icc (Ki.lo r) (Ki.hi r)

theorem slimCut_BIFc : BoundarySlimCut_BIFc Bs Ki.K₃ where
  subset_base := iUnion_subset fun r => by
    rintro _ ⟨t, ht, rfl⟩
    exact At.param_mem_BCF (Ki.Icc_subset r ht)
  isCompact := isCompact_iUnion fun r => isCompact_Icc.image_of_continuousOn
    ((At.param_smooth (Ki.chart r)).continuousOn.mono (Ki.Icc_subset r))
  slabs_subset := Ki.slabs_subset
  faces_subset := Ki.faces_subset
  piece_regular := Ki.piece_regular

end BoundarySlimChartIntervals_BIFc

namespace BoundaryCompactSlimChoiceV2

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryGaf02BasesV2 C}
  (Kc : BoundaryCompactSlimChoiceV2 Bs)

theorem piece_eq_slimPieceOf_BIFc : Kc.piece = Bs.slimPieceOf_BIFc Kc.K₃ :=
  rfl

theorem M₂_eq_M₂Of_BIFc : Kc.M₂ = Bs.M₂Of_BIFc Kc.K₃ :=
  rfl

theorem slimCut_BIFc : BoundarySlimCut_BIFc Bs Kc.K₃ where
  subset_base := iUnion_subset fun k => Kc.arc_subset_base k
  isCompact := Kc.isCompact_K₃_BIFc
  slabs_subset := Kc.slabs_subset
  faces_subset := Kc.faces_subset
  piece_regular := Kc.piece_regular

end BoundaryCompactSlimChoiceV2

namespace BoundaryGaf02Chain

variable {D : BoundaryAugmentedData S S.emptySlots_BIF}
  (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres_BIF st = ∅) (hF : Continuous S.boundaryOriginalMap)

theorem emptySlimCut_BIFc : BoundarySlimCut_BIFc (C.emptyBasesV2_BIFc hc hF) ∅ := by
  have hK : (C.emptySlimChoiceV2_BIFc hc hF).K₃ = ∅ := by
    change (⋃ k : Fin 0, _) = ∅
    exact iUnion_of_empty _
  exact hK ▸ (C.emptySlimChoiceV2_BIFc hc hF).slimCut_BIFc

def emptySlimChartIntervals_BIFc {ι : Type*}
    (At : GraphAtlas1_BCF ι ((C.emptyBasesV2_BIFc hc hF).base 2)) :
    BoundarySlimChartIntervals_BIFc (C.emptyBasesV2_BIFc hc hF) At where
  count := 0
  chart := fun r => r.elim0
  lo := fun r => r.elim0
  hi := fun r => r.elim0
  lo_lt_hi := fun r => r.elim0
  Icc_subset := fun r => r.elim0
  ends_distinct := fun x => x.1.elim0
  slabs_subset := by
    rw [S.slimSlabs_eq_empty_BIF (hc 2)]
    simp only [image_empty, empty_subset]
  faces_subset := by
    change C.stageMap 2 '' (frontier _ ∩ ∅) ⊆ _
    simp only [inter_empty, image_empty, empty_subset]
  piece_regular := by
    change closure (interior ((∅ : Set W.Carrier) ∩ _)) = (∅ : Set W.Carrier) ∩ _
    simp only [empty_inter, interior_empty, closure_empty]

def emptySlimAtlas_BIFc : GraphAtlas1_BCF Empty ((C.emptyBasesV2_BIFc hc hF).base 2) where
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

theorem emptyDecomposition_slimCut_BIFc :
    BoundarySlimCut_BIFc (C.emptyBasesV2_BIFc hc hF) (C.emptySlimChoiceV2_BIFc hc hF).K₃ ∧
      BoundarySlimCut_BIFc (C.emptyBasesV2_BIFc hc hF)
        (C.emptySlimChartIntervals_BIFc hc hF (C.emptySlimAtlas_BIFc hc hF)).K₃ ∧
      (C.emptySlimChoiceV2_BIFc hc hF).K₃ = ∅ ∧
      (C.emptySlimChartIntervals_BIFc hc hF (C.emptySlimAtlas_BIFc hc hF)).K₃ = ∅ ∧
      (C.emptySlimChoiceV2_BIFc hc hF).M₂ = (C.emptyBasesV2_BIFc hc hF).M₂Of_BIFc ∅ := by
  have h1 : (C.emptySlimChoiceV2_BIFc hc hF).K₃ = ∅ := by
    change (⋃ k : Fin 0, _) = ∅
    exact iUnion_of_empty _
  have h2 : (C.emptySlimChartIntervals_BIFc hc hF (C.emptySlimAtlas_BIFc hc hF)).K₃ = ∅ := by
    change (⋃ k : Fin 0, _) = ∅
    exact iUnion_of_empty _
  refine ⟨(C.emptySlimChoiceV2_BIFc hc hF).slimCut_BIFc,
    (C.emptySlimChartIntervals_BIFc hc hF (C.emptySlimAtlas_BIFc hc hF)).slimCut_BIFc, h1, h2, ?_⟩
  rw [BoundaryCompactSlimChoiceV2.M₂_eq_M₂Of_BIFc, h1]

end BoundaryGaf02Chain

end DifferentialGeometry.Geometry.Collapse

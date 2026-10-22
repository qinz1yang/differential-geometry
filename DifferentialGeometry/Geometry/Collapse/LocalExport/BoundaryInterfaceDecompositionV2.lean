import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibresV2
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceZeroDomainsV2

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

def BoundaryGaf02Chain.M₁_BIFc (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    Set W.Carrier :=
  (interior ((⋃ k, C.actualZeroDomain_BIFc k) ∪ C.cuspCores_BIF))ᶜ

def BoundaryGaf02BasesV2.slimBaseDomain_BIFc {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : BoundaryGaf02BasesV2 C) :
    Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  C.stageMap 2 '' (C.M₁_BIFc ∩ Bs.source 2)

structure BoundaryCompactSlimChoiceV2 {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : BoundaryGaf02BasesV2 C) : Type where
  arcCount : ℕ
  arc : Fin arcCount → ℝ → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)
  arc_smooth : ∀ k, ContDiffOn ℝ ∞ (arc k) (Icc 0 1)
  arc_injOn : ∀ k, InjOn (arc k) (Icc 0 1)
  arc_deriv : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (arc k) (Icc 0 1) t ≠ 0
  arc_disjoint : Pairwise (Disjoint on fun k => arc k '' Icc 0 1)
  arc_subset_base : ∀ k, arc k '' Icc 0 1 ⊆ Bs.base 2
  slabs_subset : C.stageMap 2 '' (Subtype.val '' S.slimSlabs_BIF) ⊆
    relInterior_BIF (Bs.base 2) (⋃ k, arc k '' Icc 0 1)
  faces_subset : C.stageMap 2 '' (frontier C.M₁_BIFc ∩ Bs.source 2) ⊆
    relInterior_BIF (Bs.base 2) (⋃ k, arc k '' Icc 0 1)
  piece_regular : closure (interior (Bs.source 2 ∩
      C.stageMap 2 ⁻¹' ((⋃ k, arc k '' Icc 0 1) ∩ Bs.slimBaseDomain_BIFc))) =
    Bs.source 2 ∩ C.stageMap 2 ⁻¹' ((⋃ k, arc k '' Icc 0 1) ∩ Bs.slimBaseDomain_BIFc)

namespace BoundaryCompactSlimChoiceV2

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryGaf02BasesV2 C}
  (Kc : BoundaryCompactSlimChoiceV2 Bs)

def K₃ : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  ⋃ k, Kc.arc k '' Icc 0 1

def piece : Set W.Carrier :=
  Bs.source 2 ∩ C.stageMap 2 ⁻¹' (Kc.K₃ ∩ Bs.slimBaseDomain_BIFc)

def M₂ : Set W.Carrier :=
  C.M₁_BIFc \ relInterior_BIF C.M₁_BIFc Kc.piece

def edgePiece : Set W.Carrier :=
  Kc.M₂ ∩ Bs.source 1

def remainder : Set W.Carrier :=
  Kc.M₂ \ relInterior_BIF Kc.M₂ Kc.edgePiece

def verticalFace : Set W.Carrier :=
  Kc.edgePiece ∩ {p | C.heightRatio p = 4 * Δ}

def horizontalFace : Set W.Carrier :=
  frontier Kc.M₂ ∩ Bs.source 1

theorem isCompact_K₃_BIFc : IsCompact Kc.K₃ :=
  isCompact_iUnion fun k => isCompact_Icc.image_of_continuousOn (Kc.arc_smooth k).continuousOn

theorem closure_interior_piece_BIFc : closure (interior Kc.piece) = Kc.piece :=
  Kc.piece_regular

abbrev EdgeFaceLabel_BIFc : Type :=
  S.ZeroIdx_BAUGC ⊕ Fin S.packet.cusp.count ⊕ (Fin Kc.arcCount × Bool)

def arcEnd_BIFc (e : Bool) : ℝ :=
  if e then 1 else 0

def edgeFaceSet_BIFc : Kc.EdgeFaceLabel_BIFc → Set W.Carrier
  | .inl k => C.actualZeroFace_BIFc k
  | .inr (.inl i) => C.cuspFront_BIF i
  | .inr (.inr je) => Bs.fibre 2 (Kc.arc je.1 (arcEnd_BIFc je.2))

end BoundaryCompactSlimChoiceV2

structure BoundaryRelativeEdgeRestrictionV2 {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : BoundaryGaf02BasesV2 C} (Kc : BoundaryCompactSlimChoiceV2 Bs) : Type where
  faceFun : Kc.EdgeFaceLabel_BIFc → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) → ℝ
  saturated : Kc.M₂ ∩ Bs.source 1 =
    Bs.source 1 ∩ C.stageMap 1 ⁻¹' (C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1))
  base_eq : C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1) = {y ∈ Bs.base 1 | ∀ ℓ, 0 ≤ faceFun ℓ y}
  face_continuousOn : ∀ ℓ, ContinuousOn (fun p => faceFun ℓ (C.stageMap 1 p)) (Bs.source 1)
  face_smooth : ∀ ℓ, ∀ p ∈ Bs.source 1, faceFun ℓ (C.stageMap 1 p) = 0 →
    ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ (fun q => faceFun ℓ (C.stageMap 1 q)) p
  regular : ∀ ℓ, ∀ p ∈ Bs.source 1, faceFun ℓ (C.stageMap 1 p) = 0 →
    mvfderiv W.model (fun q => faceFun ℓ (C.stageMap 1 q)) p ≠ 0
  transverse : ∀ ℓ, ∀ p ∈ Bs.source 1, faceFun ℓ (C.stageMap 1 p) = 0 →
    C.heightRatio p = 4 * Δ →
    Surjective (fun v : TangentSpace W.model p =>
      (mvfderiv W.model (fun q => faceFun ℓ (C.stageMap 1 q)) p v,
        mvfderiv W.model C.heightRatio p v))
  face_label : ∀ ℓ, ∀ p ∈ Kc.M₂ ∩ Bs.source 1, faceFun ℓ (C.stageMap 1 p) = 0 →
    p ∈ Kc.edgeFaceSet_BIFc ℓ
  face_complete : ∀ p ∈ Kc.horizontalFace, ∃ ℓ, faceFun ℓ (C.stageMap 1 p) = 0
  local_single : ∀ y ∈ C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1), ∀ ℓ, faceFun ℓ y = 0 →
    ∃ O : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)), IsOpen O ∧ y ∈ O ∧
      ∀ ℓ', ℓ' ≠ ℓ → ∀ y' ∈ O ∩ Bs.base 1, 0 < faceFun ℓ' y'

structure BoundaryActualDecompositionV2 (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  bases : BoundaryGaf02BasesV2 C
  fibres : BoundaryWholeFiberSpecV2 C bases
  zero : BoundaryActualZeroDomains_BIFc C bases
  slim : BoundaryCompactSlimChoiceV2 bases
  edge : BoundaryRelativeEdgeRestrictionV2 slim

namespace BoundaryGaf02Chain

variable {D : BoundaryAugmentedData S S.emptySlots_BIF}
  (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres_BIF st = ∅) (hF : Continuous S.boundaryOriginalMap)

def emptySlimChoiceV2_BIFc : BoundaryCompactSlimChoiceV2 (C.emptyBasesV2_BIFc hc hF) where
  arcCount := 0
  arc := fun k => k.elim0
  arc_smooth := fun k => k.elim0
  arc_injOn := fun k => k.elim0
  arc_deriv := fun k => k.elim0
  arc_disjoint := fun k => k.elim0
  arc_subset_base := fun k => k.elim0
  slabs_subset := by
    rw [S.slimSlabs_eq_empty_BIF (hc 2)]
    simp only [image_empty, empty_subset]
  faces_subset := by
    change C.stageMap 2 '' (frontier _ ∩ ∅) ⊆ _
    simp only [inter_empty, image_empty, empty_subset]
  piece_regular := by
    change closure (interior ((∅ : Set W.Carrier) ∩ _)) = (∅ : Set W.Carrier) ∩ _
    simp only [empty_inter, interior_empty, closure_empty]

def emptyEdgeRestrictionV2_BIFc :
    BoundaryRelativeEdgeRestrictionV2 (C.emptySlimChoiceV2_BIFc hc hF) where
  faceFun := fun _ _ => 0
  saturated := by
    change _ ∩ (∅ : Set W.Carrier) = (∅ : Set W.Carrier) ∩ _
    simp only [inter_empty, empty_inter]
  base_eq := by
    change C.stageMap 1 '' (_ ∩ (∅ : Set W.Carrier)) = {y | y ∈ (∅ : Set _) ∧ _}
    simp only [inter_empty, image_empty, mem_empty_iff_false, false_and, setOf_false]
  face_continuousOn := fun _ => by
    change ContinuousOn _ (∅ : Set W.Carrier)
    exact continuousOn_empty _
  face_smooth := fun _ p hp => (notMem_empty p hp).elim
  regular := fun _ p hp => (notMem_empty p hp).elim
  transverse := fun _ p hp => (notMem_empty p hp).elim
  face_label := fun _ p hp => (notMem_empty p hp.2).elim
  face_complete := fun p hp => (notMem_empty p hp.2).elim
  local_single := fun y hy => by
    obtain ⟨p, hp, -⟩ := hy
    exact (notMem_empty p hp.2).elim

def emptyDecompositionV2_BIFc
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) : BoundaryActualDecompositionV2 C where
  bases := C.emptyBasesV2_BIFc hc hF
  fibres := C.emptyWholeFiberSpecV2_BIFc hc hF
  zero := C.emptyActualZeroDomains_BIFc hc hF hz0
  slim := C.emptySlimChoiceV2_BIFc hc hF
  edge := C.emptyEdgeRestrictionV2_BIFc hc hF

end BoundaryGaf02Chain

end DifferentialGeometry.Geometry.Collapse

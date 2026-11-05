module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibres
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceZeroDomains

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

def BoundaryStageChain.zeroDomainCuspCoreInteriorComplement (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) :
    Set W.Carrier :=
  (interior ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores))ᶜ

def Bases.slimBaseDomain {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : Bases C) :
    Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  C.stageMap 2 '' (C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2)

structure CompactSlimChoice {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : Bases C) : Type where
  arcCount : ℕ
  arc : Fin arcCount → ℝ → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)
  arc_smooth : ∀ k, ContDiffOn ℝ ∞ (arc k) (Icc 0 1)
  arc_injOn : ∀ k, InjOn (arc k) (Icc 0 1)
  arc_deriv : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (arc k) (Icc 0 1) t ≠ 0
  arc_disjoint : Pairwise (Disjoint on fun k => arc k '' Icc 0 1)
  arc_subset_base : ∀ k, arc k '' Icc 0 1 ⊆ Bs.base 2
  slabs_subset : C.stageMap 2 '' (Subtype.val '' S.slimSlabs) ⊆
    relInterior (Bs.base 2) (⋃ k, arc k '' Icc 0 1)
  faces_subset : C.stageMap 2 '' (frontier C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) ⊆
    relInterior (Bs.base 2) (⋃ k, arc k '' Icc 0 1)
  piece_regular : closure (interior (Bs.source 2 ∩
      C.stageMap 2 ⁻¹' ((⋃ k, arc k '' Icc 0 1) ∩ Bs.slimBaseDomain))) =
    Bs.source 2 ∩ C.stageMap 2 ⁻¹' ((⋃ k, arc k '' Icc 0 1) ∩ Bs.slimBaseDomain)

namespace CompactSlimChoice

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (Kc : Collapse.CompactSlimChoice Bs)

def K₃ : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ⋃ k, Kc.arc k '' Icc 0 1

def piece : Set W.Carrier :=
  Bs.source 2 ∩ C.stageMap 2 ⁻¹' (Kc.K₃ ∩ Bs.slimBaseDomain)

def M₂ : Set W.Carrier :=
  C.zeroDomainCuspCoreInteriorComplement \ relInterior C.zeroDomainCuspCoreInteriorComplement Kc.piece

def edgePiece : Set W.Carrier :=
  Kc.M₂ ∩ Bs.source 1

def remainder : Set W.Carrier :=
  Kc.M₂ \ relInterior Kc.M₂ Kc.edgePiece

def verticalFace : Set W.Carrier :=
  Kc.edgePiece ∩ {p | C.heightRatio p = 4 * Δ}

def horizontalFace : Set W.Carrier :=
  frontier Kc.M₂ ∩ Bs.source 1

theorem isCompact_K₃ : IsCompact Kc.K₃ :=
  isCompact_iUnion fun k => isCompact_Icc.image_of_continuousOn (Kc.arc_smooth k).continuousOn

theorem closure_interior_piece : closure (interior Kc.piece) = Kc.piece :=
  Kc.piece_regular

abbrev EdgeFaceLabel : Type :=
  S.ZeroIdx ⊕ Fin S.boundaryCollar.cusp.count ⊕ (Fin Kc.arcCount × Bool)

def arcEnd (e : Bool) : ℝ :=
  if e then 1 else 0

def edgeFaceSet : Kc.EdgeFaceLabel → Set W.Carrier
  | .inl k => C.actualZeroFace k
  | .inr (.inl i) => C.cuspFront i
  | .inr (.inr je) => Bs.fibre 2 (Kc.arc je.1 (arcEnd je.2))

end CompactSlimChoice

structure RelativeEdgeRestriction {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (Kc : CompactSlimChoice Bs) : Type where
  faceFun : Kc.EdgeFaceLabel → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ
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
    p ∈ Kc.edgeFaceSet ℓ
  face_complete : ∀ p ∈ Kc.horizontalFace, ∃ ℓ, faceFun ℓ (C.stageMap 1 p) = 0
  local_single : ∀ y ∈ C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1), ∀ ℓ, faceFun ℓ y = 0 →
    ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧ y ∈ O ∧
      ∀ ℓ', ℓ' ≠ ℓ → ∀ y' ∈ O ∩ Bs.base 1, 0 < faceFun ℓ' y'

structure Decomposition (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  bases : Bases C
  fibres : WholeFiberSpec C bases
  zero : BoundaryZeroDomains C bases
  slim : CompactSlimChoice bases
  edge : RelativeEdgeRestriction slim

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)

def emptySlimChoice : CompactSlimChoice (C.emptyBases hc hF) where
  arcCount := 0
  arc := fun k => k.elim0
  arc_smooth := fun k => k.elim0
  arc_injOn := fun k => k.elim0
  arc_deriv := fun k => k.elim0
  arc_disjoint := fun k => k.elim0
  arc_subset_base := fun k => k.elim0
  slabs_subset := by
    rw [S.slimSlabs_eq_empty (hc 2)]
    simp only [image_empty, empty_subset]
  faces_subset := by
    change C.stageMap 2 '' (frontier _ ∩ ∅) ⊆ _
    simp only [inter_empty, image_empty, empty_subset]
  piece_regular := by
    change closure (interior ((∅ : Set W.Carrier) ∩ _)) = (∅ : Set W.Carrier) ∩ _
    simp only [empty_inter, interior_empty, closure_empty]

def emptyEdgeRestriction :
    RelativeEdgeRestriction (C.emptySlimChoice hc hF) where
  faceFun := fun _ _ => 0
  saturated := by
    change _ ∩ (∅ : Set W.Carrier) = (∅ : Set W.Carrier) ∩ _
    simp only [inter_empty, empty_inter]
  base_eq := by
    change C.stageMap 1 '' (_ ∩ (∅ : Set W.Carrier)) = {y | y ∈ (∅ : Set _) ∧ _}
    simp only [inter_empty, image_empty, mem_empty_iff_false, false_and, Set.ofPred_false]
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

def emptyDecomposition
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) : Decomposition C where
  bases := C.emptyBases hc hF
  fibres := C.emptyWholeFiberSpec hc hF
  zero := C.emptyZeroDomains hc hF hz0
  slim := C.emptySlimChoice hc hF
  edge := C.emptyEdgeRestriction hc hF

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

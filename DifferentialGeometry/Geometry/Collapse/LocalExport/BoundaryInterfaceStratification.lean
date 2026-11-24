module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibres
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceZeroDomains
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply
public import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlas
public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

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

attribute [local instance] interiorCharted interiorManifold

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

section FaceDiskCountsBody

set_option autoImplicit false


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

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem CompactSlimChoice.counts {Bs : Bases C}
    (Kc : CompactSlimChoice Bs) :
    ∀ x ∈ frontier Kc.M₂, ∀ P : Surface.EmbeddedFacePartition
        (connectedComponentIn (frontier Kc.M₂) x),
      (Nonempty (connectedComponentIn (frontier Kc.M₂) x ≃ₜ SphereTwo) → P.diskCount = 2) ∧
        (Nonempty (connectedComponentIn (frontier Kc.M₂) x ≃ₜ Circle × Circle) →
          P.diskCount = 0) :=
  fun _ _ P => ⟨fun ⟨φ⟩ => P.diskCount_eq_two_of_sphere φ, fun ⟨φ⟩ => P.diskCount_eq_zero_of_torus φ⟩

theorem Decomposition.counts_dec (dec : Decomposition C) :
    ∀ x ∈ frontier dec.slim.M₂, ∀ P : Surface.EmbeddedFacePartition
        (connectedComponentIn (frontier dec.slim.M₂) x),
      (Nonempty (connectedComponentIn (frontier dec.slim.M₂) x ≃ₜ SphereTwo) → P.diskCount = 2) ∧
        (Nonempty (connectedComponentIn (frontier dec.slim.M₂) x ≃ₜ Circle × Circle) →
          P.diskCount = 0) :=
  dec.slim.counts

end DifferentialGeometry.Geometry.Collapse

end FaceDiskCountsBody

section InterfaceSlimCutBody

set_option autoImplicit false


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

attribute [local instance] interiorCharted interiorManifold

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

end InterfaceSlimCutBody

section RowsLandingBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Labels

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

abbrev CircleFaceLabel {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (Kc : CompactSlimChoice Bs) : Type :=
  Kc.EdgeFaceLabel ⊕ Unit

def circleFaceSet {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (Kc : CompactSlimChoice Bs) :
    CircleFaceLabel Kc → Set W.Carrier
  | .inl ℓ => Kc.edgeFaceSet ℓ
  | .inr _ => Kc.verticalFace

def CircleBaseCornerCharts {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (Kc : CompactSlimChoice Bs) : Prop :=
  ∀ y ∈ C.stageMap 0 '' Kc.remainder,
    y ∉ relInterior (Bs.base 0) (C.stageMap 0 '' Kc.remainder) →
    ∃ (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
      (L : Finset (CircleFaceLabel Kc))
      (φ : CircleFaceLabel Kc → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
      IsOpen O ∧ y ∈ O ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
      (∀ f ∈ L, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0 ∧
        {y' | y' ∈ O ∧ y' ∈ C.stageMap 0 '' Kc.remainder ∧ φ f y' = 0} =
          {y' | y' ∈ O ∧ y' ∈ C.stageMap 0 '' Kc.remainder ∧ Bs.fibre 0 y' ⊆ circleFaceSet Kc f})
              ∧
      (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
        fun f : L => mvfderiv W.model (fun q => φ f (C.stageMap 0 q)) p v) ∧
      (C.stageMap 0 '' Kc.remainder) ∩ O = {y' | y' ∈ O ∩ Bs.base 0 ∧ ∀ f ∈ L, φ f y' ≤ 0}

end Labels

section Rows

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

structure BoundaryGeometricExports (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : Decomposition C) : Prop where
  edgeFacesSmooth : ∀ ℓ, ∀ y ∈ dec.bases.base 1, dec.edge.faceFun ℓ y = 0 →
    ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧ y ∈ O ∧
      ContDiffOn ℝ ∞ (dec.edge.faceFun ℓ) O
  zeroSlim : ∀ k : S.ZeroIdx, (C.actualZeroFace k ∩ dec.bases.source 2).Nonempty →
    ∃ y ∈ dec.bases.base 2, C.actualZeroFace k = dec.bases.fibre 2 y
  cusp : BoundaryCollar.BoundaryCuspCoreSpec S.boundaryCollar.toBoundaryCollar
    (chainBoundaryU C.E) (chainBoundaryV C.E) S.zeroBall
  cuspProduct : ∀ i : Fin S.boundaryCollar.cusp.count, ∃ Φ : Torus × Icc (0 : ℝ) 1 → W.Carrier,
    IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ ∧ range Φ = C.cuspCore i ∧
    (range fun t => Φ (t, iccEnd false)) = S.boundaryCollar.cusp.component i ∧
    (range fun t => Φ (t, iccEnd true)) = C.cuspFront i
  cuspCollar : ∀ i : Fin S.boundaryCollar.cusp.count, ∃ U : Set W.Carrier, IsOpen U ∧
    S.boundaryCollar.cusp.component i ⊆ U ∧ U ⊆ C.cuspCore i ∧ Disjoint (closure U) (C.cuspFront i)
  diskRim : ∀ y ∈ dec.bases.base 1, ∀ p ∈ dec.bases.fibre 1 y, C.heightRatio p = 4 * Δ →
    p ∈ dec.bases.source 0 ∧ dec.bases.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} =
      dec.bases.fibre 0 (C.stageMap 0 p)
  buffer : C.zeroDomainCuspCoreInteriorComplement ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p}
  frontierM₁ : frontier C.zeroDomainCuspCoreInteriorComplement = (⋃ k, C.actualZeroFace k) ∪ ⋃ i, C.cuspFront i
  frontSlim : ∀ i : Fin S.boundaryCollar.cusp.count, (C.cuspFront i ∩ dec.bases.source 2).Nonempty →
    ∃ y ∈ dec.bases.base 2, C.cuspFront i = dec.bases.fibre 2 y
  faces : dec.slim.piece ∩ dec.slim.M₂ = frontier dec.slim.piece \ frontier C.zeroDomainCuspCoreInteriorComplement ∧
    frontier dec.slim.M₂ = (frontier C.zeroDomainCuspCoreInteriorComplement \ dec.slim.piece) ∪
      (frontier dec.slim.piece \ frontier C.zeroDomainCuspCoreInteriorComplement) ∧
    Disjoint (frontier C.zeroDomainCuspCoreInteriorComplement \ dec.slim.piece) (frontier dec.slim.piece \ frontier C.zeroDomainCuspCoreInteriorComplement)
  pieces : IsCompact dec.slim.edgePiece ∧ IsCompact dec.slim.remainder ∧
    dec.slim.M₂ = dec.slim.edgePiece ∪ dec.slim.remainder ∧ dec.slim.remainder ⊆ dec.bases.source 0
        ∧
    dec.slim.edgePiece ∩ dec.slim.remainder = dec.slim.verticalFace ∧
    dec.slim.remainder ∩ frontier dec.slim.M₂ =
      frontier dec.slim.M₂ \ relInterior (frontier dec.slim.M₂) dec.slim.horizontalFace ∧
    dec.slim.remainder =
      dec.bases.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' dec.slim.remainder) ∧
    ∀ p ∈ dec.slim.verticalFace ∩ dec.slim.horizontalFace,
      ∃! ℓ, dec.edge.faceFun ℓ (C.stageMap 1 p) = 0
  circleCorners : CircleBaseCornerCharts dec.slim
  partition : ∀ x ∈ frontier dec.slim.M₂, ∃ P : Surface.EmbeddedFacePartition
      (connectedComponentIn (frontier dec.slim.M₂) x),
    (∀ i, ∃ y ∈ C.stageMap 1 '' dec.slim.horizontalFace,
      Subtype.val '' P.disk i = connectedComponentIn (frontier dec.slim.M₂) x ∩ dec.bases.fibre 1 y)
          ∧
    Subtype.val '' (⋃ j, P.piece j) = connectedComponentIn (frontier dec.slim.M₂) x ∩
        dec.slim.remainder
  cuspFace : ∀ i : Fin S.boundaryCollar.cusp.count,
    (∃ y ∈ dec.bases.base 2, C.cuspFront i = dec.bases.fibre 2 y ∧
      C.cuspFront i ⊆ dec.slim.piece) ∨
    (∃ x ∈ dec.slim.remainder, C.cuspFront i =
        connectedComponentIn (frontier dec.slim.remainder) x ∧
      Disjoint (C.cuspFront i) dec.slim.edgePiece)

structure BoundaryRowsLink (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : Decomposition C) (Et : BoundaryTori W S.boundaryCollar.cusp.count)
    (Rw : Decomposition.Rows W Et) : Prop where
  zero : ∃ σ : Fin Rw.zero.count ≃ S.ZeroIdx, ∀ k,
    range (Rw.zero.piece k).map = C.actualZeroDomain (σ k) ∧
      Rw.zero.ratio k = dec.zero.defFn (σ k)
  cusp : ∀ i, range (Rw.cusp.piece i).map = C.cuspCore i ∧
    (range fun t => (Rw.cusp.piece i).map (Rw.cusp.product i (t, iccEnd true))) = C.cuspFront i
        ∧
    ∀ x ∈ Rw.cusp.near i,
      Rw.cusp.cuspFn i x = chainBoundaryU C.E i x - 40 * chainBoundaryV C.E i x
  slim : Rw.slim.union = dec.slim.piece ∧
    ∃ σ : Fin Rw.slim.count ≃ Decomposition.Component (dec.slim.K₃ ∩ dec.bases.slimBaseDomain),
      ∀ j, range (Rw.slim.piece j).map = dec.bases.source 2 ∩ C.stageMap 2 ⁻¹' (σ j).1
  edge : ∃ ι : Rw.edge.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
    IsEmbedding ι ∧ range ι ⊆ dec.bases.base 1 ∧
    ι '' Rw.edge.cbase = C.stageMap 1 '' dec.slim.edgePiece ∧
    (∀ x : Rw.edge.source, x.1 ∈ dec.bases.edgeParent ∧ ι (Rw.edge.proj x) = C.stageMap 1 x.1 ∧
      Rw.edge.height x = C.heightRatio x.1) ∧
    Rw.edge.level = 4 * Δ ∧ (∀ c', Rw.edge.disk c' = dec.bases.fibre 1 (ι c')) ∧
    Rw.edge.edgePiece = dec.slim.edgePiece
  circle : ∃ ι : Rw.circle.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
    IsEmbedding ι ∧ range ι ⊆ dec.bases.base 0 ∧
    ι '' Rw.circle.cbase = C.stageMap 0 '' dec.slim.remainder ∧
    (∀ x : Rw.circle.domain, x.1 ∈ dec.bases.source 0 ∧ ι (Rw.circle.proj x) = C.stageMap 0 x.1) ∧
    (∀ c', Rw.circle.fibre c' = dec.bases.fibre 0 (ι c')) ∧
    Rw.circle.region = dec.slim.remainder
  regions : Decomposition.zeroCuspComplement Rw.zero Rw.cusp = C.zeroDomainCuspCoreInteriorComplement ∧ Decomposition.slimExcisedRegion Rw.slim = dec.slim.M₂ ∧
    Decomposition.edgeExcisedRegion Rw.slim Rw.edge = dec.slim.remainder

end Rows

end DifferentialGeometry.Geometry.Collapse

end RowsLandingBody

module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.WholeFiber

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

def relInterior {X : Type*} [TopologicalSpace X] (Y Z : Set X) : Set X :=
  Subtype.val '' interior (Subtype.val ⁻¹' Z : Set Y)

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}
  {D : AugmentedData P M Bscale F Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

def slimSlabs
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace M.metric
  {q | ∃ j ∈ stageCentres M Bscale F 2,
    dist q j < 1000000 * Δ * Bscale.rho j ∧ |slimEta M Bscale F j q| ≤ 350000 * Δ}

namespace Bases

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} (Bs : Bases C)

def slimBaseDomain :
    Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)) :=
  C.stageMap 2 '' (C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2)

def slimPieceOf (Kset : Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count))) : Set W.Carrier :=
  Bs.source 2 ∩ C.stageMap 2 ⁻¹' (Kset ∩ Bs.slimBaseDomain)

def M₂Of (Kset : Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count))) : Set W.Carrier :=
  C.zeroDomainCuspCoreInteriorComplement \
    relInterior C.zeroDomainCuspCoreInteriorComplement (Bs.slimPieceOf Kset)

end Bases

structure CompactSlimChoice {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : Bases C) : Type where
  arcCount : ℕ
  arc : Fin arcCount → ℝ → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count)
  arc_smooth : ∀ k, ContDiffOn ℝ ∞ (arc k) (Icc 0 1)
  arc_injOn : ∀ k, InjOn (arc k) (Icc 0 1)
  arc_deriv : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (arc k) (Icc 0 1) t ≠ 0
  arc_disjoint : Pairwise (Disjoint on fun k => arc k '' Icc 0 1)
  arc_subset_base : ∀ k, arc k '' Icc 0 1 ⊆ Bs.base 2
  slabs_subset : C.stageMap 2 '' (Subtype.val '' (slimSlabs M Bscale F)) ⊆
    relInterior (Bs.base 2) (⋃ k, arc k '' Icc 0 1)
  faces_subset : C.stageMap 2 '' (frontier C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) ⊆
    relInterior (Bs.base 2) (⋃ k, arc k '' Icc 0 1)
  piece_regular : closure (interior (Bs.source 2 ∩
      C.stageMap 2 ⁻¹' ((⋃ k, arc k '' Icc 0 1) ∩ Bs.slimBaseDomain))) =
    Bs.source 2 ∩ C.stageMap 2 ⁻¹' ((⋃ k, arc k '' Icc 0 1) ∩ Bs.slimBaseDomain)

namespace CompactSlimChoice

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (Kc : CompactSlimChoice Bs)

def K₃ : Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count)) :=
  ⋃ k, Kc.arc k '' Icc 0 1

def piece : Set W.Carrier :=
  Bs.source 2 ∩ C.stageMap 2 ⁻¹' (Kc.K₃ ∩ Bs.slimBaseDomain)

def M₂ : Set W.Carrier :=
  C.zeroDomainCuspCoreInteriorComplement \
    relInterior C.zeroDomainCuspCoreInteriorComplement Kc.piece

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
  ZeroIdx (M := M) (Bscale := Bscale) (F := F) ⊕ Fin P.cusp.count ⊕ (Fin Kc.arcCount × Bool)

def arcEnd (e : Bool) : ℝ :=
  if e then 1 else 0

def edgeFaceSet : Kc.EdgeFaceLabel → Set W.Carrier
  | .inl k => C.actualZeroFace k
  | .inr (.inl i) => C.cuspFront i
  | .inr (.inr je) => Bs.fibre 2 (Kc.arc je.1 (arcEnd je.2))

theorem piece_eq_slimPieceOf : Kc.piece = Bs.slimPieceOf Kc.K₃ :=
  rfl

theorem M₂_eq_M₂Of : Kc.M₂ = Bs.M₂Of Kc.K₃ :=
  rfl

end CompactSlimChoice

structure BoundarySlimCut {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (Bs : Bases C)
    (Kset : Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count))) : Prop where
  subset_base : Kset ⊆ Bs.base 2
  isCompact : IsCompact Kset
  slabs_subset : C.stageMap 2 '' (Subtype.val '' (slimSlabs M Bscale F)) ⊆
    relInterior (Bs.base 2) Kset
  faces_subset : C.stageMap 2 '' (frontier C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) ⊆
    relInterior (Bs.base 2) Kset
  piece_regular : closure (interior (Bs.slimPieceOf Kset)) = Bs.slimPieceOf Kset

namespace CompactSlimChoice

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (Kc : CompactSlimChoice Bs)

theorem slimCut : BoundarySlimCut Bs Kc.K₃ where
  subset_base := iUnion_subset fun k => Kc.arc_subset_base k
  isCompact := Kc.isCompact_K₃
  slabs_subset := Kc.slabs_subset
  faces_subset := Kc.faces_subset
  piece_regular := Kc.piece_regular

end CompactSlimChoice

structure RelativeEdgeRestriction {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (Kc : CompactSlimChoice Bs) : Type where
  faceFun : Kc.EdgeFaceLabel →
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) → ℝ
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
    ∃ O : Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
        (Fin P.cusp.count)), IsOpen O ∧ y ∈ O ∧
      ∀ ℓ', ℓ' ≠ ℓ → ∀ y' ∈ O ∩ Bs.base 1, 0 < faceFun ℓ' y'

structure Decomposition (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) : Type where
  bases : Bases C
  fibres : BoundarySmoothWholeFiberSpec C bases
  zero : BoundaryZeroDomains C bases
  slim : CompactSlimChoice bases
  edge : RelativeEdgeRestriction slim

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

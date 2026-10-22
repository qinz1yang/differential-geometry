import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceBases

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

def relInterior_BIF {X : Type*} [TopologicalSpace X] (Y Z : Set X) : Set X :=
  Subtype.val '' interior (Subtype.val ⁻¹' Z : Set Y)

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

def BoundarySupplyCore.slimSlabs_BIF (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  {q | ∃ j ∈ S.stageCentres_BIF 2, dist q j < 1000000 * Δ * S.rho j ∧
    |S.slimEta_BIF j q| ≤ 350000 * Δ}

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}

def BoundaryInitialCoresSpec.M₁ (ZC : BoundaryInitialCoresSpec C) : Set W.Carrier :=
  (interior (ZC.union ∪ C.cuspCores_BIF))ᶜ

def BoundaryGaf02Bases.slimBaseDomain_BIF (Bs : BoundaryGaf02Bases C)
    (ZC : BoundaryInitialCoresSpec C) :
    Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  C.stageMap 2 '' (ZC.M₁ ∩ Bs.source 2)

structure BoundaryCompactSlimChoice (Bs : BoundaryGaf02Bases C) (ZC : BoundaryInitialCoresSpec C) :
    Type where
  arcCount : ℕ
  arc : Fin arcCount → Icc (0 : ℝ) 1 → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)
  arc_isEmbedding : ∀ k, Topology.IsEmbedding (arc k)
  arc_disjoint : Pairwise (Disjoint on fun k => range (arc k))
  arc_subset_base : ∀ k, range (arc k) ⊆ Bs.base 2
  slabs_subset : C.stageMap 2 '' (Subtype.val '' S.slimSlabs_BIF) ⊆
    relInterior_BIF (Bs.base 2) (⋃ k, range (arc k))
  faces_subset : C.stageMap 2 '' (frontier ZC.M₁ ∩ Bs.source 2) ⊆
    relInterior_BIF (Bs.base 2) (⋃ k, range (arc k))

namespace BoundaryCompactSlimChoice

variable {Bs : BoundaryGaf02Bases C} {ZC : BoundaryInitialCoresSpec C}
  (Kc : BoundaryCompactSlimChoice Bs ZC)

def K₃ : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  ⋃ k, range (Kc.arc k)

def piece : Set W.Carrier :=
  Bs.source 2 ∩ C.stageMap 2 ⁻¹' (Kc.K₃ ∩ Bs.slimBaseDomain_BIF ZC)

def M₂ : Set W.Carrier :=
  ZC.M₁ \ relInterior_BIF ZC.M₁ Kc.piece

private theorem isCompact_finiteArcUnion_BIF {X : Type*} [TopologicalSpace X]
    {m : ℕ} (arc : Fin m → Icc (0 : ℝ) 1 → X)
    (h : ∀ k, Topology.IsEmbedding (arc k)) :
    IsCompact (⋃ k : Fin m, range (arc k)) := by
  apply isCompact_iUnion
  intro k
  exact isCompact_range (h k).continuous

theorem isCompact_K₃ : IsCompact Kc.K₃ :=
  isCompact_finiteArcUnion_BIF Kc.arc Kc.arc_isEmbedding

end BoundaryCompactSlimChoice

structure BoundaryRelativeEdgeRestriction (Bs : BoundaryGaf02Bases C)
    (ZC : BoundaryInitialCoresSpec C) (Kc : BoundaryCompactSlimChoice Bs ZC) : Type where
  faceCount : ℕ
  faceFun : Fin faceCount → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) → ℝ
  saturated : Kc.M₂ ∩ Bs.source 1 =
    Bs.source 1 ∩ C.stageMap 1 ⁻¹' (C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1))
  base_eq : C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1) = {y ∈ Bs.base 1 | ∀ k, 0 ≤ faceFun k y}
  face_continuousOn : ∀ k, ContinuousOn (fun p => faceFun k (C.stageMap 1 p)) (Bs.source 1)
  face_smooth : ∀ k, ∀ p ∈ Bs.source 1, faceFun k (C.stageMap 1 p) = 0 →
    ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ (fun q => faceFun k (C.stageMap 1 q)) p
  regular : ∀ k, ∀ p ∈ Bs.source 1, faceFun k (C.stageMap 1 p) = 0 →
    mvfderiv W.model (fun q => faceFun k (C.stageMap 1 q)) p ≠ 0
  transverse : ∀ k, ∀ p ∈ Bs.source 1, faceFun k (C.stageMap 1 p) = 0 →
    C.heightRatio p = 4 * Δ →
    Surjective (fun v : TangentSpace W.model p =>
      (mvfderiv W.model (fun q => faceFun k (C.stageMap 1 q)) p v,
        mvfderiv W.model C.heightRatio p v))

namespace BoundaryCompactSlimChoice

variable {Bs : BoundaryGaf02Bases C} {ZC : BoundaryInitialCoresSpec C}
  (Kc : BoundaryCompactSlimChoice Bs ZC)

def edgePiece : Set W.Carrier :=
  Kc.M₂ ∩ Bs.source 1

def remainder : Set W.Carrier :=
  Kc.M₂ \ relInterior_BIF Kc.M₂ Kc.edgePiece

def verticalFace : Set W.Carrier :=
  Kc.edgePiece ∩ {p | C.heightRatio p = 4 * Δ}

def horizontalFace : Set W.Carrier :=
  frontier Kc.M₂ ∩ Bs.source 1

end BoundaryCompactSlimChoice

structure BoundaryActualDecomposition (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  bases : BoundaryGaf02Bases C
  fibres : BoundaryWholeFiberSpec C bases
  zero : BoundaryInitialCoresSpec C
  slim : BoundaryCompactSlimChoice bases zero
  edge : BoundaryRelativeEdgeRestriction bases zero slim

inductive BoundaryGeometricOutput (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) (Φ : BoundaryInteriorSlots_BIF S) (Kj : ℕ)
    (Ξ Sg eg c cw : Fin 3 → ℝ) (bcut bder κ : ℝ) : Type
  | product (cert : S.LabelledWholeProduct_BIF) :
      BoundaryGeometricOutput S Φ Kj Ξ Sg eg c cw bcut bder κ
  | separated (D : BoundaryAugmentedData S Φ) (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
      (dec : BoundaryActualDecomposition C) :
      BoundaryGeometricOutput S Φ Kj Ξ Sg eg c cw bcut bder κ

end DifferentialGeometry.Geometry.Collapse

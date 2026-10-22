import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRowsLandingLND
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibresV2b

set_option autoImplicit false

noncomputable section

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Rows

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

structure BoundaryActualDecompositionV2b (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  bases : BoundaryGaf02BasesV2 C
  fibres : BoundaryWholeFiberSpecV2b C bases
  zero : BoundaryActualZeroDomains_BIFc C bases
  slim : BoundaryCompactSlimChoiceV2 bases
  edge : BoundaryRelativeEdgeRestrictionV2 slim

def BoundaryActualDecompositionV2.toV2b_OBD {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (dec : BoundaryActualDecompositionV2 C) : BoundaryActualDecompositionV2b C where
  bases := dec.bases
  fibres := dec.fibres.toV2b_OWF
  zero := dec.zero
  slim := dec.slim
  edge := dec.edge

def BoundaryActualDecompositionV2b.toV2_OBD {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (dec : BoundaryActualDecompositionV2b C)
    (h10 : ∀ st, dec.bases.source st ⊆ {p | ENNReal.ofReal 10 < distanceToBoundary W g p}) :
    BoundaryActualDecompositionV2 C where
  bases := dec.bases
  fibres := dec.fibres.toV2_OWF h10
  zero := dec.zero
  slim := dec.slim
  edge := dec.edge

structure BoundaryGeometricExports74b (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryActualDecompositionV2b C) : Prop where
  edgeFacesSmooth : ∀ ℓ, ∀ y ∈ dec.bases.base 1, dec.edge.faceFun ℓ y = 0 →
    ∃ O : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)), IsOpen O ∧ y ∈ O ∧
      ContDiffOn ℝ ∞ (dec.edge.faceFun ℓ) O
  zeroSlim : ∀ k : S.ZeroIdx_BAUGC, (C.actualZeroFace_BIFc k ∩ dec.bases.source 2).Nonempty →
    ∃ y ∈ dec.bases.base 2, C.actualZeroFace_BIFc k = dec.bases.fibre 2 y
  cusp : BoundaryCollarPacket.BoundaryCuspCoreSpec_BCG6K S.packet.toBoundaryCollarPacket
    (chainBoundaryU_BCG6K C.E) (chainBoundaryV_BCG6K C.E) S.zeroBall_BCG6K
  cuspProduct : ∀ i : Fin S.packet.cusp.count, ∃ Φ : Torus × Icc (0 : ℝ) 1 → W.Carrier,
    IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ ∧ range Φ = C.cuspCore_BIF i ∧
    (range fun t => Φ (t, iccEnd false)) = S.packet.cusp.component i ∧
    (range fun t => Φ (t, iccEnd true)) = C.cuspFront_BIF i
  cuspCollar : ∀ i : Fin S.packet.cusp.count, ∃ U : Set W.Carrier, IsOpen U ∧
    S.packet.cusp.component i ⊆ U ∧ U ⊆ C.cuspCore_BIF i ∧ Disjoint (closure U) (C.cuspFront_BIF i)
  diskRim : ∀ y ∈ dec.bases.base 1, ∀ p ∈ dec.bases.fibre 1 y, C.heightRatio p = 4 * Δ →
    p ∈ dec.bases.source 0 ∧ dec.bases.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} =
      dec.bases.fibre 0 (C.stageMap 0 p)
  buffer : C.M₁_BIFc ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p}
  frontierM₁ : frontier C.M₁_BIFc = (⋃ k, C.actualZeroFace_BIFc k) ∪ ⋃ i, C.cuspFront_BIF i
  frontSlim : ∀ i : Fin S.packet.cusp.count, (C.cuspFront_BIF i ∩ dec.bases.source 2).Nonempty →
    ∃ y ∈ dec.bases.base 2, C.cuspFront_BIF i = dec.bases.fibre 2 y
  faces : dec.slim.piece ∩ dec.slim.M₂ = frontier dec.slim.piece \ frontier C.M₁_BIFc ∧
    frontier dec.slim.M₂ = (frontier C.M₁_BIFc \ dec.slim.piece) ∪
      (frontier dec.slim.piece \ frontier C.M₁_BIFc) ∧
    Disjoint (frontier C.M₁_BIFc \ dec.slim.piece) (frontier dec.slim.piece \ frontier C.M₁_BIFc)
  pieces : IsCompact dec.slim.edgePiece ∧ IsCompact dec.slim.remainder ∧
    dec.slim.M₂ = dec.slim.edgePiece ∪ dec.slim.remainder ∧ dec.slim.remainder ⊆ dec.bases.source 0
        ∧
    dec.slim.edgePiece ∩ dec.slim.remainder = dec.slim.verticalFace ∧
    dec.slim.remainder ∩ frontier dec.slim.M₂ =
      frontier dec.slim.M₂ \ relInterior_BIF (frontier dec.slim.M₂) dec.slim.horizontalFace ∧
    dec.slim.remainder =
      dec.bases.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' dec.slim.remainder) ∧
    ∀ p ∈ dec.slim.verticalFace ∩ dec.slim.horizontalFace,
      ∃! ℓ, dec.edge.faceFun ℓ (C.stageMap 1 p) = 0
  circleCorners : CircleBaseCorners74 dec.slim
  partition : ∀ x ∈ frontier dec.slim.M₂, ∃ P : Surface.EmbeddedFacePartition_BCF
      (connectedComponentIn (frontier dec.slim.M₂) x),
    (∀ i, ∃ y ∈ C.stageMap 1 '' dec.slim.horizontalFace,
      Subtype.val '' P.disk i = connectedComponentIn (frontier dec.slim.M₂) x ∩ dec.bases.fibre 1 y)
          ∧
    Subtype.val '' (⋃ j, P.piece j) = connectedComponentIn (frontier dec.slim.M₂) x ∩
        dec.slim.remainder
  cuspFace : ∀ i : Fin S.packet.cusp.count,
    (∃ y ∈ dec.bases.base 2, C.cuspFront_BIF i = dec.bases.fibre 2 y ∧
      C.cuspFront_BIF i ⊆ dec.slim.piece) ∨
    (∃ x ∈ dec.slim.remainder, C.cuspFront_BIF i =
        connectedComponentIn (frontier dec.slim.remainder) x ∧
      Disjoint (C.cuspFront_BIF i) dec.slim.edgePiece)

structure BoundaryRowsLink74b (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryActualDecompositionV2b C) (Et : BoundaryTori W S.packet.cusp.count)
    (Rw : FC39P0.FC39RowsV2 W Et) : Prop where
  zero : ∃ σ : Fin Rw.zero.count ≃ S.ZeroIdx_BAUGC, ∀ k,
    range (Rw.zero.piece k).map = C.actualZeroDomain_BIFc (σ k) ∧
      Rw.zero.ratio k = dec.zero.defFn (σ k)
  cusp : ∀ i, range (Rw.cusp.piece i).map = C.cuspCore_BIF i ∧
    (range fun t => (Rw.cusp.piece i).map (Rw.cusp.product i (t, iccEnd true))) = C.cuspFront_BIF i
        ∧
    ∀ x ∈ Rw.cusp.near i,
      Rw.cusp.cuspFn i x = chainBoundaryU_BCG6K C.E i x - 40 * chainBoundaryV_BCG6K C.E i x
  slim : Rw.slim.union = dec.slim.piece ∧
    ∃ σ : Fin Rw.slim.count ≃ FC39P0.ActualComponent (dec.slim.K₃ ∩ dec.bases.slimBaseDomain_BIFc),
      ∀ j, range (Rw.slim.piece j).map = dec.bases.source 2 ∩ C.stageMap 2 ⁻¹' (σ j).1
  edge : ∃ ι : Rw.edge.Base → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count),
    IsEmbedding ι ∧ range ι ⊆ dec.bases.base 1 ∧
    ι '' Rw.edge.cbase = C.stageMap 1 '' dec.slim.edgePiece ∧
    (∀ x : Rw.edge.source, x.1 ∈ dec.bases.edgeParent ∧ ι (Rw.edge.proj x) = C.stageMap 1 x.1 ∧
      Rw.edge.height x = C.heightRatio x.1) ∧
    Rw.edge.level = 4 * Δ ∧ (∀ c', Rw.edge.disk c' = dec.bases.fibre 1 (ι c')) ∧
    Rw.edge.edgePiece = dec.slim.edgePiece
  circle : ∃ ι : Rw.circle.Base → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count),
    IsEmbedding ι ∧ range ι ⊆ dec.bases.base 0 ∧
    ι '' Rw.circle.cbase = C.stageMap 0 '' dec.slim.remainder ∧
    (∀ x : Rw.circle.domain, x.1 ∈ dec.bases.source 0 ∧ ι (Rw.circle.proj x) = C.stageMap 0 x.1) ∧
    (∀ c', Rw.circle.fibre c' = dec.bases.fibre 0 (ι c')) ∧
    Rw.circle.region = dec.slim.remainder
  regions : FC39P0.regionM1 Rw.zero Rw.cusp = C.M₁_BIFc ∧ FC39P0.regionM2 Rw.slim = dec.slim.M₂ ∧
    FC39P0.regionM3 Rw.slim Rw.edge = dec.slim.remainder

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}

theorem BoundaryGeometricExports74.toV2b_OBD {dec : BoundaryActualDecompositionV2 C}
    (geom : BoundaryGeometricExports74 C dec) : BoundaryGeometricExports74b C dec.toV2b_OBD :=
  ⟨geom.edgeFacesSmooth, geom.zeroSlim, geom.cusp, geom.cuspProduct, geom.cuspCollar,
    geom.diskRim, geom.buffer, geom.frontierM₁, geom.frontSlim, geom.faces, geom.pieces,
    geom.circleCorners, geom.partition, geom.cuspFace⟩

theorem BoundaryGeometricExports74b.toV2_OBD {dec : BoundaryActualDecompositionV2b C}
    (h10 : ∀ st, dec.bases.source st ⊆ {p | ENNReal.ofReal 10 < distanceToBoundary W g p})
    (geom : BoundaryGeometricExports74b C dec) :
    BoundaryGeometricExports74 C (dec.toV2_OBD h10) :=
  ⟨geom.edgeFacesSmooth, geom.zeroSlim, geom.cusp, geom.cuspProduct, geom.cuspCollar,
    geom.diskRim, geom.buffer, geom.frontierM₁, geom.frontSlim, geom.faces, geom.pieces,
    geom.circleCorners, geom.partition, geom.cuspFace⟩

theorem BoundaryRowsLink.toV2b_OBD {dec : BoundaryActualDecompositionV2 C}
    {Et : BoundaryTori W S.packet.cusp.count} {Rw : FC39P0.FC39RowsV2 W Et}
    (L : BoundaryRowsLink C dec Et Rw) : BoundaryRowsLink74b C dec.toV2b_OBD Et Rw :=
  ⟨L.zero, L.cusp, L.slim, L.edge, L.circle, L.regions⟩

theorem BoundaryRowsLink74b.toV2_OBD {dec : BoundaryActualDecompositionV2b C}
    (h10 : ∀ st, dec.bases.source st ⊆ {p | ENNReal.ofReal 10 < distanceToBoundary W g p})
    {Et : BoundaryTori W S.packet.cusp.count} {Rw : FC39P0.FC39RowsV2 W Et}
    (L : BoundaryRowsLink74b C dec Et Rw) : BoundaryRowsLink C (dec.toV2_OBD h10) Et Rw :=
  ⟨L.zero, L.cusp, L.slim, L.edge, L.circle, L.regions⟩

end Rows

namespace BoundaryGaf02Chain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {D : BoundaryAugmentedData S S.emptySlots_BIF}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres_BIF st = ∅) (hF : Continuous S.boundaryOriginalMap)

def emptyDecompositionV2b_OBD
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) : BoundaryActualDecompositionV2b C :=
  (C.emptyDecompositionV2_BIFc hc hF hz0).toV2b_OBD

theorem emptyDecompositionV2b_source_OBD
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) (st : Fin 3) :
    (C.emptyDecompositionV2b_OBD hc hF hz0).bases.source st = ∅ :=
  Eq.refl (∅ : Set W.Carrier)

end BoundaryGaf02Chain

end DifferentialGeometry.Geometry.Collapse

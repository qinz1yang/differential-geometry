module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Rows

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

structure BoundaryDecompositionSourceBufferedFive (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  bases : Bases C
  fibres : BoundarySmoothWholeFiberSpec C bases
  zero : BoundaryZeroDomains C bases
  slim : CompactSlimChoice bases
  edge : RelativeEdgeRestriction slim

def Decomposition.toSourceBufferedFive {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    (dec : Decomposition C) : BoundaryDecompositionSourceBufferedFive C where
  bases := dec.bases
  fibres := dec.fibres.toBoundarySmoothWholeFiberSpec
  zero := dec.zero
  slim := dec.slim
  edge := dec.edge

def BoundaryDecompositionSourceBufferedFive.toDecomposition {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    (dec : BoundaryDecompositionSourceBufferedFive C)
    (h10 : ∀ st, dec.bases.source st ⊆ {p | ENNReal.ofReal 10 < distanceToBoundary W g p}) :
    Decomposition C where
  bases := dec.bases
  fibres := dec.fibres.toWholeFiberSpec h10
  zero := dec.zero
  slim := dec.slim
  edge := dec.edge

structure BoundaryGeometricExportsSourceBufferedFive (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryDecompositionSourceBufferedFive C) : Prop where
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

structure BoundaryRowsLinkSourceBufferedFive (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryDecompositionSourceBufferedFive C) (Et : Geometrization.GraphPresentation.BoundaryTori W S.boundaryCollar.cusp.count)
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

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem BoundaryGeometricExports.toSourceBufferedFive {dec : Decomposition C}
    (geom : BoundaryGeometricExports C dec) : BoundaryGeometricExportsSourceBufferedFive C dec.toSourceBufferedFive :=
  ⟨geom.edgeFacesSmooth, geom.zeroSlim, geom.cusp, geom.cuspProduct, geom.cuspCollar,
    geom.diskRim, geom.buffer, geom.frontierM₁, geom.frontSlim, geom.faces, geom.pieces,
    geom.circleCorners, geom.partition, geom.cuspFace⟩

theorem BoundaryGeometricExportsSourceBufferedFive.toBoundaryGeometricExports {dec : BoundaryDecompositionSourceBufferedFive C}
    (h10 : ∀ st, dec.bases.source st ⊆ {p | ENNReal.ofReal 10 < distanceToBoundary W g p})
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec) :
    BoundaryGeometricExports C (dec.toDecomposition h10) :=
  ⟨geom.edgeFacesSmooth, geom.zeroSlim, geom.cusp, geom.cuspProduct, geom.cuspCollar,
    geom.diskRim, geom.buffer, geom.frontierM₁, geom.frontSlim, geom.faces, geom.pieces,
    geom.circleCorners, geom.partition, geom.cuspFace⟩

theorem BoundaryRowsLink.toSourceBufferedFive {dec : Decomposition C}
    {Et : Geometrization.GraphPresentation.BoundaryTori W S.boundaryCollar.cusp.count} {Rw : Decomposition.Rows W Et}
    (L : BoundaryRowsLink C dec Et Rw) : BoundaryRowsLinkSourceBufferedFive C dec.toSourceBufferedFive Et Rw :=
  ⟨L.zero, L.cusp, L.slim, L.edge, L.circle, L.regions⟩

theorem BoundaryRowsLinkSourceBufferedFive.toBoundaryRowsLink {dec : BoundaryDecompositionSourceBufferedFive C}
    (h10 : ∀ st, dec.bases.source st ⊆ {p | ENNReal.ofReal 10 < distanceToBoundary W g p})
    {Et : Geometrization.GraphPresentation.BoundaryTori W S.boundaryCollar.cusp.count} {Rw : Decomposition.Rows W Et}
    (L : BoundaryRowsLinkSourceBufferedFive C dec Et Rw) : BoundaryRowsLink C (dec.toDecomposition h10) Et Rw :=
  ⟨L.zero, L.cusp, L.slim, L.edge, L.circle, L.regions⟩

end Rows

namespace BoundaryStageChain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {D : BoundaryAugmentedData S S.emptySlots}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)

def emptyDecompositionSourceBufferedFive
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) : BoundaryDecompositionSourceBufferedFive C :=
  (C.emptyDecomposition hc hF hz0).toSourceBufferedFive

theorem emptyDecompositionSourceBufferedFive_source
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) (st : Fin 3) :
    (C.emptyDecompositionSourceBufferedFive hc hF hz0).bases.source st = ∅ :=
  Eq.refl (∅ : Set W.Carrier)

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

section GeometricExportsWithCircleCornersBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Labels

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

def CircleBaseCorners {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (Kc : CompactSlimChoice Bs) : Prop :=
  ∀ y ∈ C.stageMap 0 '' Kc.remainder,
    y ∉ relInterior (Bs.base 0) (C.stageMap 0 '' Kc.remainder) →
    ∃ (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
      (L : Finset (CircleFaceLabel Kc))
      (φ : CircleFaceLabel Kc → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
      IsOpen O ∧ y ∈ O ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
      (∀ f ∈ L, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0 ∧
        {y' | y' ∈ O ∧ y' ∈ C.stageMap 0 '' Kc.remainder ∧ φ f y' = 0} =
          {y' | y' ∈ O ∧ y' ∈ C.stageMap 0 '' Kc.remainder ∧
            Bs.fibre 0 y' ⊆ circleFaceSet Kc f}) ∧
      (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
        fun f : L => mvfderiv W.model (fun q => φ f (C.stageMap 0 q)) p v) ∧
      (C.stageMap 0 '' Kc.remainder) ∩ O = {y' | y' ∈ O ∩ Bs.base 0 ∧ ∀ f ∈ L, φ f y' ≤ 0} ∧
      (∀ f : CircleFaceLabel Kc, Bs.fibre 0 y ⊆ circleFaceSet Kc f → f ∈ L)

theorem CircleBaseCorners.toCorners {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} {Kc : CompactSlimChoice Bs}
    (h : CircleBaseCorners Kc) : CircleBaseCornerCharts Kc := by
  intro y hy hyr
  obtain ⟨O, L, φ, hO, hyO, h1, h2, hf, hs, hc, -⟩ := h y hy hyr
  exact ⟨O, L, φ, hO, hyO, h1, h2, hf, hs, hc⟩

structure BoundaryGeometricExportsWithCircleCorners (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryDecompositionSourceBufferedFive C) : Prop where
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
    dec.slim.M₂ = dec.slim.edgePiece ∪ dec.slim.remainder ∧
    dec.slim.remainder ⊆ dec.bases.source 0 ∧
    dec.slim.edgePiece ∩ dec.slim.remainder = dec.slim.verticalFace ∧
    dec.slim.remainder ∩ frontier dec.slim.M₂ =
      frontier dec.slim.M₂ \ relInterior (frontier dec.slim.M₂) dec.slim.horizontalFace ∧
    dec.slim.remainder =
      dec.bases.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' dec.slim.remainder) ∧
    ∀ p ∈ dec.slim.verticalFace ∩ dec.slim.horizontalFace,
      ∃! ℓ, dec.edge.faceFun ℓ (C.stageMap 1 p) = 0
  circleCorners : CircleBaseCorners dec.slim
  partition : ∀ x ∈ frontier dec.slim.M₂, ∃ P : Surface.EmbeddedFacePartition
      (connectedComponentIn (frontier dec.slim.M₂) x),
    (∀ i, ∃ y ∈ C.stageMap 1 '' dec.slim.horizontalFace,
      Subtype.val '' P.disk i =
        connectedComponentIn (frontier dec.slim.M₂) x ∩ dec.bases.fibre 1 y) ∧
    Subtype.val '' (⋃ j, P.piece j) =
      connectedComponentIn (frontier dec.slim.M₂) x ∩ dec.slim.remainder
  cuspFace : ∀ i : Fin S.boundaryCollar.cusp.count,
    (∃ y ∈ dec.bases.base 2, C.cuspFront i = dec.bases.fibre 2 y ∧
      C.cuspFront i ⊆ dec.slim.piece) ∨
    (∃ x ∈ dec.slim.remainder, C.cuspFront i =
        connectedComponentIn (frontier dec.slim.remainder) x ∧
      Disjoint (C.cuspFront i) dec.slim.edgePiece)

theorem BoundaryGeometricExportsWithCircleCorners.toExportsWithSmoothFibres
    {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {dec : BoundaryDecompositionSourceBufferedFive C}
    (geom : BoundaryGeometricExportsWithCircleCorners C dec) : BoundaryGeometricExportsSourceBufferedFive C dec where
  edgeFacesSmooth := geom.edgeFacesSmooth
  zeroSlim := geom.zeroSlim
  cusp := geom.cusp
  cuspProduct := geom.cuspProduct
  cuspCollar := geom.cuspCollar
  diskRim := geom.diskRim
  buffer := geom.buffer
  frontierM₁ := geom.frontierM₁
  frontSlim := geom.frontSlim
  faces := geom.faces
  pieces := geom.pieces
  circleCorners := geom.circleCorners.toCorners
  partition := geom.partition
  cuspFace := geom.cuspFace

theorem BoundaryGeometricExportsWithCircleCorners.ofExportsWithSmoothFibres
    {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {dec : BoundaryDecompositionSourceBufferedFive C}
    (geom : BoundaryGeometricExportsSourceBufferedFive C dec) (hV32 : CircleBaseCorners dec.slim) :
    BoundaryGeometricExportsWithCircleCorners C dec where
  edgeFacesSmooth := geom.edgeFacesSmooth
  zeroSlim := geom.zeroSlim
  cusp := geom.cusp
  cuspProduct := geom.cuspProduct
  cuspCollar := geom.cuspCollar
  diskRim := geom.diskRim
  buffer := geom.buffer
  frontierM₁ := geom.frontierM₁
  frontSlim := geom.frontSlim
  faces := geom.faces
  pieces := geom.pieces
  circleCorners := hV32
  partition := geom.partition
  cuspFace := geom.cuspFace

theorem circleBaseCorners_of_remainder_empty
    {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    {Kc : CompactSlimChoice Bs} (h : Kc.remainder = ∅) : CircleBaseCorners Kc := by
  intro y hy
  rw [h, image_empty] at hy
  exact absurd hy (notMem_empty y)

end Labels

end DifferentialGeometry.Geometry.Collapse

end GeometricExportsWithCircleCornersBody

module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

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

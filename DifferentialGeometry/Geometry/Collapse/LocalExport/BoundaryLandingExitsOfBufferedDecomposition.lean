module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExits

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

section Exits

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

structure BoundaryZeroCuspExitOfBufferedDecomposition (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryDecompositionSourceBufferedFive C) where
  Et : BoundaryTori W S.boundaryCollar.cusp.count
  labels : ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i
  zero : ZeroDomains W
  zero_link : ∃ σ : Fin zero.count ≃ S.ZeroIdx, ∀ k,
    range (zero.piece k).map = C.actualZeroDomain (σ k) ∧
      zero.ratio k = dec.zero.defFn (σ k)
  cusp : CuspCores W Et
  cusp_link : ∀ i, range (cusp.piece i).map = C.cuspCore i ∧
    (range fun t => (cusp.piece i).map (cusp.product i (t, iccEnd true))) = C.cuspFront i ∧
    ∀ x ∈ cusp.near i,
      cusp.cuspFn i x = chainBoundaryU C.E i x - 40 * chainBoundaryV C.E i x

structure BoundaryStageGeometryOfBufferedDecomposition {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {dec : BoundaryDecompositionSourceBufferedFive C} (zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec) where
  slim : SlimSubmersion W
  edge : EdgeHeightSubmersion W
  circle : SmoothSubmersion W 2
  ιslim : slim.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)
  ιedge : edge.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)
  ιcircle : circle.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)
  slim_ident : StageIdentSrc slim.toSmoothSubmersion (C.stageMap 2) ιslim (dec.bases.source 2)
  edge_ident : StageIdentSrc edge.toSmoothSubmersion (C.stageMap 1) ιedge dec.bases.edgeParent
  circle_ident : StageIdentSrc circle (C.stageMap 0) ιcircle (dec.bases.source 0)
  edge_range : range ιedge ⊆ dec.bases.base 1
  circle_range : range ιcircle ⊆ dec.bases.base 0
  edge_height : ∀ x : edge.parent, edge.height x = C.heightRatio x
  edge_level : edge.level = 4 * Δ
  cut : CutChoice (assembleBoundaryStages zc.zero zc.cusp slim edge circle)
  cut_D₃ : ιslim '' cut.D₃ = dec.slim.K₃ ∩ dec.bases.slimBaseDomain
  cut_C₂ : ιedge '' cut.C₂ = C.stageMap 1 '' dec.slim.edgePiece
  cut_C₁ : ιcircle '' cut.C₁ = C.stageMap 0 '' dec.slim.remainder
  comp : Component cut.D₃ ≃ Component (dec.slim.K₃ ∩ dec.bases.slimBaseDomain)
  comp_eq : ∀ c, ιslim '' c.1 = (comp c).1
  edgePiece_eq : dec.slim.edgePiece = dec.bases.edgeParent ∩ C.stageMap 1 ⁻¹' (ιedge '' cut.C₂) ∩
    {p | C.heightRatio p ≤ 4 * Δ}

abbrev BoundaryStageGeometryOfBufferedDecomposition.stageGeometry {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {dec : BoundaryDecompositionSourceBufferedFive C} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec}
    (P : BoundaryStageGeometryOfBufferedDecomposition zc) : SmoothDecompositionGeometry W zc.Et :=
  assembleBoundaryStages zc.zero zc.cusp P.slim P.edge P.circle

structure BoundaryLandingExitsOfBufferedDecomposition (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryDecompositionSourceBufferedFive C) where
  zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec
  stages : BoundaryStageGeometryOfBufferedDecomposition zc
  slim : SlimCutPieces stages.stageGeometry stages.cut
  edgeFacts : EdgeCutFacts stages.stageGeometry stages.cut
  edgeModels : EdgeComponentModels (edgeBundleOfCut stages.stageGeometry stages.cut edgeFacts)
  circleFacts : CircleCutFacts stages.stageGeometry stages.cut
  cover : CutCoverFacts stages.stageGeometry stages.cut
  faces : JunctionFaceFacts stages.stageGeometry stages.cut
    ⟨slim, edgeFacts, circleFacts, edgeModels⟩
  rims : JunctionRimFacts stages.stageGeometry stages.cut
    ⟨slim, edgeFacts, circleFacts, edgeModels⟩
  corners : CornerCutFacts faces rims

def BoundaryLandingExitsOfBufferedDecomposition.geometry {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {dec : BoundaryDecompositionSourceBufferedFive C} (X : BoundaryLandingExitsOfBufferedDecomposition C dec) :
    CutGeometry X.stages.stageGeometry X.stages.cut where
  rows := ⟨X.slim, X.edgeFacts, X.circleFacts, X.edgeModels⟩
  cover := X.cover
  faces := X.faces
  rims := X.rims
  corners := X.corners

end Exits

end DifferentialGeometry.Geometry.Collapse

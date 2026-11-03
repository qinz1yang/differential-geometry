module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutPieceEnds
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageEdgeComponentModels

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

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem exists_slim_edgeModels (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (F : EdgeCutFacts P.stageGeometry P.cut) :
    ∃ (Sl : SlimCutPieces P.stageGeometry P.cut)
      (_ : EdgeComponentModels (edgeBundleOfCut P.stageGeometry P.cut F)),
      (∀ e : Sl.pieces.End, ∃ y ∈ dec.bases.base 2, Sl.pieces.endSet e = dec.bases.fibre 2 y ∧
        (Sl.pieces.endKind e = none ↔ y ∉ C.toChain.stageMap 2 ''
          (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))) ∧
      ∀ en : Sl.pieces.NewEnd,
        ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
          (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
          IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
          (∀ y ∈ (Sl.pieces.endNear en : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
          ∀ y ∈ (Sl.pieces.endNear en : Set W.Carrier),
            Sl.pieces.endFn en y = e (C.toChain.stageMap 2 y) := by
  obtain ⟨M⟩ := stageEdgeBundle_models P.stageGeometry P.cut F
  obtain ⟨N, γ', Xe, -, -, -, -, h1, h2, -, -⟩ :=
    C.exists_slimCutPieces_rel3 dec zc P hεr hrd hrd4 hrdc hprem hθ
  refine ⟨slimCutPiecesOfExit Xe, M, fun e => ?_, h2⟩
  obtain ⟨i, -, hs, hk⟩ := h1 e
  exact ⟨(γ' i).toFun (iccEnd e.1.2), (γ' i).mapsTo (iccEnd e.1.2).2, hs, hk⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

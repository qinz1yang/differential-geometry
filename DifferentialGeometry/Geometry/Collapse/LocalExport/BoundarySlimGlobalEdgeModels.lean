module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimGlobalCutPieces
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
theorem exists_slim_edgeModels_glob (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (F : EdgeCutFacts P.stageGeometry P.cut) :
    ∃ (Sl : SlimCutPieces P.stageGeometry P.cut)
      (_ : EdgeComponentModels (edgeBundleOfCut P.stageGeometry P.cut F)),
      (∀ en : Sl.pieces.NewEnd,
        ∃ a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ,
          ContDiff ℝ ∞ a ∧ ∀ y, Sl.pieces.endFn en y = a (C.toChain.stageMap 2 y)) ∧
      (∀ e : Sl.pieces.NewEnd, ∀ x ∈ Sl.pieces.endSet e.1,
        x ∉ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp)) ∧
      (∀ x ∈ P.cut.slimSet ∩ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp),
        ∃ (e : Sl.pieces.End) (F' : NeighbourFace P.stageGeometry.zero P.stageGeometry.cusp),
          Sl.pieces.endKind e = some F' ∧ x ∈ Sl.pieces.endSet e) := by
  obtain ⟨M⟩ := stageEdgeBundle_models P.stageGeometry P.cut F
  obtain ⟨N, γ', Xe, -, -, -, -, -, h1, h2, -, -, h3⟩ :=
    C.exists_slimCutPieces_glob dec zc P hεr hrd hrd4 hrdc hprem hθ
  refine ⟨slimCutPiecesOfExit Xe, M, h2, fun e x hx hxf => ?_, h3⟩
  obtain ⟨i, -, hs, hk⟩ := h1 e.1
  have hx' := hs ▸ hx
  have hxf' : x ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := (C.regionM1_eq zc) ▸ hxf
  exact (hk.1 e.2) (hx'.2 ▸ ⟨x, ⟨hxf', hx'.1⟩, rfl⟩)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

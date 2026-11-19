module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageCircleTrivialization
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryJunctionFaces
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsFromFaces
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimGlobalCutPieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageEdgeComponentModels
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageGeometryEmbedded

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

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section EdgeFaces

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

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
  have hxf' : x ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := (C.zeroCuspComplement_eq zc) ▸ hxf
  exact (hk.1 e.2) (hx'.2 ▸ ⟨x, ⟨hxf', hx'.1⟩, rfl⟩)

include C in
theorem exists_landingExits (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier))
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (hεr : εr < 1 / 2)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc := by
  obtain ⟨P, -, hιe, hιc⟩ := C.exists_stageGeometry_with_embeddings dec geom hint zc
  have cov := C.cutCover P hrd hrd4 hrdc hprem hθ
  obtain ⟨G⟩ := C.exists_circleCutFacts P geom
  obtain ⟨Sl, -, hnew, hfree, hend⟩ := C.exists_slim_edgeModels_glob dec zc P hεr hrd hrd4
    hrdc hprem hθ (C.edgeCutFacts P hιe.contMDiff geom)
  obtain ⟨faces⟩ := C.exists_faces P (C.stageRows P geom hιe.contMDiff Sl G) geom hrd
    hrd4 hrdc hprem hθ cov hfree hend
  exact C.exists_landingExits_of_faces P geom cov hιe hιc Sl G hnew faces

end BoundaryStageChainWithBounds

end EdgeFaces

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCutFacts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryJunctionRimCorners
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

section Assemble

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc)

def stageRows (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (hι : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      P.ιedge)
    (slim : SlimCutPieces P.stageGeometry P.cut) (G : CircleCutFacts P.stageGeometry P.cut) :
    CutRows P.stageGeometry P.cut :=
  ⟨slim, C.edgeCutFacts P hι geom, G,
    (stageEdgeBundle_models P.stageGeometry P.cut (C.edgeCutFacts P hι geom)).some⟩

include C in
theorem exists_landingExits_of_faces (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hι : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ P.ιedge)
    (hιc : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ P.ιcircle)
    (slim : SlimCutPieces P.stageGeometry P.cut) (G : CircleCutFacts P.stageGeometry P.cut)
    (hnew : ∀ en : (C.stageRows P geom hι.contMDiff slim G).slimPieces.NewEnd,
      ∃ a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
        ∀ x, (C.stageRows P geom hι.contMDiff slim G).slimPieces.endFn en x =
          a (C.toChain.stageMap 2 x))
    (faces : JunctionFaceFacts P.stageGeometry P.cut
      (C.stageRows P geom hι.contMDiff slim G)) :
    ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc := by
  obtain ⟨rims, ⟨corners⟩⟩ := C.exists_rimsCorners P (C.stageRows P geom hι.contMDiff
    slim G) geom cov hι hιc hnew faces
  exact ⟨{ zc := zc
           stages := P
           slim := slim
           edgeFacts := C.edgeCutFacts P hι.contMDiff geom
           edgeModels := (stageEdgeBundle_models P.stageGeometry P.cut
             (C.edgeCutFacts P hι.contMDiff geom)).some
           circleFacts := G
           cover := cov
           faces := faces
           rims := rims
           corners := corners }, rfl⟩

end BoundaryStageChainWithBounds

end Assemble

end DifferentialGeometry.Geometry.Collapse

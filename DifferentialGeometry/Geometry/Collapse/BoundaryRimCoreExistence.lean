module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCutFacts
public import DifferentialGeometry.Geometry.Collapse.BoundaryRimCore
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
theorem exists_stageGeometry_rimCore (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier))
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) :
    ∃ (P : BoundaryStageGeometryOfBufferedDecomposition zc) (F : EdgeCutFacts P.stageGeometry P.cut),
      ∀ G : CircleCutFacts P.stageGeometry P.cut,
        ∃ rimBase : (edgeBundleOfCut P.stageGeometry P.cut F).Base →
            (circleBundleOfCut P.stageGeometry P.cut G).Base,
          ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase (edgeBundleOfCut P.stageGeometry P.cut F).cbase ∧
          (∀ c' ∈ (edgeBundleOfCut P.stageGeometry P.cut F).cbase,
            (edgeBundleOfCut P.stageGeometry P.cut F).rim c' =
              (circleBundleOfCut P.stageGeometry P.cut G).fibre (rimBase c')) ∧
          P.cut.edgeSet ∩ P.cut.M₃ = (edgeBundleOfCut P.stageGeometry P.cut F).vertical := by
  obtain ⟨P, -, hιe, hιc⟩ := C.exists_stageGeometry_with_embeddings dec geom hint zc
  exact ⟨P, C.edgeCutFacts P hιe.contMDiff geom, fun G =>
    C.exists_rimCore P geom _ G hιe.contMDiff hιc⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

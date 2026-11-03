module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.BaseCornerCharts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutProperness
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
theorem exists_stageGeometry_circleCorners (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier))
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) :
    ∃ P : BoundaryStageGeometryOfBufferedDecomposition zc,
      ∀ c' ∈ frontier (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen),
        ∃ U : TopologicalSpace.Opens P.cut.circleBaseOpen, c' ∈ U ∧
          ∃ (L : Finset (CircleFaceLabel dec.slim))
            (φ : CircleFaceLabel dec.slim → P.cut.circleBaseOpen → ℝ),
            1 ≤ L.card ∧ L.card ≤ 2 ∧ (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen) ∩ U =
              {b | b ∈ U ∧ ∀ f ∈ L, φ f b ≤ 0} := by
  obtain ⟨P, -, -, hιc⟩ := C.exists_stageGeometry_with_embeddings dec geom hint zc
  refine ⟨P, fun c' hc' => ?_⟩
  obtain ⟨U, hU, L, φ, h1, h2, -, -, h5⟩ := C.circle_corners_base P geom
    (C.circle_cbase_compact P geom) hιc.contMDiff hc'
  exact ⟨U, hU, L, φ, h1, h2, h5⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

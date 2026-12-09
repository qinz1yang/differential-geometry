module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGraphPresentationRows
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness

public section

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem boundary_labelled_graph_of_rowsLink {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b
    s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM}
    {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {dec : Decomposition C}
    {Et : BoundaryTori W S.boundaryCollar.cusp.count} {Rw : Decomposition.Rows W Et}
    (L : BoundaryRowsLink C dec Et Rw)
    (hEt : ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) :
    Rw.circle.region = dec.slim.remainder ∧
      ∃ G : RawGraphPresentation W, ∃ σ : Fin S.boundaryCollar.cusp.count ≃ Fin G.externalCount,
        ∀ i, range (G.external.torusMap (σ i)) = S.boundaryCollar.cusp.component i := by
  obtain ⟨ι, -, -, -, -, -, hreg⟩ := L.circle
  exact ⟨hreg, exists_rawGraphPresentation_of_rows S Rw hEt⟩

end DifferentialGeometry.Geometry.Collapse

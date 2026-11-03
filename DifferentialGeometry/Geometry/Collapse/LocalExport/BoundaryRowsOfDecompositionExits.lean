module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGraphPresentationRows
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRowsOfDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows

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

theorem boundary_rows_of_decomposition74_of_exits {S : BoundarySupply K A β βd εN Λ w Δ σs σc
    μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM}
    {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (dec : Decomposition C)
    (geom : BoundaryGeometricExports C dec) (X : BoundaryLandingExits C dec) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLink C dec Et Rw :=
  boundary_rows_of_decomposition74_of_assembler
    (fun _ Ag Dc H => rows_of_smooth_stage_geometry74 Ag Dc H) C dec geom X

theorem boundary_graphPresentation_of_decomposition_of_exits {S : BoundarySupply K A β
    βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM}
    {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (dec : Decomposition C)
    (geom : BoundaryGeometricExports C dec) (X : BoundaryLandingExits C dec) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i := by
  obtain ⟨Et, hEt, Rw, L⟩ := boundary_rows_of_decomposition74_of_exits C dec geom X
  exact boundary_graphPresentation_of_rows S Rw hEt

end DifferentialGeometry.Geometry.Collapse

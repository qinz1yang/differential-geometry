module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupply
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Applications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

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

theorem boundary_graphPresentation_of_rows (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    {Et : BoundaryTori W S.boundaryCollar.cusp.count} (Rw : Decomposition.Rows W Et)
    (hEt : ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i :=
  ⟨Et, Decomposition.exists_strongCertificate_of_rows Rw, hEt⟩

theorem exists_rawGraphPresentation_of_rows (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    {Et : BoundaryTori W S.boundaryCollar.cusp.count} (Rw : Decomposition.Rows W Et)
    (hEt : ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) :
    ∃ G : RawGraphPresentation W, ∃ σ : Fin S.boundaryCollar.cusp.count ≃ Fin G.externalCount,
      ∀ i, range (G.external.torusMap (σ i)) = S.boundaryCollar.cusp.component i := by
  obtain ⟨_, ⟨⟨D, hD⟩⟩, -⟩ := boundary_graphPresentation_of_rows S Rw hEt
  exact exists_boundary_presentation_of_rimProduct_of_certificatePresentation
    (@fun W' _ _ _ D' h' => Decomposition.StrongCertificate.raw_or_aux_nonneg W' ⟨D', h'⟩) W
    S.boundaryCollar.cusp D hD

end DifferentialGeometry.Geometry.Collapse

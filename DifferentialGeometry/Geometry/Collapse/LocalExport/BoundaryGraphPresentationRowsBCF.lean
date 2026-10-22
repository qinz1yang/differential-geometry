import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGraphPresentationProductBCFApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GFinalClosed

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem boundary_graphPresentation_of_rows_BCF04 (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    {Et : BoundaryTori W S.packet.cusp.count} (Rw : FC39P0.FC39RowsV2 W Et)
    (hEt : ∀ i, range (Et.torusMap i) = S.packet.cusp.component i) :
    ∃ Et : BoundaryTori W S.packet.cusp.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = S.packet.cusp.component i :=
  ⟨Et, FC39P0.exists_strongCertificate_of_rows_GFIN Rw, hEt⟩

theorem exists_rawGraphPresentation_of_rows_BCF04 (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    {Et : BoundaryTori W S.packet.cusp.count} (Rw : FC39P0.FC39RowsV2 W Et)
    (hEt : ∀ i, range (Et.torusMap i) = S.packet.cusp.component i) :
    ∃ G : RawGraphPresentation W, ∃ σ : Fin S.packet.cusp.count ≃ Fin G.externalCount,
      ∀ i, range (G.external.torusMap (σ i)) = S.packet.cusp.component i := by
  obtain ⟨_, ⟨⟨D, hD⟩⟩, -⟩ := boundary_graphPresentation_of_rows_BCF04 S Rw hEt
  exact exists_boundary_presentation_of_rimProduct_of_consumer
    (@fun W' _ _ _ D' h' => FC39P0.StrongCertificate.raw_or_aux_nonneg W' ⟨D', h'⟩) W
    S.packet.cusp D hD

end DifferentialGeometry.Geometry.Collapse

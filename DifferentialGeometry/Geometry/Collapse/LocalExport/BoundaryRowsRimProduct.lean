module

public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSelectedSmoothCoreExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryToriRimProduct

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

theorem BoundaryStageChainWithBounds.exists_decompositionCertificate_with_rimProduct
    (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec,
      ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ E : BoundaryTori W B.count, (∃ Dc : DecompositionCertificate W E, Dc.RimProduct) ∧
      ∀ i, range (E.torusMap i) = B.component i :=
  exists_boundaryTori_with_rimProduct_of_torusPresentation S
    (C.boundary_graphPresentation_of_smoothDecomposition dec geom S.zeroSelectedCores hrd
      hrd4 hrdc hprem hθ hlift)

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem exists_zeroCuspExit (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) : Nonempty (BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) := by
  obtain ⟨zero, σ, hz⟩ := dec.zero.exists_zeroDomains S.zeroSelectedCores
  obtain ⟨Et, cc, hEt, hcc⟩ := C.exists_cuspExit hrd hrd4 hrdc hprem hθ
  exact ⟨⟨Et, hEt, zero, ⟨σ, fun k => ⟨(hz k).1, (hz k).2.1⟩⟩, cc, hcc⟩⟩

theorem boundary_rows_of_decomposition_of_lifted_exits
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec,
      ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C.toChain dec Et Rw := by
  obtain ⟨zc⟩ := C.exists_zeroCuspExit dec hrd hrd4 hrdc hprem hθ
  obtain ⟨X, -⟩ := hlift zc
  exact boundary_rows_of_decomposition74b_of_exits C.toChain dec geom X

theorem boundary_rows_with_rimProductCertificate
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec,
      ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C.toChain dec Et Rw ∧
        Nonempty (StrongCertificate W Et) := by
  obtain ⟨Et, hEt, Rw, L⟩ :=
    C.boundary_rows_of_decomposition_of_lifted_exits dec geom hrd hrd4 hrdc hprem hθ hlift
  exact ⟨Et, hEt, Rw, L, exists_strongCertificate_of_rows Rw⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

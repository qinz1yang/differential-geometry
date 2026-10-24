import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspExitOBD
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRowsOfExitsV2bOBD
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroRowsV2bOBD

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

section Certificate

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

theorem boundary_strongCertificate_of_exits74b
    (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) (dec : BoundaryDecompositionV2b C)
    (geom : BoundaryGeometricExports74b C dec) (X : BoundaryLandingExits74b C dec) :
    ∃ Et : BoundaryTori W S.packet.cusp.count,
      (∀ i, range (Et.torusMap i) = S.packet.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLink74b C dec Et Rw ∧
        Nonempty (StrongCertificate W Et) := by
  obtain ⟨Et, hEt, Rw, L⟩ := boundary_rows_of_decomposition74b_of_exits C dec geom X
  exact ⟨Et, hEt, Rw, L, exists_strongCertificate_of_rows Rw⟩

end Certificate

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryGaf02ChainE

variable (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

theorem exists_zeroCuspExit74b (dec : BoundaryDecompositionV2b C.toChain)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore74.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) : Nonempty (BoundaryZeroCuspExit74b C.toChain dec) := by
  obtain ⟨zero, σ, hz⟩ := dec.zero.exists_zeroDomains Q
  obtain ⟨Et, cc, hEt, hcc⟩ := C.exists_cuspExit hrd hrd4 hrdc hprem hθ
  exact ⟨⟨Et, hEt, zero, ⟨σ, fun k => ⟨(hz k).1, (hz k).2.1⟩⟩, cc, hcc⟩⟩

theorem boundary_rows_of_decomposition74b
    (dec : BoundaryDecompositionV2b C.toChain)
    (geom : BoundaryGeometricExports74b C.toChain dec)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore74.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExit74b C.toChain dec,
      ∃ X : BoundaryLandingExits74b C.toChain dec, X.zc = zc) :
    ∃ Et : BoundaryTori W S.packet.cusp.count,
      (∀ i, range (Et.torusMap i) = S.packet.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLink74b C.toChain dec Et Rw := by
  obtain ⟨zc⟩ := C.exists_zeroCuspExit74b dec Q hrd hrd4 hrdc hprem hθ
  obtain ⟨X, -⟩ := hlift zc
  exact boundary_rows_of_decomposition74b_of_exits C.toChain dec geom X

theorem boundary_strongCertificate_of_decomposition74b
    (dec : BoundaryDecompositionV2b C.toChain)
    (geom : BoundaryGeometricExports74b C.toChain dec)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore74.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExit74b C.toChain dec,
      ∃ X : BoundaryLandingExits74b C.toChain dec, X.zc = zc) :
    ∃ Et : BoundaryTori W S.packet.cusp.count,
      (∀ i, range (Et.torusMap i) = S.packet.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLink74b C.toChain dec Et Rw ∧
        Nonempty (StrongCertificate W Et) := by
  obtain ⟨Et, hEt, Rw, L⟩ :=
    C.boundary_rows_of_decomposition74b dec geom Q hrd hrd4 hrdc hprem hθ hlift
  exact ⟨Et, hEt, Rw, L, exists_strongCertificate_of_rows Rw⟩

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse

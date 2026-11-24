module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspExit
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRowsOfSourceBufferedDecomposition
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroDomainsOfSelectedCores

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Zero

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

theorem BoundaryZeroDomains.exists_zeroDomains_union
    {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Z : BoundaryZeroDomains C Bs)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5}) :
    ∃ zero : ZeroDomains W,
      (⋃ j, range (zero.piece j).map) = ⋃ k, C.actualZeroDomain k ∧
      ∀ j, ∃ k, C.actualZeroFace k = {x | zero.ratio j x = 0} ∧
        ∀ x ∈ C.actualZeroFace k, mfderiv W.model 𝓘(ℝ, ℝ) (zero.ratio j) x ≠ 0 := by
  obtain ⟨zero, σ, hz⟩ := Z.exists_zeroDomains Q
  refine ⟨zero, ?_, fun j => ⟨σ j, ?_, fun x hx => zero.ratio_regular j x ?_⟩⟩
  · rw [← σ.surjective.iUnion_comp (fun k => C.actualZeroDomain k)]
    exact iUnion_congr fun j => (hz j).1
  · rw [← (hz j).2.2.1]
    exact zero.boundary_eq j
  · rw [← (hz j).2.2.1, zero.boundary_eq j] at hx
    exact hx

end Zero

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

theorem BoundaryStageChainWithBounds.boundary_graphPresentation_of_smoothDecomposition
    (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec,
      ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i := by
  obtain ⟨Et, hEt, Rw, -⟩ :=
    C.boundary_rows_of_smoothDecomposition dec geom Q hrd hrd4 hrdc hprem hθ hlift
  exact boundary_graphPresentation_of_rows S Rw hEt

end DifferentialGeometry.Geometry.Collapse

end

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem exists_boundaryTori_with_rimProduct_of_torusPresentation (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc
    βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    (h : ∃ Et : BoundaryTori W S.boundaryCollar.cusp.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) :
    ∃ E : BoundaryTori W B.count, (∃ Dc : DecompositionCertificate W E, Dc.RimProduct) ∧
      ∀ i, range (E.torusMap i) = B.component i := by
  rw [← S.cusp_eq]
  obtain ⟨Et, ⟨D, hD⟩, hEt⟩ := h
  exact ⟨Et, ⟨D, hD⟩, hEt⟩

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

theorem BoundaryStageChainWithBounds.exists_boundaryTori_decompositionCertificate_rimProduct
    (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec,
      ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ E : BoundaryTori W B.count, (∃ Dc : DecompositionCertificate W E, Dc.RimProduct) ∧
      ∀ i, range (E.torusMap i) = B.component i :=
  exists_boundaryTori_with_rimProduct_of_torusPresentation S
    (C.boundary_graphPresentation_of_smoothDecomposition dec geom Q hrd hrd4 hrdc hprem hθ
      hlift)

end DifferentialGeometry.Geometry.Collapse

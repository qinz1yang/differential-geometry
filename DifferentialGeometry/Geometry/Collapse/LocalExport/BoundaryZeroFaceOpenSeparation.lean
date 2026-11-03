module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.ZeroDomainInterior
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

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

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem exists_open_M₁_zeroFace {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (k : S.ZeroIdx) :
    ∃ U : Set W.Carrier, IsOpen U ∧ C.toChain.actualZeroFace k ⊆ U ∧
      C.toChain.zeroDomainCuspCoreInteriorComplement ∩ U = {p | 0 ≤ Z.defFn k p} ∩ U := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1
  obtain ⟨U, hUdef⟩ : ∃ U : Set W.Carrier, U = (⋂ j : {j : S.ZeroIdx // j ≠ k},
      (C.toChain.actualZeroDomain j.1)ᶜ) ∩ ⋂ i, (C.toChain.cuspCore i)ᶜ := ⟨_, rfl⟩
  have hU : IsOpen U := by
    rw [hUdef]
    have h1 : ∀ j : {j : S.ZeroIdx // j ≠ k},
        IsOpen (C.toChain.actualZeroDomain j.1)ᶜ := fun j =>
      (Z.isCompact_domain j.1).isClosed.isOpen_compl
    have h2 : ∀ i, IsOpen (C.toChain.cuspCore i)ᶜ := fun i =>
      (hcomp i).compact_core.isClosed.isOpen_compl
    exact (isOpen_iInter_of_finite h1).inter (isOpen_iInter_of_finite h2)
  have hZd : ∀ j, j ≠ k → Disjoint U (C.toChain.actualZeroDomain j) := by
    intro j hjk
    rw [hUdef]
    exact Set.disjoint_left.mpr fun p hp => mem_iInter.mp hp.1 ⟨j, hjk⟩
  have hCd : Disjoint U C.toChain.cuspCores := by
    rw [hUdef, BoundaryStageChain.cuspCores]
    exact Set.disjoint_left.mpr fun p hp hpc => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hpc
      exact mem_iInter.mp hp.2 i hi
  have hfU : C.toChain.actualZeroFace k ⊆ U := by
    intro p hp
    have hpZ : p ∈ C.toChain.actualZeroDomain k := by
      rw [Z.domain_eq k]
      rw [Z.face_eq k] at hp
      exact le_of_eq hp
    rw [hUdef]
    refine ⟨mem_iInter.mpr fun j => fun hpj => ?_, mem_iInter.mpr fun i => fun hpi => ?_⟩
    · exact Set.disjoint_left.mp (Z.pairwise_disjoint (Ne.symm j.2)) hpZ hpj
    · exact Set.disjoint_left.mp (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ
        i k) hpi hpZ
  exact ⟨U, hU, hfU, M₁_inter_open Z.toBoundaryZeroDefining k hU hZd hCd⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

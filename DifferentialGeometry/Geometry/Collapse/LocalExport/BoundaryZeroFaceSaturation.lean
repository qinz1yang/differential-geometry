module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCoreSaturation
public import DifferentialGeometry.Topology.Connected.Frontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

section Fibres

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

theorem isPreconnected_circleFibre (WF : WholeFiberSpec C Bs) {y : _}
    (hy : y ∈ Bs.base 0) : IsPreconnected (Bs.fibre 0 y) := by
  obtain ⟨e⟩ := WF.circle_fibre y hy
  exact DifferentialGeometry.Topology.isPreconnected_of_homeomorph e

theorem isPreconnected_fibre (WF : WholeFiberSpec C Bs) {st : Fin 3}
    (hst : st ≠ 1) {y : _} (hy : y ∈ Bs.base st) : IsPreconnected (Bs.fibre st y) := by
  fin_cases st
  · exact isPreconnected_circleFibre WF hy
  · exact absurd rfl hst
  · exact isPreconnected_slimFibre WF hy

end Fibres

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

theorem face_saturated {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Zd : BoundaryZeroDefining C.toChain)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
      C.toChain.stageMap st q = C.toChain.stageMap st p →
      p ∉ interior ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) →
      q ∉ interior ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  let P : S.ZeroIdx ⊕ Fin S.boundaryCollar.cusp.count → Set W.Carrier :=
    Sum.elim C.toChain.actualZeroDomain C.toChain.cuspCore
  have hcl : ∀ j, IsClosed (P j) := by
    rintro (k | i)
    · change IsClosed (C.toChain.actualZeroDomain k)
      rw [Zd.domain_eq k]
      exact isClosed_le (Zd.defFn_smooth k).continuous continuous_const
    · exact (hcomp i).compact_core.isClosed
  have hdisj : Pairwise (Disjoint on P) := by
    rintro (k | i) (k' | i') hne
    · exact C.actualZeroDomain_pairwise_disjoint (fun h => hne (congrArg Sum.inl h))
    · exact (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i' k).symm
    · exact C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i k'
    · exact hspec.pairwise_disjoint i i' (fun h => hne (congrArg Sum.inr h))
  have hA : (⋃ j, P j) = (⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores :=
    Set.iUnion_sum
  have hfr : frontier ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) ⊆
      ⋃ j, frontier (P j) := hA ▸ DifferentialGeometry.Topology.frontier_iUnion_subset_of_finite P
  have hFA : Disjoint (⋃ j, frontier (P j))
      (interior ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores)) :=
    hA ▸ DifferentialGeometry.Topology.disjoint_iUnion_frontier_interior P hcl hdisj
  intro st hst p hp q hq hpq hpA hqI
  have hy : C.toChain.stageMap st p ∈ Bs.base st := Bs.image_eq st ▸ mem_image_of_mem _ hp
  have hZ := isPreconnected_fibre WF hst hy
  refine hpA (DifferentialGeometry.Topology.mem_interior_of_isPreconnected hZ hfr hFA ?_ ⟨hp, rfl⟩ ⟨hq, hpq⟩ hqI)
  rintro ⟨r, ⟨hrX, hr⟩, hrF⟩ x ⟨hxX, hx⟩
  have hxr : C.toChain.stageMap st x = C.toChain.stageMap st r := hx.trans hr.symm
  obtain ⟨j, hj⟩ := mem_iUnion.mp hrF
  refine mem_iUnion.mpr ⟨j, ?_⟩
  rcases j with k | i
  · change x ∈ frontier (C.toChain.actualZeroDomain k)
    change r ∈ frontier (C.toChain.actualZeroDomain k) at hj
    rw [Zd.frontier_eq k] at hj ⊢
    exact C.toChain.zeroFace_saturated (zeroTag_mem_stageTags S st k) hj hxr
  · change x ∈ frontier (C.toChain.cuspCore i)
    change r ∈ frontier (C.toChain.cuspCore i) at hj
    have hf : frontier (C.toChain.cuspCore i) = C.toChain.cuspFront i :=
      (hcomp i).relative_frontier_eq
    rw [hf] at hj ⊢
    exact C.toChain.cuspFront_saturated st i hj hxr

theorem M₁_saturated_of_defining {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Zd : BoundaryZeroDefining C.toChain)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ st : Fin 3, st ≠ 1 → C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source st =
      Bs.source st ∩ C.toChain.stageMap st ⁻¹' (C.toChain.stageMap st '' (C.toChain.zeroDomainCuspCoreInteriorComplement ∩
        Bs.source st)) := by
  intro st hst
  ext q
  constructor
  · rintro ⟨hqM, hqX⟩
    exact ⟨hqX, q, ⟨hqM, hqX⟩, rfl⟩
  · rintro ⟨hqX, p, ⟨hpM, hpX⟩, hpq⟩
    exact ⟨C.face_saturated WF Zd hrd hrd4 hrdc hprem hθ st hst p hpX q hqX hpq.symm
      hpM, hqX⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

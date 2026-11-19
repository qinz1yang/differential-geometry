module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFrontSlimFibre
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimDomainFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCoreSaturation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefiningFunctionExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.FoundationBoundaryCollarBlock
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.Connected.Frontier
public import DifferentialGeometry.Topology.Fibration.LocalProductChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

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

theorem isPreconnected_slim_fibre (WF : BoundarySmoothWholeFiberSpec C Bs) {y : _}
    (hy : y ∈ Bs.base 2) : IsPreconnected (Bs.fibre 2 y) := by
  rw [isPreconnected_iff_preconnectedSpace]
  rcases WF.slim_fibre y hy with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have : PreconnectedSpace (Metric.sphere (0 : E3) 1) := by
      rw [← isPreconnected_iff_preconnectedSpace]
      refine (isConnected_sphere ?_ 0 zero_le_one).isPreconnected
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      exact_mod_cast (by norm_num : 1 < 3)
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  · exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous

theorem isPreconnected_circle_fibre (WF : BoundarySmoothWholeFiberSpec C Bs) {y : _}
    (hy : y ∈ Bs.base 0) : IsPreconnected (Bs.fibre 0 y) := by
  obtain ⟨e⟩ := WF.circle_fibre y hy
  exact DifferentialGeometry.Topology.isPreconnected_of_homeomorph e

theorem isPreconnected_fibre_of_sourceBufferedFive (WF : BoundarySmoothWholeFiberSpec C Bs) {st : Fin 3}
    (hst : st ≠ 1) {y : _} (hy : y ∈ Bs.base st) : IsPreconnected (Bs.fibre st y) := by
  fin_cases st
  · exact isPreconnected_circle_fibre WF hy
  · exact absurd rfl hst
  · exact isPreconnected_slim_fibre WF hy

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

theorem saturated_frontier_fibre_subset {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Zd : BoundaryZeroDefining C.toChain)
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
  have hZ := isPreconnected_fibre_of_sourceBufferedFive WF hst hy
  have hZF : ¬ (Bs.fibre st (C.toChain.stageMap st p) ∩
      (⋃ j, frontier (P j))).Nonempty := by
    rintro ⟨r, ⟨hrX, hr⟩, hrF⟩
    have hqF : q ∈ ⋃ j, frontier (P j) := by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hrF
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rcases j with k | i
      · change q ∈ frontier (C.toChain.actualZeroDomain k)
        change r ∈ frontier (C.toChain.actualZeroDomain k) at hj
        rw [Zd.frontier_eq k] at hj ⊢
        exact C.toChain.zeroFace_saturated (zeroTag_mem_stageTags S st k) hj (hpq.trans hr.symm)
      · change q ∈ frontier (C.toChain.cuspCore i)
        change r ∈ frontier (C.toChain.cuspCore i) at hj
        have hf : frontier (C.toChain.cuspCore i) = C.toChain.cuspFront i :=
          (hcomp i).relative_frontier_eq
        rw [hf] at hj ⊢
        exact C.toChain.cuspFront_saturated st i hj (hpq.trans hr.symm)
    exact Set.disjoint_left.mp hFA hqF hqI
  have hdisj : Disjoint (Bs.fibre st (C.toChain.stageMap st p))
      (frontier ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores)) := by
    rw [Set.disjoint_left]
    intro x hxZ hxfr
    exact hZF ⟨x, hxZ, hfr hxfr⟩
  exact hpA (DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
    hZ hdisj ⟨q, ⟨hq, hpq⟩, hqI⟩ ⟨hp, rfl⟩)

theorem stageMap_saturated_on_of_defining {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Zd : BoundaryZeroDefining C.toChain)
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
    exact ⟨C.saturated_frontier_fibre_subset WF Zd hrd hrd4 hrdc hprem hθ st hst p hpX q hqX hpq.symm
      hpM, hqX⟩

theorem stageMap_saturated_on {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ st : Fin 3, st ≠ 1 → C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source st =
      Bs.source st ∩ C.toChain.stageMap st ⁻¹' (C.toChain.stageMap st '' (C.toChain.zeroDomainCuspCoreInteriorComplement ∩
        Bs.source st)) := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  exact C.stageMap_saturated_on_of_defining WF Zd hrd hrd4 hrdc hprem hθ

theorem source_inter_preimage_slimBaseDomain_eq {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' Bs.slimBaseDomain =
      C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2 :=
  (C.stageMap_saturated_on WF hεr hrd hrd4 hrdc hprem hθ 2 (by decide)).symm

theorem exists_isOpen_inter_image_eq_singleton {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {Fd : W.Carrier → ℝ}
    (hFd : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fd) {cc : ℝ} {p : W.Carrier} (hpX : p ∈ Bs.source 2)
    (hfib : ∀ q ∈ Bs.source 2, C.toChain.stageMap 2 q = C.toChain.stageMap 2 p → Fd q = cc)
    (hsat : ∀ q ∈ Bs.source 2, ∀ q' ∈ Bs.source 2,
      C.toChain.stageMap 2 q = C.toChain.stageMap 2 q' → Fd q = cc → Fd q' = cc)
    (hreg : mfderiv W.model 𝓘(ℝ, ℝ) Fd p ≠ 0) :
    ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
      O ∩ C.toChain.stageMap 2 '' ({q | Fd q = cc} ∩ Bs.source 2) = {C.toChain.stageMap 2 p} := by
  have hw : C.toChain.stageMap 2 p ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hpX
  have hB : C.toChain.stageMap 2 '' Bs.source 2 ⊆ Bs.base 2 := (Bs.image_eq 2).subset
  rcases WF.slim_chart _ hw with h | h
  · exact DifferentialGeometry.Topology.SmoothProductChartAt.exists_isOpen_inter_image_eq_singleton h hB
      (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]) hFd hfib hsat hpX rfl hreg
  · exact DifferentialGeometry.Topology.SmoothProductChartAt.exists_isOpen_inter_image_eq_singleton h hB
      (by rw [finrank_euclideanSpace_fin, Module.finrank_prod, finrank_euclideanSpace_fin]) hFd hfib
      hsat hpX rfl hreg

theorem cuspFront_eq_fibre_of_nonempty_inter_source {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ i : Fin S.boundaryCollar.cusp.count, (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty →
      ∃ y ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y := by
  rintro i ⟨p, hp, hpX⟩
  obtain ⟨hsm, hfeq, hreg⟩ := C.cuspFront_level_data hrd hrd4 hrdc hprem hθ i
  have hSX : C.toChain.cuspFront i ∩ Bs.source 2 = Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹'
      (C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2)) := by
    ext q
    constructor
    · rintro ⟨hq, hqX⟩
      exact ⟨hqX, q, ⟨hq, hqX⟩, rfl⟩
    · rintro ⟨hqX, p', ⟨hp', hpX'⟩, hpq⟩
      exact ⟨C.toChain.cuspFront_saturated 2 i hp' hpq.symm, hqX⟩
  have hfibsub := C.cuspFront_fibre_subset_direct (Bs := Bs) i hp
  obtain ⟨O, hO, hOD⟩ := C.exists_isOpen_inter_image_eq_singleton WF hsm hpX (cc := 40)
    (fun q hq hqp => by
      have h : q ∈ C.toChain.cuspFront i := hfibsub ⟨hq, hqp⟩
      rw [hfeq] at h
      exact h)
    (fun q hq q' hq' hqq' hq0 => by
      have hqf : q ∈ C.toChain.cuspFront i ∩ Bs.source 2 :=
        ⟨by rw [hfeq]; exact hq0, hq⟩
      have h : q' ∈ C.toChain.cuspFront i ∩ Bs.source 2 := by
        rw [hSX]
        exact ⟨hq', q, hqf, hqq'⟩
      have h' : q' ∈ C.toChain.cuspFront i := h.1
      rw [hfeq] at h'
      exact h')
    (hreg p hp)
  rw [← hfeq] at hOD
  refine ⟨C.toChain.stageMap 2 p, Bs.image_eq 2 ▸ mem_image_of_mem _ hpX, ?_⟩
  exact DifferentialGeometry.Topology.eq_fiber_of_isPreconnected_of_isolated
    (C.toChain.stageMap 2) (Bs.source 2) (C.toChain.cuspFront i)
    (C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2))
    (Bs.isOpen_source 2 (by decide)) (Bs.continuousOn_stageMap 2)
    (C.isPreconnected_cuspFront hrd hrd4 hrdc hprem hθ i) hSX ⟨O, hO, hOD⟩
    (Bs.proper 2 {C.toChain.stageMap 2 p}
      (singleton_subset_iff.mpr (Bs.image_eq 2 ▸ mem_image_of_mem _ hpX)) isCompact_singleton)
    ⟨p, hpX, rfl⟩

section

variable {Bs : Bases C.toChain}

theorem cuspFront_image_eq_singleton (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {rd : ℝ}
    (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count)
    (hne : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty) :
    ∃ y ∈ Bs.base 2,
      C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2) = {y} := by
  obtain ⟨y, hy, hfib⟩ := C.cuspFront_eq_fibre_of_nonempty_inter_source WF hrd hrd4 hrdc hprem hθ i hne
  refine ⟨y, hy, ?_⟩
  obtain ⟨p, hp, hpX⟩ := hne
  have hpy : C.toChain.stageMap 2 p = y := by
    have hp' : p ∈ Bs.fibre 2 y := hfib ▸ hp
    exact hp'.2
  ext z
  constructor
  · rintro ⟨q, ⟨hq, hqX⟩, rfl⟩
    have hq' : q ∈ Bs.fibre 2 y := hfib ▸ hq
    exact hq'.2
  · intro hz
    rw [mem_singleton_iff] at hz
    exact ⟨p, ⟨hp, hpX⟩, hpy.trans hz.symm⟩

end

theorem relFrontier_slimBaseDomain_subset_stageMap_frontier {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    Bs.slimBaseDomain \ relInterior (Bs.base 2) Bs.slimBaseDomain ⊆
      C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  exact relFrontier_image_subset (Bs.continuousOn_stageMap 2) (Bs.image_eq 2)
    (Bs.proper 2) C.toChain.isClosed_M₁ fun p hp q hq hpq hpM =>
    C.saturated_frontier_fibre_subset WF Zd hrd hrd4 hrdc hprem hθ 2 (by decide) p hp q hq hpq hpM

theorem boundary_collar_certificate {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (∀ i : Fin S.boundaryCollar.cusp.count,
      ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (S.boundaryCollar.block i) ∧
        (∀ x, (S.boundaryCollar.block i x).1 = S.boundaryCollar.height i x * (S.boundaryCollar.block i x).2 ∧
          (S.boundaryCollar.block i x).2 = S.boundaryCollar.cutoff i x) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) =
            boundaryProfile (S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p))) ∧
        (∀ x, S.boundaryCollar.cutoff i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, S.boundaryCollar.block i x ≠ 0 → 20 < S.boundaryCollar.height i x ∧ S.boundaryCollar.height i x < 90) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p) ∈ Icc (30 : ℝ) 80 →
            S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) = 1) ∧
        tsupport (S.boundaryCollar.block i) ⊆ (S.boundaryCollar.cusp.collar i).toFun ''
          {p : CuspHalfSpace | 20 - cuspTolerance (β 1) βd εN ≤ p.2.val 0 ∧
            p.2.val 0 ≤ 90 + cuspTolerance (β 1) βd εN}) ∧
    ((∀ k : Fin 4, ContMDiff W.model
        𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ (C.toChain.stage k)) ∧
      (∀ (k : Fin 3) (p : W.Carrier),
        ‖C.toChain.stage k.succ p - S.boundaryOriginalMap p‖ < c k * S.rho p) ∧
      (∀ k : Fin 3, ∃ Hd : ℝ, Hd < c k ∧ ∀ (p : W.Carrier) (v : TangentSpace W.model p),
        ‖mvfderiv W.model (C.toChain.stage k.succ) p v -
            mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ Hd * Real.sqrt (g.inner p v v)) ∧
      (∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle)) ∧
      (∀ y ∈ Bs.base 2, Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
        Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle)) ∧
      (∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
        Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
          Bs.fibre 1 y ∩ {p | C.toChain.heightRatio p = 4 * Δ})) ∧
    (((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
        S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ‖S.boundaryBlockCLM i (C.toChain.stage k p) -
          S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      ‖S.boundaryBlockCLM i z - S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ <
        20 * c 2 * rd) ∧
    (∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.toChain.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤
          c 2 * Real.sqrt (g.inner x v v))) ∧
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
        S.toBoundarySupplyCore.zeroBall :=
  ⟨fun i => collar_block S.boundaryCollar i,
    ⟨C.stage_smooth, C.stage_error_lt, C.stage_derivative_lt,
      WF.circle_fibre, WF.slim_fibre, WF.edge_fibre⟩,
    ⟨C.on_boundary_chain hrd hprem, C.derivative_on_boundary_chain⟩,
    C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ⟩

end BoundaryStageChainWithBounds

theorem exists_boundary_collar_certificate
    (h : Nonempty (BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj))
    (hA4 : ∀ C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj,
      ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj,
      ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs ∧
    ((∀ i : Fin S.boundaryCollar.cusp.count,
      ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (S.boundaryCollar.block i) ∧
        (∀ x, (S.boundaryCollar.block i x).1 = S.boundaryCollar.height i x * (S.boundaryCollar.block i x).2 ∧
          (S.boundaryCollar.block i x).2 = S.boundaryCollar.cutoff i x) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) =
            boundaryProfile (S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p))) ∧
        (∀ x, S.boundaryCollar.cutoff i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, S.boundaryCollar.block i x ≠ 0 → 20 < S.boundaryCollar.height i x ∧ S.boundaryCollar.height i x < 90) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p) ∈ Icc (30 : ℝ) 80 →
            S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) = 1) ∧
        tsupport (S.boundaryCollar.block i) ⊆ (S.boundaryCollar.cusp.collar i).toFun ''
          {p : CuspHalfSpace | 20 - cuspTolerance (β 1) βd εN ≤ p.2.val 0 ∧
            p.2.val 0 ≤ 90 + cuspTolerance (β 1) βd εN}) ∧
    ((∀ k : Fin 4, ContMDiff W.model
        𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ (C.toChain.stage k)) ∧
      (∀ (k : Fin 3) (p : W.Carrier),
        ‖C.toChain.stage k.succ p - S.boundaryOriginalMap p‖ < c k * S.rho p) ∧
      (∀ k : Fin 3, ∃ Hd : ℝ, Hd < c k ∧ ∀ (p : W.Carrier) (v : TangentSpace W.model p),
        ‖mvfderiv W.model (C.toChain.stage k.succ) p v -
            mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ Hd * Real.sqrt (g.inner p v v)) ∧
      (∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle)) ∧
      (∀ y ∈ Bs.base 2, Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
        Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle)) ∧
      (∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
        Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
          Bs.fibre 1 y ∩ {p | C.toChain.heightRatio p = 4 * Δ})) ∧
    (((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
        S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ‖S.boundaryBlockCLM i (C.toChain.stage k p) -
          S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      ‖S.boundaryBlockCLM i z - S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ <
        20 * c 2 * rd) ∧
    (∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.toChain.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤
          c 2 * Real.sqrt (g.inner x v v))) ∧
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
        S.toBoundarySupplyCore.zeroBall ) := by
  obtain ⟨C⟩ := h
  obtain ⟨Bs, WF⟩ := hA4 C
  exact ⟨C, Bs, WF, C.boundary_collar_certificate WF hrd hrd4 hrdc hprem hθ⟩

end DifferentialGeometry.Geometry.Collapse

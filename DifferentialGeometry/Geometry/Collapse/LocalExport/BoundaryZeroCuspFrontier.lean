module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreOnChain
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcsFromIntervals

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

section Topology

variable {X ι : Type*} [TopologicalSpace X] [Finite ι] {P : ι → Set X}

theorem interior_iUnion_of_disjoint_closed (hc : ∀ i, IsClosed (P i))
    (hd : Pairwise (Disjoint on P)) : interior (⋃ i, P i) = ⋃ i, interior (P i) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => interior_mono
    (subset_iUnion P i))
  obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hx)
  have hopen : IsOpen (interior (⋃ j, P j) ∩ ⋂ j : {j // j ≠ i}, (P j)ᶜ) :=
    isOpen_interior.inter (isOpen_iInter_of_finite fun j => (hc j).isOpen_compl)
  have hxN : x ∈ interior (⋃ j, P j) ∩ ⋂ j : {j // j ≠ i}, (P j)ᶜ :=
    ⟨hx, mem_iInter.mpr fun j hxj => Set.disjoint_left.mp (hd j.2.symm) hi hxj⟩
  have hsub : interior (⋃ j, P j) ∩ ⋂ j : {j // j ≠ i}, (P j)ᶜ ⊆ P i := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (interior_subset hy)
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd hj (mem_iInter.mp hy' ⟨j, hji⟩)
  exact mem_iUnion.mpr ⟨i, mem_interior.mpr ⟨_, hsub, hopen, hxN⟩⟩

theorem frontier_compl_interior_iUnion {F : ι → Set X} (hc : ∀ i, IsClosed (P i))
    (hd : Pairwise (Disjoint on P)) (hF : ∀ i, frontier (P i) = F i)
    (hreg : ∀ i, F i ⊆ closure (interior (P i))) :
    frontier (interior (⋃ i, P i))ᶜ = ⋃ i, F i := by
  have hcl : ∀ i, closure (interior (P i)) = P i := fun i =>
    Subset.antisymm (closure_minimal interior_subset (hc i)) (by
      intro x hx
      by_cases hxi : x ∈ interior (P i)
      · exact subset_closure hxi
      · exact hreg i (hF i ▸ ((hc i).frontier_eq ▸ ⟨hx, hxi⟩)))
  rw [frontier_compl, isOpen_interior.frontier_eq, interior_iUnion_of_disjoint_closed hc hd,
    closure_iUnion_of_finite]
  simp_rw [hcl]
  ext x
  simp only [Set.mem_sdiff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨⟨i, hi⟩, hn⟩
    exact ⟨i, hF i ▸ (hc i).frontier_eq ▸ ⟨hi, hn i⟩⟩
  · rintro ⟨i, hi⟩
    rw [← hF i, (hc i).frontier_eq] at hi
    refine ⟨⟨i, hi.1⟩, fun j hj => ?_⟩
    by_cases hji : j = i
    · exact hi.2 (hji ▸ hj)
    · exact Set.disjoint_left.mp (hd hji) (interior_subset hj) hi.1

theorem subset_piece_of_isPreconnected {F : ι → Set X} (hc : ∀ i, IsClosed (F i))
    (hd : Pairwise (Disjoint on F)) {s : Set X} (hs : IsPreconnected s) (hsub : s ⊆ ⋃ i, F i)
    {p : X} (hps : p ∈ s) {i : ι} (hpi : p ∈ F i) : s ⊆ F i := by
  have hv : IsClosed (⋃ j : {j // j ≠ i}, F j) := isClosed_iUnion_of_finite fun j => hc j
  have huv : F i ∩ ⋃ j : {j // j ≠ i}, F j = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hx'⟩ => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
    exact Set.disjoint_left.mp (hd j.2.symm) hx hj
  have hcover : s ⊆ F i ∪ ⋃ j : {j // j ≠ i}, F j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub hx)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hs _ _ (hc i) hv hcover
      (by rw [huv, inter_empty]) with h | h
  · exact h
  · exact absurd (show p ∈ F i ∩ ⋃ j : {j // j ≠ i}, F j from ⟨hpi, h hps⟩) (by rw [huv]; simp)

end Topology

section Fermat

variable {W : CompactCarrier.{0}}

theorem mfderiv_eq_zero_of_isLocalMin {f : W.Carrier → ℝ} {x : W.Carrier}
    (hx : W.model.IsInteriorPoint x) (hf : IsLocalMin f x) :
    mfderiv W.model 𝓘(ℝ, ℝ) f x = 0 := by
  by_cases hd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) f x
  · rw [hd.mfderiv]
    have h0 : fderivWithin ℝ (writtenInExtChartAt W.model 𝓘(ℝ, ℝ) x f) (range W.model)
        ((extChartAt W.model x) x) = 0 := by
      rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
      apply IsLocalMin.fderiv_eq_zero
      have hw : writtenInExtChartAt W.model 𝓘(ℝ, ℝ) x f = f ∘ (extChartAt W.model x).symm := by
        ext y
        simp [writtenInExtChartAt]
      rw [hw]
      apply IsLocalMin.comp_continuous
      · rw [extChartAt_to_inv]
        exact hf
      · exact continuousAt_extChartAt_symm x
    rw [h0]
    ext v
    simp
  · exact mfderiv_zero_of_not_mdifferentiableAt hd

theorem mem_closure_lt_of_mfderiv_ne_zero {f : W.Carrier → ℝ} {x : W.Carrier}
    (hx : W.model.IsInteriorPoint x) (hf : mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0) :
    x ∈ closure {y | f y < f x} := by
  rw [mem_closure_iff_nhds]
  intro U hU
  by_contra h
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at h
  refine hf (mfderiv_eq_zero_of_isLocalMin hx (Filter.mem_of_superset hU fun y hy => ?_))
  exact not_lt.mp fun hlt : f y < f x => h y ⟨hy, hlt⟩

end Fermat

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

theorem isPreconnected_slimFibre (WF : WholeFiberSpec C Bs) {y : _}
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

theorem fibre_subset_frontier_M₁ (WF : WholeFiberSpec C Bs)
    (Z : BoundaryZeroDomains C Bs) {p : W.Carrier} (hp : p ∈ frontier C.zeroDomainCuspCoreInteriorComplement)
    (hpX : p ∈ Bs.source 2) : Bs.fibre 2 (C.stageMap 2 p) ⊆ frontier C.zeroDomainCuspCoreInteriorComplement := by
  have hcl := C.isClosed_M₁
  have hsat : ∀ x ∈ Bs.source 2, ∀ z ∈ Bs.source 2, C.stageMap 2 z = C.stageMap 2 x →
      x ∈ C.zeroDomainCuspCoreInteriorComplement → z ∈ C.zeroDomainCuspCoreInteriorComplement := fun x hx z hz hzx hxM =>
    Z.face_saturated 2 (by decide) x hx z hz hzx hxM
  have hpM : p ∈ C.zeroDomainCuspCoreInteriorComplement := hcl.frontier_subset hp
  rintro q ⟨hqX, hq⟩
  have hqp : C.stageMap 2 q = C.stageMap 2 p := hq
  have hqM : q ∈ C.zeroDomainCuspCoreInteriorComplement := hsat p hpX q hqX hqp hpM
  rw [hcl.frontier_eq]
  refine ⟨hqM, fun hqI => ?_⟩
  obtain ⟨O, hO, hOB⟩ := WF.slimStage_relOpen (interior C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2)
    inter_subset_right (isOpen_interior.inter (Bs.isOpen_source 2 (by decide)))
  have hqO : C.stageMap 2 q ∈ O := by
    have h : C.stageMap 2 q ∈ C.stageMap 2 '' (interior C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) :=
      mem_image_of_mem _ ⟨hqI, hqX⟩
    rw [← hOB] at h
    exact h.1
  have hN : IsOpen (Bs.source 2 ∩ C.stageMap 2 ⁻¹' O) :=
    (Bs.continuousOn_stageMap 2).isOpen_inter_preimage (Bs.isOpen_source 2 (by decide)) hO
  have hNM : Bs.source 2 ∩ C.stageMap 2 ⁻¹' O ⊆ C.zeroDomainCuspCoreInteriorComplement := by
    rintro z ⟨hzX, hzO⟩
    have hzB : C.stageMap 2 z ∈ O ∩ Bs.base 2 :=
      ⟨hzO, Bs.image_eq 2 ▸ mem_image_of_mem _ hzX⟩
    rw [hOB] at hzB
    obtain ⟨z', ⟨hz'I, hz'X⟩, hz'z⟩ := hzB
    exact hsat z' hz'X z hzX hz'z.symm (interior_subset hz'I)
  have hpI : p ∈ interior C.zeroDomainCuspCoreInteriorComplement :=
    mem_interior.mpr ⟨_, hNM, hN, hpX, show C.stageMap 2 p ∈ O from hqp ▸ hqO⟩
  rw [hcl.frontier_eq] at hp
  exact hp.2 hpI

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

theorem isInteriorPoint_of_mem_actualZeroFace (k : S.ZeroIdx) {x : W.Carrier}
    (hx : x ∈ C.toChain.actualZeroFace k) : W.model.IsInteriorPoint x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hΔ, -, -, he, hT, -⟩ := C.std
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  rw [C.toChain.actualZeroFace_eq_image hT1 he k] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.property.2

theorem actualZeroFace_subset_closure_interior (Zd : BoundaryZeroDefining C.toChain)
    (k : S.ZeroIdx) :
    C.toChain.actualZeroFace k ⊆ closure (interior (C.toChain.actualZeroDomain k)) := by
  intro x hx
  have h0 : Zd.defFn k x = 0 := by
    have h := hx
    rw [Zd.face_eq k] at h
    exact h
  have hcl := mem_closure_lt_of_mfderiv_ne_zero
    (C.isInteriorPoint_of_mem_actualZeroFace k hx) (Zd.defFn_regular k x h0)
  rw [h0] at hcl
  refine closure_mono ?_ hcl
  rw [Zd.domain_eq k]
  exact interior_maximal (fun y (hy : Zd.defFn k y < 0) => le_of_lt hy)
    (isOpen_lt (Zd.defFn_smooth k).continuous continuous_const)

theorem cuspFront_subset_closure_interior {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    C.toChain.cuspFront i ⊆ closure (interior (C.toChain.cuspCore i)) := by
  have hεd := epsBoundary_lt hrd hrdc
  have hBI := (C.augmentedBoundaryCoord_close_to_block hrd hprem).2.1 3 i
  have hBFM := (C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1 3 i
  have hc₃ := C.validity.c_two_lt_one_hundred_thousandth
  have hR := BoundaryCollar.register_R hεd hc₃
  have hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.toChain.E i) :=
    contMDiff_chainBoundaryU (C.stage_smooth 3) i
  intro x hx
  change x ∈ S.boundaryCollar.toBoundaryCollar.cuspFront i (chainBoundaryU C.toChain.E)
    (chainBoundaryV C.toChain.E) at hx
  change x ∈ closure (interior (S.boundaryCollar.toBoundaryCollar.cuspCore i
    (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)))
  have hint := (S.boundaryCollar.toBoundaryCollar.mem_strip_of_mem_front hεd hBI hx).2
  have hx40 : S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) x = 40 := by
    rw [S.boundaryCollar.toBoundaryCollar.cuspFront_eq hεd hBI hBFM] at hx
    exact hx
  have hreg := S.boundaryCollar.toBoundaryCollar.mfderiv_coreLevel_ne_zero i
    (cuspTolerance_le_thousandth _ _ _) hu C.toChain.c_two_pos.le hR
    (fun y _ => (hBI y).1) (C.derivative_on_boundary_chain i) (le_of_eq hx40)
  have hcl := mem_closure_lt_of_mfderiv_ne_zero hint hreg
  rw [hx40] at hcl
  refine closure_mono ?_ hcl
  rw [S.boundaryCollar.toBoundaryCollar.cuspCore_eq hεd hBI hBFM]
  exact interior_maximal (fun y (hy : S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) y < 40) => le_of_lt hy)
    (isOpen_lt (S.boundaryCollar.toBoundaryCollar.contMDiff_coreLevel i hu).continuous
      continuous_const)

theorem cuspCore_disjoint_actualZeroDomain {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) (k : S.ZeroIdx) :
    Disjoint (C.toChain.cuspCore i) (C.toChain.actualZeroDomain k) :=
  S.toBoundarySupplyCore.cuspCore_disjoint_of_subset_supplyZeroBall
    (C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ) C.toChain.actualZeroDomain
    (fun k => k.1) (fun k => ⟨(Set.Finite.mem_toFinset _).mp k.2,
      C.actualZeroDomain_subset_ball k⟩) i k

theorem frontier_M₁_of_defining (Zd : BoundaryZeroDefining C.toChain) {rd : ℝ}
    (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    frontier C.toChain.zeroDomainCuspCoreInteriorComplement =
      (⋃ k, C.toChain.actualZeroFace k) ∪ ⋃ i, C.toChain.cuspFront i := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  have hM : C.toChain.zeroDomainCuspCoreInteriorComplement = (interior (⋃ t, Sum.elim C.toChain.actualZeroDomain
      C.toChain.cuspCore t))ᶜ := by
    rw [iUnion_sum]
    rfl
  have hR : (⋃ k, C.toChain.actualZeroFace k) ∪ ⋃ i, C.toChain.cuspFront i =
      ⋃ t, Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t := by
    rw [iUnion_sum]
    rfl
  rw [hM, hR]
  refine frontier_compl_interior_iUnion ?_ ?_ ?_ ?_
  · rintro (k | i)
    · exact (C.isCompact_actualZeroDomain k).isClosed
    · exact (hcomp i).compact_core.isClosed
  · rintro (k | i) (k' | i') hne
    · exact C.actualZeroDomain_pairwise_disjoint fun h => hne (congrArg Sum.inl h)
    · exact (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i' k).symm
    · exact C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i k'
    · exact hspec.pairwise_disjoint i i' fun h => hne (congrArg Sum.inr h)
  · rintro (k | i)
    · exact Zd.frontier_eq k
    · exact (hcomp i).relative_frontier_eq
  · rintro (k | i)
    · exact C.actualZeroFace_subset_closure_interior Zd k
    · exact C.cuspFront_subset_closure_interior hrd hrd4 hrdc hprem hθ i

theorem frontier_M₁ {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    frontier C.toChain.zeroDomainCuspCoreInteriorComplement =
      (⋃ k, C.toChain.actualZeroFace k) ∪ ⋃ i, C.toChain.cuspFront i :=
  C.frontier_M₁_of_defining Z.toBoundaryZeroDefining hrd hrd4 hrdc hprem hθ

theorem faceFront_closed_disjoint (Zd : BoundaryZeroDefining C.toChain) {rd : ℝ}
    (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (∀ t, IsClosed (Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t)) ∧
      Pairwise (Disjoint on Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  have hfZ : ∀ k, C.toChain.actualZeroFace k ⊆ C.toChain.actualZeroDomain k :=
    fun k x hx => by
      rw [Zd.face_eq k] at hx
      rw [Zd.domain_eq k]
      exact le_of_eq hx
  have hfC : ∀ i, C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := fun i => by
    have h := (hcomp i).compact_core.isClosed.frontier_subset
    rw [(hcomp i).relative_frontier_eq] at h
    exact h
  refine ⟨?_, ?_⟩
  · rintro (k | i)
    · change IsClosed (C.toChain.actualZeroFace k)
      rw [Zd.face_eq k]
      exact isClosed_eq (Zd.defFn_smooth k).continuous continuous_const
    · have h := isClosed_frontier (s := S.boundaryCollar.toBoundaryCollar.cuspCore i
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E))
      rw [(hcomp i).relative_frontier_eq] at h
      exact h
  · rintro (k | i) (k' | i') hne
    · exact (C.actualZeroDomain_pairwise_disjoint fun h => hne (congrArg Sum.inl h)).mono
        (hfZ k) (hfZ k')
    · exact (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i' k).symm.mono
        (hfZ k) (hfC i')
    · exact (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i k').mono
        (hfC i) (hfZ k')
    · exact (hspec.pairwise_disjoint i i' fun h => hne (congrArg Sum.inr h)).mono (hfC i)
        (hfC i')

theorem frontier_M₁_eq_iUnion_sum {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    frontier C.toChain.zeroDomainCuspCoreInteriorComplement =
      ⋃ t, Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t := by
  rw [C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ, iUnion_sum]
  rfl

theorem zeroFace_fibre_subset {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (k : S.ZeroIdx) {p : W.Carrier}
    (hp : p ∈ C.toChain.actualZeroFace k) (hpX : p ∈ Bs.source 2) :
    Bs.fibre 2 (C.toChain.stageMap 2 p) ⊆ C.toChain.actualZeroFace k := by
  have hF := C.frontier_M₁_eq_iUnion_sum Z hrd hrd4 hrdc hprem hθ
  have hpF : p ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement :=
    hF.symm.subset (mem_iUnion.mpr ⟨Sum.inl k, hp⟩)
  obtain ⟨hc, hd⟩ := C.faceFront_closed_disjoint Z.toBoundaryZeroDefining hrd hrd4 hrdc
    hprem hθ
  exact subset_piece_of_isPreconnected
    (F := Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront)
    (s := Bs.fibre 2 (C.toChain.stageMap 2 p)) (p := p) (i := Sum.inl k) hc hd
    (isPreconnected_slimFibre WF (Bs.image_eq 2 ▸ mem_image_of_mem _ hpX))
    ((fibre_subset_frontier_M₁ WF Z hpF hpX).trans hF.subset) ⟨hpX, rfl⟩ hp

theorem cuspFront_fibre_subset {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) (hpX : p ∈ Bs.source 2) :
    Bs.fibre 2 (C.toChain.stageMap 2 p) ⊆ C.toChain.cuspFront i := by
  have hF := C.frontier_M₁_eq_iUnion_sum Z hrd hrd4 hrdc hprem hθ
  have hpF : p ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement :=
    hF.symm.subset (mem_iUnion.mpr ⟨Sum.inr i, hp⟩)
  obtain ⟨hc, hd⟩ := C.faceFront_closed_disjoint Z.toBoundaryZeroDefining hrd hrd4 hrdc
    hprem hθ
  exact subset_piece_of_isPreconnected
    (F := Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront)
    (s := Bs.fibre 2 (C.toChain.stageMap 2 p)) (p := p) (i := Sum.inr i) hc hd
    (isPreconnected_slimFibre WF (Bs.image_eq 2 ▸ mem_image_of_mem _ hpX))
    ((fibre_subset_frontier_M₁ WF Z hpF hpX).trans hF.subset) ⟨hpX, rfl⟩ hp

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

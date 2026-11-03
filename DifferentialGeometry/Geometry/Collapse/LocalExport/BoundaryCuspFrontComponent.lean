module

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

section Generic

variable {X : Type*} [TopologicalSpace X]

theorem eq_connectedComponentIn_of_closed_split {H Q F : Set X} (hHc : IsClosed H)
    (hQc : IsClosed Q) (hHQ : Disjoint H Q) (hH : IsPreconnected H) (hHF : H ⊆ F)
    (hF : F ⊆ H ∪ Q) {p : X} (hp : p ∈ H) : H = connectedComponentIn F p := by
  refine Subset.antisymm (hH.subset_connectedComponentIn hp hHF) ?_
  have hpc : IsPreconnected (connectedComponentIn F p) := isPreconnected_connectedComponentIn
  have hpF : p ∈ connectedComponentIn F p := mem_connectedComponentIn (hHF hp)
  have hsub : connectedComponentIn F p ⊆ F := connectedComponentIn_subset F p
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpc H Q hHc hQc (hsub.trans hF)
    (by rw [hHQ.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h hpF) (Set.disjoint_left.mp hHQ hp)

theorem relInterior_subset {Y Z : Set X} : relInterior Y Z ⊆ Z := fun x hx => by
  obtain ⟨hxY, O, -, hxO, hO⟩ := mem_relInterior_iff.mp hx
  exact hO ⟨hxO, hxY⟩

theorem isClosed_sdiff_relInterior {M : Set X} (hM : IsClosed M) (A : Set X) :
    IsClosed (M \ relInterior M A) := by
  have h : M \ relInterior M A = Subtype.val '' (interior (Subtype.val ⁻¹' A : Set M))ᶜ := by
    ext x
    constructor
    · rintro ⟨hxM, hx⟩
      exact ⟨⟨x, hxM⟩, fun hi => hx ⟨⟨x, hxM⟩, hi, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, fun ⟨z, hz, hzy⟩ => hy ?_⟩
      have hzy' : z = y := Subtype.ext hzy
      rwa [hzy'] at hz
  rw [h]
  exact hM.isClosedEmbedding_subtypeVal.isClosedMap _ isOpen_interior.isClosed_compl

theorem frontier_remainder_subset {M P : Set X} (hM : IsClosed M) (hP : IsClosed P) :
    frontier (M \ relInterior M P) ⊆ frontier M ∪ P := by
  intro x hx
  by_contra hne
  rw [mem_union, not_or] at hne
  obtain ⟨hxF, hxP⟩ := hne
  have hxM : x ∈ M := (hM.closure_subset_iff.mpr sdiff_subset) hx.1
  have hxi : x ∈ interior M := by
    by_contra h
    exact hxF ⟨subset_closure hxM, h⟩
  apply hx.2
  rw [mem_interior]
  refine ⟨interior M ∩ Pᶜ, ?_, isOpen_interior.inter hP.isOpen_compl, hxi, hxP⟩
  intro y hy
  exact ⟨interior_subset hy.1, fun hr => hy.2 (relInterior_subset hr)⟩

end Generic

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
    δn n B oM}

namespace BoundaryZeroDomains

variable {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

theorem isClosed_slimPieceOf (Z : BoundaryZeroDomains C Bs)
    {Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (hK : IsCompact Kset) (hKB : Kset ⊆ Bs.base 2) : IsClosed (Bs.slimPieceOf Kset) := by
  have heq : Bs.slimPieceOf Kset = (Bs.source 2 ∩ C.stageMap 2 ⁻¹' Kset) ∩ C.zeroDomainCuspCoreInteriorComplement := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨hq.1, hq.2.1⟩, Z.slimPieceOf_subset_M₁ Kset hq⟩
    · rintro ⟨⟨hqX, hqK⟩, hqM⟩
      exact ⟨hqX, hqK, q, ⟨hqM, hqX⟩, rfl⟩
  rw [heq]
  exact ((Bs.proper 2 Kset hKB hK).inter_right C.isClosed_M₁).isClosed

end BoundaryZeroDomains

variable {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem isConnected_cuspFront {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    IsConnected (C.toChain.cuspFront i) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1 i
  have hfc : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    have h := hcomp.compact_core.isClosed.frontier_subset
    rw [hcomp.relative_frontier_eq] at h
    exact h
  obtain ⟨cs, hcs⟩ := hcomp.labelled_smooth_product
  let _ := cs
  obtain ⟨-, -, -, D, -, hD1⟩ := hcs
  have hset : C.toChain.cuspFront i =
      (fun p => ((D p : C.toChain.cuspCore i) : W.Carrier)) '' {p | (p.2 : ℝ) = 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := D.surjective ⟨x, hfc hx⟩
      have hp' : ((D p : C.toChain.cuspCore i) : W.Carrier) = x := congrArg Subtype.val hp
      exact ⟨p, (hD1 p).mp (by rw [hp']; exact hx), hp'⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hD1 p).mpr hp
  rw [hset]
  have hP : IsConnected {p : Torus × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1} := by
    have : {p : Torus × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1} =
        (univ : Set Torus) ×ˢ {(⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)} := by
      ext ⟨t, q⟩
      constructor
      · intro h
        exact ⟨mem_univ t, Subtype.ext h⟩
      · rintro ⟨-, hq⟩
        exact congrArg Subtype.val hq
    rw [this]
    exact isConnected_univ.prod isConnected_singleton
  exact hP.image _ (continuous_subtype_val.comp D.continuous).continuousOn

theorem isPreconnected_cuspFront {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    IsPreconnected (C.toChain.cuspFront i) :=
  (C.isConnected_cuspFront hrd hrd4 hrdc hprem hθ i).isPreconnected

theorem cuspFront_split {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    {Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (hK : BoundarySlimCut Bs Kset) (i : Fin S.boundaryCollar.cusp.count)
    (hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅) :
    ∃ Q : Set W.Carrier, IsClosed Q ∧ Disjoint (C.toChain.cuspFront i) Q ∧
      Bs.slimPieceOf Kset ⊆ Q ∧
      C.toChain.cuspFront i ⊆ frontier (Bs.M₂Of Kset) ∧
      frontier (Bs.M₂Of Kset) ⊆ C.toChain.cuspFront i ∪ Q := by
  have hF4c := C.frontier_M₁_eq_iUnion_sum Z hrd hrd4 hrdc hprem hθ
  obtain ⟨hcl, hdisj⟩ := C.faceFront_closed_disjoint Z.toBoundaryZeroDefining hrd hrd4
    hrdc hprem hθ
  have hSc : IsClosed (Bs.slimPieceOf Kset) :=
    Z.isClosed_slimPieceOf hK.isCompact hK.subset_base
  have hHc : IsClosed (C.toChain.cuspFront i) := hcl (Sum.inr i)
  have hQ1c : IsClosed (⋃ t : {t : S.ZeroIdx ⊕ Fin S.boundaryCollar.cusp.count // t ≠ Sum.inr i},
      Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t.1) :=
    isClosed_iUnion_of_finite fun t => hcl t.1
  have hHQ1 : Disjoint (C.toChain.cuspFront i)
      (⋃ t : {t : S.ZeroIdx ⊕ Fin S.boundaryCollar.cusp.count // t ≠ Sum.inr i},
        Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t.1) :=
    Set.disjoint_iUnion_right.mpr fun t => hdisj (Ne.symm t.2)
  have hHS : Disjoint (C.toChain.cuspFront i) (Bs.slimPieceOf Kset) :=
    Set.disjoint_left.mpr fun x hx hxS => by
      have : x ∈ C.toChain.cuspFront i ∩ Bs.source 2 := ⟨hx, hxS.1⟩
      rw [hi] at this
      exact this
  have hHf : C.toChain.cuspFront i ⊆ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := fun x hx =>
    hF4c ▸ mem_iUnion.mpr ⟨Sum.inr i, hx⟩
  obtain ⟨-, hG3, -⟩ := slimCut_faces Z hK
  refine ⟨(⋃ t : {t : S.ZeroIdx ⊕ Fin S.boundaryCollar.cusp.count // t ≠ Sum.inr i},
      Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t.1) ∪
      Bs.slimPieceOf Kset, hQ1c.union hSc, hHQ1.union_right hHS, subset_union_right, ?_, ?_⟩
  · intro x hx
    rw [hG3]
    exact Or.inl ⟨hHf hx, fun hxS => Set.disjoint_left.mp hHS hx hxS⟩
  · intro x hx
    rw [hG3] at hx
    rcases hx with ⟨hx1, -⟩ | ⟨hx2, -⟩
    · obtain ⟨t, ht⟩ := mem_iUnion.mp (hF4c ▸ hx1)
      by_cases hti : t = Sum.inr i
      · subst hti
        exact Or.inl ht
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨t, hti⟩, ht⟩))
    · exact Or.inr (Or.inr (hSc.frontier_subset hx2))

theorem cuspFront_component_frontier_M₂ {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    {Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (hK : BoundarySlimCut Bs Kset) (i : Fin S.boundaryCollar.cusp.count)
    (hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) :
    C.toChain.cuspFront i ⊆ frontier (Bs.M₂Of Kset) ∧
      Disjoint (C.toChain.cuspFront i) (Bs.slimPieceOf Kset) ∧
      C.toChain.cuspFront i = connectedComponentIn (frontier (Bs.M₂Of Kset)) p := by
  obtain ⟨Q, hQc, hHQ, hSQ, hHF, hF⟩ := C.cuspFront_split Z hrd hrd4 hrdc hprem hθ hK i hi
  obtain ⟨hcl, -⟩ := C.faceFront_closed_disjoint Z.toBoundaryZeroDefining hrd hrd4 hrdc
    hprem hθ
  exact ⟨hHF, hHQ.mono_right hSQ, eq_connectedComponentIn_of_closed_split (hcl (Sum.inr i)) hQc
    hHQ (C.isPreconnected_cuspFront hrd hrd4 hrdc hprem hθ i) hHF hF hp⟩

theorem cuspFront_component_frontier_remainder {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hPe : IsClosed Kc.edgePiece)
    (i : Fin S.boundaryCollar.cusp.count) (hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅)
    (hdisk : Disjoint (C.toChain.cuspFront i) Kc.edgePiece) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) :
    p ∈ Kc.remainder ∧ C.toChain.cuspFront i = connectedComponentIn (frontier Kc.remainder) p ∧
      Disjoint (C.toChain.cuspFront i) Kc.edgePiece := by
  obtain ⟨Q, hQc, hHQ, hSQ, hHF, hF⟩ := C.cuspFront_split Z hrd hrd4 hrdc hprem hθ
    Kc.slimCut i hi
  obtain ⟨hcl, -⟩ := C.faceFront_closed_disjoint Z.toBoundaryZeroDefining hrd hrd4 hrdc
    hprem hθ
  have hM₂c : IsClosed Kc.M₂ := isClosed_sdiff_relInterior C.toChain.isClosed_M₁ Kc.piece
  have hRc : IsClosed Kc.remainder := isClosed_sdiff_relInterior hM₂c Kc.edgePiece
  have hHM : C.toChain.cuspFront i ⊆ Kc.M₂ := fun x hx => hM₂c.frontier_subset (hHF hx)
  have hHR : C.toChain.cuspFront i ⊆ Kc.remainder := fun x hx =>
    ⟨hHM hx, fun hxr => Set.disjoint_left.mp hdisk hx (relInterior_subset hxr)⟩
  have hHFR : C.toChain.cuspFront i ⊆ frontier Kc.remainder := fun x hx =>
    ⟨subset_closure (hHR hx), fun hxi => (hHF hx).2 (interior_mono sdiff_subset hxi)⟩
  have hFR : frontier Kc.remainder ⊆ C.toChain.cuspFront i ∪ (Q ∪ Kc.edgePiece) := by
    intro x hx
    rcases frontier_remainder_subset hM₂c hPe hx with hx1 | hx2
    · rcases hF hx1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hx2)
  exact ⟨hHR hp, eq_connectedComponentIn_of_closed_split (hcl (Sum.inr i)) (hQc.union hPe)
    (hHQ.union_right hdisk) (C.isPreconnected_cuspFront hrd hrd4 hrdc hprem hθ i) hHFR hFR hp,
    hdisk⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

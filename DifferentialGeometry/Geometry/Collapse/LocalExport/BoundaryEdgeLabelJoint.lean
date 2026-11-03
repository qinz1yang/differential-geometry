module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeLabelFun
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeSlimCover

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

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem interior_iUnion_eq_of_disjoint {X : Type*} [TopologicalSpace X] {ι : Type*}
    [Finite ι] (P : ι → Set X) (hcl : ∀ i, IsClosed (P i)) (hd : Pairwise (Disjoint on P)) :
    interior (⋃ i, P i) = ⋃ i, interior (P i) := by
  refine Set.Subset.antisymm (fun x hx => ?_)
    (iUnion_subset fun i => interior_mono (subset_iUnion P i))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (interior_subset hx)
  refine mem_iUnion.mpr ⟨j, ?_⟩
  by_contra hnot
  exact Set.disjoint_left.mp (disjoint_iUnion_frontier_interior P hcl hd)
    (mem_iUnion.mpr ⟨j, subset_closure hj, hnot⟩) hx

namespace BoundaryStageChainWithBounds

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem mem_source_two_of_arc {Bs : Bases C.toChain}
    (Kc : CompactSlimChoice Bs) {p : W.Carrier} {j : Fin Kc.arcCount} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : C.toChain.stageMap 2 p = Kc.arc j t) : p ∈ Bs.source 2 := by
  rw [Bs.slim_source_eq]
  change C.toChain.stageMap 2 p ∈ Bs.base 2
  rw [h]
  exact Kc.arc_subset_base j ⟨t, ht, rfl⟩

theorem mem_source_two_of_mem_relInterior {Bs : Bases C.toChain}
    (Kc : CompactSlimChoice Bs) {p : W.Carrier}
    (hrel : p ∈ relInterior C.toChain.zeroDomainCuspCoreInteriorComplement Kc.piece) : p ∈ Bs.source 2 := by
  obtain ⟨hpM, U, -, hpU, hUS⟩ := mem_relInterior_iff.mp hrel
  exact (hUS ⟨hpU, hpM⟩).1

theorem not_mem_M₂_of_arc_interior {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    {p : W.Carrier} {j : Fin Kc.arcCount} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Kc.M₂)
    (h : C.toChain.stageMap 2 p = Kc.arc j t) : False :=
  hp.2 (C.mem_relInterior_of_arc_interior WF Kc j ht
    (C.mem_source_two_of_arc Kc ⟨ht.1.le, ht.2.le⟩ h) hp.1 h)

theorem not_mem_labelRemoved_of_mem_M₂ {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    {p : W.Carrier} (hp : p ∈ Kc.M₂) (ℓ : Kc.EdgeFaceLabel) :
    p ∉ C.labelRemoved Kc ℓ := by
  rcases ℓ with k | i | je
  · intro hmem
    exact hp.1 (interior_mono
      ((subset_iUnion (fun k => C.toChain.actualZeroDomain k) k).trans subset_union_left)
      hmem)
  · intro hmem
    exact hp.1 (interior_mono
      ((show C.toChain.cuspCore i ⊆ C.toChain.cuspCores from subset_iUnion _ i).trans
        subset_union_right) hmem)
  · rintro ⟨t, ht, hpt⟩
    exact C.not_mem_M₂_of_arc_interior WF Kc (Ioo_label_subset je.2 ht) hp hpt.symm

theorem interior_zeroCusp_eq {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    interior ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) =
      (⋃ k, interior (C.toChain.actualZeroDomain k)) ∪
        ⋃ i, interior (C.toChain.cuspCore i) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  have hA : (⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores =
      ⋃ t, Sum.elim C.toChain.actualZeroDomain C.toChain.cuspCore t := by
    rw [iUnion_sum]
    rfl
  have hB : (⋃ k, interior (C.toChain.actualZeroDomain k)) ∪
      ⋃ i, interior (C.toChain.cuspCore i) =
      ⋃ t, interior (Sum.elim C.toChain.actualZeroDomain C.toChain.cuspCore t) := by
    rw [iUnion_sum]
    rfl
  rw [hA, hB]
  refine interior_iUnion_eq_of_disjoint _ ?_ ?_
  · rintro (k | i)
    · exact (C.isCompact_actualZeroDomain k).isClosed
    · exact (hcomp i).compact_core.isClosed
  · rintro (k | i) (k' | i') hne
    · exact C.actualZeroDomain_pairwise_disjoint fun h => hne (congrArg Sum.inl h)
    · exact (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i' k).symm
    · exact C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i k'
    · exact hspec.pairwise_disjoint i i' fun h => hne (congrArg Sum.inr h)

theorem exists_labelRemoved_of_not_mem_M₂ {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) {p : W.Carrier} (hp : p ∉ Kc.M₂) :
    ∃ ℓ : Kc.EdgeFaceLabel, p ∈ C.labelRemoved Kc ℓ := by
  by_cases hM : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement
  · have hrel : p ∈ relInterior C.toChain.zeroDomainCuspCoreInteriorComplement Kc.piece := by
      by_contra h
      exact hp ⟨hM, h⟩
    obtain ⟨j, t, ht, hpt⟩ := C.exists_arc_interior_of_mem_relInterior WF Kc
      (C.mem_source_two_of_mem_relInterior Kc hrel) hM hrel
    obtain ⟨e, he⟩ := Ioo_zero_one_subset_labels ht
    exact ⟨Sum.inr (Sum.inr (j, e)), t, he, hpt.symm⟩
  · have hint : p ∈ interior ((⋃ k, C.toChain.actualZeroDomain k) ∪
        C.toChain.cuspCores) := by
      by_contra h
      exact hM h
    rw [C.interior_zeroCusp_eq hrd hrd4 hrdc hprem hθ] at hint
    rcases hint with hz | hc
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact ⟨Sum.inl k, hk⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hc
      exact ⟨Sum.inr (Sum.inl i), hi⟩

theorem mem_edgeFaceSet_of_mem_labelZero {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    {p : W.Carrier} (hpM : p ∈ Kc.M₂) (ℓ : Kc.EdgeFaceLabel)
    (hp : p ∈ C.labelZero Kc ℓ) : p ∈ Kc.edgeFaceSet ℓ := by
  rcases ℓ with k | i | ⟨j, e⟩
  · exact hp
  · exact hp
  · have h13 : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h23 : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    cases e
    · rcases hp with h | h
      · exact ⟨C.mem_source_two_of_arc Kc (t := 0) ⟨le_rfl, zero_le_one⟩ h, by
          simpa [CompactSlimChoice.arcEnd, slimLabelLo] using h⟩
      · exact (C.not_mem_M₂_of_arc_interior WF Kc h23 hpM (by
          simpa [slimLabelHi] using h)).elim
    · rcases hp with h | h
      · exact (C.not_mem_M₂_of_arc_interior WF Kc h13 hpM (by
          simpa [slimLabelLo] using h)).elim
      · exact ⟨C.mem_source_two_of_arc Kc (t := 1) ⟨zero_le_one, le_rfl⟩ h, by
          simpa [CompactSlimChoice.arcEnd, slimLabelHi] using h⟩

theorem mem_labelZero_of_mem_edgeFaceSet {Bs : Bases C.toChain}
    (Kc : CompactSlimChoice Bs) {p : W.Carrier} (ℓ : Kc.EdgeFaceLabel)
    (hp : p ∈ Kc.edgeFaceSet ℓ) : p ∈ C.labelZero Kc ℓ := by
  rcases ℓ with k | i | ⟨j, e⟩
  · exact hp
  · exact hp
  · have h : C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd e) :=
      hp.2
    cases e
    · exact Or.inl (by simpa [CompactSlimChoice.arcEnd, slimLabelLo] using h)
    · exact Or.inr (by simpa [CompactSlimChoice.arcEnd, slimLabelHi] using h)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

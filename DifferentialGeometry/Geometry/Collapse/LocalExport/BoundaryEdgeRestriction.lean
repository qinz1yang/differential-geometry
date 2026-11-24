module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFibreSat
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeLabelFun
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeSlimPoint
public import DifferentialGeometry.Topology.Connected.InteriorUnion

@[expose] public section

section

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

attribute [local instance] interiorCharted interiorManifold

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

theorem exists_open_avoid_other_arcs {Bs : Bases C.toChain}
    (Kc : CompactSlimChoice Bs) (j : Fin Kc.arcCount) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ N : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen N ∧
      Kc.arc j t ∈ N ∧ ∀ k, k ≠ j → Disjoint N (Kc.arc k '' Icc 0 1) := by
  have hcomp : IsCompact (⋃ k : {k : Fin Kc.arcCount // k ≠ j}, Kc.arc k.1 '' Icc 0 1) :=
    isCompact_iUnion fun k => isCompact_Icc.image_of_continuousOn (Kc.arc_smooth k.1).continuousOn
  refine ⟨(⋃ k : {k : Fin Kc.arcCount // k ≠ j}, Kc.arc k.1 '' Icc 0 1)ᶜ,
    hcomp.isClosed.isOpen_compl, ?_, ?_⟩
  · intro hmem
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
    obtain ⟨t', ht', htt⟩ := hk
    exact Set.disjoint_left.mp (Kc.arc_disjoint (Ne.symm k.2)) ⟨t, ht, rfl⟩ ⟨t', ht', htt⟩
  · intro k hk
    refine Set.disjoint_left.mpr fun z hz hzk => hz (mem_iUnion.mpr ⟨⟨k, hk⟩, hzk⟩)

theorem mem_relInterior_of_arc_interior {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    (j : Fin Kc.arcCount) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {p : W.Carrier}
    (hpX : p ∈ Bs.source 2) (hpM : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement)
    (hpt : C.toChain.stageMap 2 p = Kc.arc j t) :
    p ∈ relInterior C.toChain.zeroDomainCuspCoreInteriorComplement Kc.piece := by
  obtain ⟨ℓ, V, δ, hV, hy, hδ, -, -, hcls, -, -⟩ := C.slim_point_datum WF Kc j
    (t₀ := t) ⟨ht.1.le, ht.2.le⟩ (δ₀ := 1) one_pos
  have hf₃ : Continuous (C.toChain.stageMap 2) := (C.contMDiff_stageMap 2).continuous
  have hU : IsOpen (Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' V) :=
    (Bs.isOpen_source 2 (by decide)).inter (hV.preimage hf₃)
  have harc : ∀ z ∈ Bs.base 2 ∩ V, z ∈ Kc.arc j '' Icc 0 1 := by
    intro z hz
    rcases hcls z hz with h | ⟨t', ht', -, -, hzt, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, h.symm⟩
    · exact ⟨t', ht', hzt.symm⟩
    · exfalso
      linarith [ht.1]
    · exfalso
      linarith [ht.2]
  refine mem_relInterior_iff.mpr ⟨hpM, _, hU, ⟨hpX, by rw [mem_preimage, hpt]; exact hy⟩, ?_⟩
  rintro r ⟨⟨hrX, hrV⟩, hrM⟩
  have hrB : C.toChain.stageMap 2 r ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hrX
  have hK : C.toChain.stageMap 2 r ∈ Kc.K₃ := mem_iUnion.mpr ⟨j, harc _ ⟨hrB, hrV⟩⟩
  exact ⟨hrX, hK, ⟨r, ⟨hrM, hrX⟩, rfl⟩⟩

theorem not_arcEnd_of_mem_relInterior {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    {p : W.Carrier} (hpX : p ∈ Bs.source 2) (hpM : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement)
    (hrel : p ∈ relInterior C.toChain.zeroDomainCuspCoreInteriorComplement Kc.piece) (j : Fin Kc.arcCount) {e : ℝ}
    (he : e = 0 ∨ e = 1) : C.toChain.stageMap 2 p ≠ Kc.arc j e := by
  intro heq
  have he1 : e ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨N', hN', hyN', hN'K⟩ : ∃ N' : Set (BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)), IsOpen N' ∧ C.toChain.stageMap 2 p ∈ N' ∧
      ∀ z ∈ N' ∩ Bs.base 2, z ∈ Kc.K₃ := by
    by_cases hfr : p ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement
    · have hmem := Kc.faces_subset ⟨p, ⟨hfr, hpX⟩, rfl⟩
      obtain ⟨-, N', hN', hyN', hsub⟩ := mem_relInterior_iff.mp hmem
      exact ⟨N', hN', hyN', fun z hz => hsub hz⟩
    · obtain ⟨-, U, hU, hpU, hUS⟩ := mem_relInterior_iff.mp hrel
      have hint : p ∈ interior C.toChain.zeroDomainCuspCoreInteriorComplement := by
        rw [← self_sdiff_frontier]
        exact ⟨hpM, hfr⟩
      obtain ⟨V, hV, hpV, hVimg⟩ := C.exists_open_nbhd_image_slim WF
        (hU.inter isOpen_interior) hpX ⟨hpU, hint⟩
      refine ⟨V, hV, hpV, fun z hz => ?_⟩
      obtain ⟨r, ⟨hrX, hrU⟩, rfl⟩ := hVimg ⟨hz.1, hz.2⟩
      exact (hUS ⟨hrU.1, interior_subset hrU.2⟩).2.1
  obtain ⟨ℓ, V₀, δ, -, -, -, -, -, -, hend, -⟩ := C.slim_point_datum WF Kc j
    (t₀ := e) he1 (δ₀ := 1) one_pos
  obtain ⟨N'', hN'', hyN'', hdisj''⟩ := C.exists_open_avoid_other_arcs Kc j he1
  obtain ⟨z, ⟨hzB, hzN⟩, hzoff⟩ := hend he (N' ∩ N'') (hN'.inter hN'')
    ⟨by rw [← heq]; exact hyN', hyN''⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hN'K z ⟨hzN.1, hzB⟩)
  by_cases hkj : k = j
  · subst hkj
    exact hzoff hk
  · exact Set.disjoint_left.mp (hdisj'' k hkj) hzN.2 hk

theorem exists_arc_interior_of_mem_relInterior {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    {p : W.Carrier} (hpX : p ∈ Bs.source 2) (hpM : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement)
    (hrel : p ∈ relInterior C.toChain.zeroDomainCuspCoreInteriorComplement Kc.piece) :
    ∃ j : Fin Kc.arcCount, ∃ t ∈ Ioo (0 : ℝ) 1, C.toChain.stageMap 2 p = Kc.arc j t := by
  obtain ⟨-, U, hU, hpU, hUS⟩ := mem_relInterior_iff.mp hrel
  have hS : p ∈ Kc.piece := hUS ⟨hpU, hpM⟩
  have hK : C.toChain.stageMap 2 p ∈ ⋃ k, Kc.arc k '' Icc 0 1 := hS.2.1
  obtain ⟨j, hj⟩ := mem_iUnion.mp hK
  obtain ⟨t, ht, hpt⟩ := hj
  have hpt' : C.toChain.stageMap 2 p = Kc.arc j t := hpt.symm
  have hne : ∀ e : ℝ, (e = 0 ∨ e = 1) → e = t → False := by
    intro e he het
    subst het
    exact C.not_arcEnd_of_mem_relInterior WF Kc hpX hpM hrel j he hpt'
  exact ⟨j, t, ⟨lt_of_le_of_ne ht.1 fun h0 => hne 0 (Or.inl rfl) h0,
    lt_of_le_of_ne ht.2 fun h1 => hne 1 (Or.inr rfl) h1.symm⟩, hpt'⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end
end

section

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

attribute [local instance] interiorCharted interiorManifold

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
  refine DifferentialGeometry.Topology.interior_iUnion_of_disjoint_closed ?_ ?_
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
end
end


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

attribute [local instance] interiorCharted interiorManifold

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

theorem exists_boundaryRelativeEdgeRestriction {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) :
    ∃ er : RelativeEdgeRestriction Kc, ∀ ℓ, ∀ y ∈ Bs.base 1, er.faceFun ℓ y = 0 →
      ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
        y ∈ O ∧ ContDiffOn ℝ ∞ (er.faceFun ℓ) O := by
  classical
  choose h hcont hsgn hG hsm using
    fun ℓ : Kc.EdgeFaceLabel => C.exists_labelFun WF Z hrd hrd4 hrdc hprem hθ Kc ℓ
  have hf₂ : Continuous (C.toChain.stageMap 1) := (C.contMDiff_stageMap 1).continuous
  have himg : ∀ p ∈ Bs.source 1, C.toChain.stageMap 1 p ∈ Bs.base 1 := fun p hp =>
    Bs.image_eq 1 ▸ mem_image_of_mem _ hp
  have hnonneg : ∀ p ∈ Kc.M₂ ∩ Bs.source 1, ∀ ℓ, 0 ≤ h ℓ (C.toChain.stageMap 1 p) :=
    fun p hp ℓ => not_lt.mp fun hneg =>
      C.not_mem_labelRemoved_of_mem_M₂ WF Kc hp.1 ℓ ((hsgn ℓ p hp.2).1.mp hneg)
  have hlabel : ∀ ℓ, ∀ p ∈ Kc.M₂ ∩ Bs.source 1, h ℓ (C.toChain.stageMap 1 p) = 0 →
      p ∈ Kc.edgeFaceSet ℓ := fun ℓ p hp h0 =>
    C.mem_edgeFaceSet_of_mem_labelZero WF Kc hp.1 ℓ ((hsgn ℓ p hp.2).2.1.mp h0)
  have hbase : C.toChain.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1) =
      {y ∈ Bs.base 1 | ∀ ℓ, 0 ≤ h ℓ y} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨himg p hp.2, hnonneg p hp⟩
    · rintro ⟨hy, hnn⟩
      obtain ⟨p, hpX, rfl⟩ : y ∈ C.toChain.stageMap 1 '' Bs.source 1 := (Bs.image_eq 1).symm ▸ hy
      refine ⟨p, ⟨?_, hpX⟩, rfl⟩
      by_contra hpM
      obtain ⟨ℓ, hℓ⟩ := C.exists_labelRemoved_of_not_mem_M₂ WF hrd hrd4 hrdc hprem hθ Kc hpM
      exact absurd ((hsgn ℓ p hpX).1.mpr hℓ) (not_lt.mpr (hnn ℓ))
  have hM₂c : IsClosed Kc.M₂ := isClosed_sdiff_relInterior C.toChain.isClosed_M₁ Kc.piece
  refine ⟨{ faceFun := h
            saturated := C.edgePiece_saturated WF Z hrd hrd4 hrdc hprem hθ Kc
            base_eq := hbase
            face_continuousOn := fun ℓ => (hcont ℓ).comp hf₂.continuousOn himg
            face_smooth := fun ℓ p hp h0 => (hsm ℓ p hp h0).1
            regular := fun ℓ p hp h0 => (hsm ℓ p hp h0).2.1
            transverse := fun ℓ p hp h0 hT => (hsm ℓ p hp h0).2.2 hT
            face_label := hlabel
            face_complete := ?_
            local_single := ?_ }, hG⟩
  · intro p hp
    have hpM : p ∈ Kc.M₂ := hM₂c.frontier_subset hp.1
    obtain ⟨ℓ, hℓ⟩ := C.exists_label_of_mem_frontier_M₂ WF Z hrd hrd4 hrdc hprem hθ Kc hp.1 hpM
    exact ⟨ℓ, (hsgn ℓ p hp.2).2.1.mpr (C.mem_labelZero_of_mem_edgeFaceSet Kc ℓ hℓ)⟩
  · rintro y ⟨p, hp, rfl⟩ ℓ hyℓ
    have hpℓ : p ∈ Kc.edgeFaceSet ℓ := hlabel ℓ p hp hyℓ
    have hpos : ∀ ℓ', ℓ' ≠ ℓ → 0 < h ℓ' (C.toChain.stageMap 1 p) := by
      intro ℓ' hne
      rcases (hnonneg p hp ℓ').lt_or_eq with hlt | h0
      · exact hlt
      · exact (Set.disjoint_left.mp
          (C.edgeFaceSet_disjoint_inter_M₂ Z hrd hrd4 hrdc hprem hθ Kc ℓ ℓ' (Ne.symm hne))
          ⟨hpℓ, hp.1⟩ ⟨hlabel ℓ' p hp h0.symm, hp.1⟩).elim
    have hev : ∀ᶠ y' in 𝓝[Bs.base 1] (C.toChain.stageMap 1 p),
        ∀ ℓ', ℓ' ≠ ℓ → 0 < h ℓ' y' := by
      rw [Filter.eventually_all]
      intro ℓ'
      by_cases hne : ℓ' = ℓ
      · exact Filter.Eventually.of_forall fun _ hne' => absurd hne hne'
      · have hcw : ContinuousWithinAt (h ℓ') (Bs.base 1) (C.toChain.stageMap 1 p) :=
          (hcont ℓ') _ (himg p hp.2)
        exact (hcw.eventually (lt_mem_nhds (hpos ℓ' hne))).mono fun y' hy' _ => hy'
    obtain ⟨O, hO, hyO, hsub⟩ := mem_nhdsWithin.mp hev
    exact ⟨O, hO, hyO, fun ℓ' hne y' hy' => hsub hy' ℓ' hne⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

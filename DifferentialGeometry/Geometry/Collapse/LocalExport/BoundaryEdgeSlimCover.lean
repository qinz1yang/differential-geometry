module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFibreSat
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeSlimPoint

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
  have hf₃ : Continuous (C.toChain.stageMap 2) := (C.stageMap_contMDiff 2).continuous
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

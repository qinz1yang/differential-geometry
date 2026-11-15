module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Topology.Ehresmann.SlimEndSide
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacePartitionSupport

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

attribute [local instance] interiorCharted interiorManifold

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

theorem exists_slimEnd_side {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    (j : Fin Kc.arcCount) (e : Bool) :
    ∃ χ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ χ ∧
      χ (Kc.arc j (CompactSlimChoice.arcEnd e)) = 0 ∧
      ∃ N : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen N ∧
        Kc.arc j (CompactSlimChoice.arcEnd e) ∈ N ∧
        (∀ b ∈ Bs.base 2 ∩ N, (b ∈ Kc.K₃ ↔ 0 ≤ χ b)) ∧
        (∀ b ∈ Bs.base 2 ∩ N, χ b = 0 → b = Kc.arc j (CompactSlimChoice.arcEnd e)) ∧
        (∀ p ∈ Bs.source 2,
          C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd e) →
          ∀ V ∈ 𝓝 p, ∃ q ∈ V, q ∈ Bs.source 2 ∧ C.toChain.stageMap 2 q ∈ N ∧
            χ (C.toChain.stageMap 2 q) < 0) ∧
        ∀ p ∈ Bs.source 2,
          C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd e) →
          mfderiv W.model 𝓘(ℝ, ℝ) (fun q => χ (C.toChain.stageMap 2 q)) p ≠ 0 := by
  set a := Kc.arc j (CompactSlimChoice.arcEnd e) with hadef
  set τ : ℝ → ℝ := fun t => if e then 1 - t else t with hτdef
  have hτc : Continuous τ := by
    cases e
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have hτI : MapsTo τ (Icc 0 1) (Icc 0 1) := fun t ht => by
    cases e
    · exact ht
    · exact ⟨by simp only [hτdef, ↓reduceIte]; linarith [ht.2], by
        simp only [hτdef, ↓reduceIte]; linarith [ht.1]⟩
  have hτi : InjOn τ (Icc 0 1) := fun t _ t' _ h => by
    cases e
    · exact h
    · simp only [hτdef, ↓reduceIte] at h
      linarith
  have hτimg : τ '' Icc 0 1 = Icc 0 1 := by
    apply Subset.antisymm (image_subset_iff.mpr hτI)
    intro t ht
    cases e
    · exact ⟨t, ht, rfl⟩
    · refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp only [hτdef, ↓reduceIte]
      ring
  set γ : ℝ → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
    fun t => Kc.arc j (τ t) with hγdef
  have hγc : ContinuousOn γ (Icc 0 1) := (Kc.arc_smooth j).continuousOn.comp hτc.continuousOn hτI
  have hγi : InjOn γ (Icc 0 1) := fun t ht t' ht' h =>
    hτi ht ht' (Kc.arc_injOn j (hτI ht) (hτI ht') h)
  have hγimg : γ '' Icc 0 1 = Kc.arc j '' Icc 0 1 := by
    rw [show γ = Kc.arc j ∘ τ from rfl, image_comp, hτimg]
  have hγB : γ '' Icc 0 1 ⊆ Bs.base 2 := hγimg ▸ Kc.arc_subset_base j
  have hγ0 : γ 0 = a := by
    simp only [hγdef, hτdef, hadef, CompactSlimChoice.arcEnd]
    cases e <;> simp
  have hcl : ∀ k : {k : Fin Kc.arcCount // k ≠ j}, IsClosed (Kc.arc k.1 '' Icc 0 1) := fun k =>
    (isCompact_Icc.image_of_continuousOn (Kc.arc_smooth k.1).continuousOn).isClosed
  set N₀ := (⋃ k : {k : Fin Kc.arcCount // k ≠ j}, Kc.arc k.1 '' Icc 0 1)ᶜ with hN₀def
  have hN₀ : IsOpen N₀ := (isClosed_iUnion_of_finite hcl).isOpen_compl
  have hend : CompactSlimChoice.arcEnd e ∈ Icc (0 : ℝ) 1 := by
    cases e <;> simp [CompactSlimChoice.arcEnd]
  have haN₀ : a ∈ N₀ := by
    rw [hN₀def, mem_compl_iff, mem_iUnion]
    rintro ⟨k, hk⟩
    exact Set.disjoint_left.mp (Kc.arc_disjoint (Ne.symm k.2)) ⟨_, hend, rfl⟩ hk
  have hK : Kc.K₃ ∩ N₀ = γ '' Icc 0 1 ∩ N₀ := by
    rw [hγimg]
    ext b
    constructor
    · rintro ⟨hbK, hbN⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hbK
      by_cases hkj : k = j
      · exact ⟨hkj ▸ hk, hbN⟩
      · exact absurd (mem_iUnion.mpr ⟨⟨k, hkj⟩, hk⟩) hbN
    · rintro ⟨hb, hbN⟩
      exact ⟨mem_iUnion.mpr ⟨j, hb⟩, hbN⟩
  have haB : a ∈ Bs.base 2 := Kc.arc_subset_base j ⟨_, hend, rfl⟩
  have hfd : ∀ p, MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (C.toChain.stageMap 2) p :=
    fun p => (C.contMDiff_stageMap 2 p).mdifferentiableAt (by simp)
  rcases WF.slim_chart a haB with h | h
  · obtain ⟨σ, φ, O, h0, hσs, hσe, hσd, hO, hrσ, hφ, hr, hf⟩ := h
    obtain ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, hreg⟩ := slimEnd_side_of_chart h0 hσs hσe
      hσd hO hrσ hφ hr hf hγc hγi hγB hγ0 hN₀ haN₀ hK
    exact ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, fun p hp hpa => hreg p hp hpa (hfd p)⟩
  · obtain ⟨σ, φ, O, h0, hσs, hσe, hσd, hO, hrσ, hφ, hr, hf⟩ := h
    obtain ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, hreg⟩ := slimEnd_side_of_chart h0 hσs hσe
      hσd hO hrσ hφ hr hf hγc hγi hγB hγ0 hN₀ haN₀ hK
    exact ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, fun p hp hpa => hreg p hp hpa (hfd p)⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

namespace BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F} {D : AugmentedData P M Bscale F Φ}
  {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)

namespace SlimSide

theorem exists_slimEnd_side
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    (j : Fin Kc.arcCount) (e : Bool) :
    ∃ χ : BoundaryAmbient BI (Fin P.cusp.count) → ℝ, ContDiff ℝ ∞ χ ∧
      χ (Kc.arc j (CompactSlimChoice.arcEnd e)) = 0 ∧
      ∃ N : Set (BoundaryAmbient BI (Fin P.cusp.count)), IsOpen N ∧
        Kc.arc j (CompactSlimChoice.arcEnd e) ∈ N ∧
        (∀ b ∈ Bs.base 2 ∩ N, (b ∈ Kc.K₃ ↔ 0 ≤ χ b)) ∧
        (∀ b ∈ Bs.base 2 ∩ N, χ b = 0 → b = Kc.arc j (CompactSlimChoice.arcEnd e)) ∧
        (∀ p ∈ Bs.source 2,
          C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd e) →
          ∀ V ∈ 𝓝 p, ∃ q ∈ V, q ∈ Bs.source 2 ∧ C.toChain.stageMap 2 q ∈ N ∧
            χ (C.toChain.stageMap 2 q) < 0) ∧
        ∀ p ∈ Bs.source 2,
          C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd e) →
          mfderiv W.model 𝓘(ℝ, ℝ) (fun q => χ (C.toChain.stageMap 2 q)) p ≠ 0  := by
  set a := Kc.arc j (CompactSlimChoice.arcEnd e) with hadef
  set τ : ℝ → ℝ := fun t => if e then 1 - t else t with hτdef
  have hτc : Continuous τ := by
    cases e
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have hτI : MapsTo τ (Icc 0 1) (Icc 0 1) := fun t ht => by
    cases e
    · exact ht
    · exact ⟨by simp only [hτdef, ↓reduceIte]; linarith [ht.2], by
        simp only [hτdef, ↓reduceIte]; linarith [ht.1]⟩
  have hτi : InjOn τ (Icc 0 1) := fun t _ t' _ h => by
    cases e
    · exact h
    · simp only [hτdef, ↓reduceIte] at h
      linarith
  have hτimg : τ '' Icc 0 1 = Icc 0 1 := by
    apply Subset.antisymm (image_subset_iff.mpr hτI)
    intro t ht
    cases e
    · exact ⟨t, ht, rfl⟩
    · refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp only [hτdef, ↓reduceIte]
      ring
  set γ : ℝ → BoundaryAmbient BI (Fin P.cusp.count) :=
    fun t => Kc.arc j (τ t) with hγdef
  have hγc : ContinuousOn γ (Icc 0 1) := (Kc.arc_smooth j).continuousOn.comp hτc.continuousOn hτI
  have hγi : InjOn γ (Icc 0 1) := fun t ht t' ht' h =>
    hτi ht ht' (Kc.arc_injOn j (hτI ht) (hτI ht') h)
  have hγimg : γ '' Icc 0 1 = Kc.arc j '' Icc 0 1 := by
    rw [show γ = Kc.arc j ∘ τ from rfl, image_comp, hτimg]
  have hγB : γ '' Icc 0 1 ⊆ Bs.base 2 := hγimg ▸ Kc.arc_subset_base j
  have hγ0 : γ 0 = a := by
    simp only [hγdef, hτdef, hadef, CompactSlimChoice.arcEnd]
    cases e <;> simp
  have hcl : ∀ k : {k : Fin Kc.arcCount // k ≠ j}, IsClosed (Kc.arc k.1 '' Icc 0 1) := fun k =>
    (isCompact_Icc.image_of_continuousOn (Kc.arc_smooth k.1).continuousOn).isClosed
  set N₀ := (⋃ k : {k : Fin Kc.arcCount // k ≠ j}, Kc.arc k.1 '' Icc 0 1)ᶜ with hN₀def
  have hN₀ : IsOpen N₀ := (isClosed_iUnion_of_finite hcl).isOpen_compl
  have hend : CompactSlimChoice.arcEnd e ∈ Icc (0 : ℝ) 1 := by
    cases e <;> simp [CompactSlimChoice.arcEnd]
  have haN₀ : a ∈ N₀ := by
    rw [hN₀def, mem_compl_iff, mem_iUnion]
    rintro ⟨k, hk⟩
    exact Set.disjoint_left.mp (Kc.arc_disjoint (Ne.symm k.2)) ⟨_, hend, rfl⟩ hk
  have hK : Kc.K₃ ∩ N₀ = γ '' Icc 0 1 ∩ N₀ := by
    rw [hγimg]
    ext b
    constructor
    · rintro ⟨hbK, hbN⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hbK
      by_cases hkj : k = j
      · exact ⟨hkj ▸ hk, hbN⟩
      · exact absurd (mem_iUnion.mpr ⟨⟨k, hkj⟩, hk⟩) hbN
    · rintro ⟨hb, hbN⟩
      exact ⟨mem_iUnion.mpr ⟨j, hb⟩, hbN⟩
  have haB : a ∈ Bs.base 2 := Kc.arc_subset_base j ⟨_, hend, rfl⟩
  have hfd : ∀ p, MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient BI (Fin P.cusp.count)) (C.toChain.stageMap 2) p :=
    fun p => (BoundaryStageChainWithBounds.contMDiff_stageMap C hmap hcore htr hztm 2 p).mdifferentiableAt (by simp)
  rcases WF.slim_chart a haB with h | h
  · obtain ⟨σ, φ, O, h0, hσs, hσe, hσd, hO, hrσ, hφ, hr, hf⟩ := h
    obtain ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, hreg⟩ := slimEnd_side_of_chart h0 hσs hσe
      hσd hO hrσ hφ hr hf hγc hγi hγB hγ0 hN₀ haN₀ hK
    exact ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, fun p hp hpa => hreg p hp hpa (hfd p)⟩
  · obtain ⟨σ, φ, O, h0, hσs, hσe, hσd, hO, hrσ, hφ, hr, hf⟩ := h
    obtain ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, hreg⟩ := slimEnd_side_of_chart h0 hσs hσe
      hσd hO hrσ hφ hr hf hγc hγi hγB hγ0 hN₀ haN₀ hK
    exact ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, fun p hp hpa => hreg p hp hpa (hfd p)⟩


end SlimSide

end BoundaryStage

end DifferentialGeometry.Geometry.Collapse

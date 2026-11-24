module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerSource
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerZero
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Decomposition
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacePartitionSupport
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.WithBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleFaceSaturation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Topology.Ehresmann.SlimEndSide

@[expose] public section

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

theorem mem_M₂_iff_of_mem_interior {C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj}
    {Bs : Bases C.toChain} {Kc : CompactSlimChoice Bs} {p : W.Carrier}
    (hp : p ∈ interior C.toChain.zeroDomainCuspCoreInteriorComplement) : p ∈ Kc.M₂ ↔ p ∉ interior Kc.piece := by
  constructor
  · rintro ⟨-, hrel⟩ hpi
    exact hrel (mem_relInterior_iff.mpr ⟨interior_subset hp, interior Kc.piece,
      isOpen_interior, hpi, fun q hq => interior_subset hq.1⟩)
  · intro hpi
    refine ⟨interior_subset hp, fun hrel => hpi ?_⟩
    obtain ⟨-, O, hO, hpO, hOsub⟩ := mem_relInterior_iff.mp hrel
    exact interior_maximal (fun q hq => hOsub ⟨hq.1, interior_subset hq.2⟩)
      (hO.inter isOpen_interior) ⟨hpO, hp⟩

theorem slimOnly_localData {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hRP : Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace) (hPe : IsClosed Kc.edgePiece)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) {j : Fin Kc.arcCount} {e : Bool}
    (hje : Bs.fibre 0 y ⊆ Kc.edgeFaceSet (Sum.inr (Sum.inr (j, e))))
    (hV : ¬ Bs.fibre 0 y ⊆ Kc.verticalFace) :
    ∃ (U : Set W.Carrier) (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
      (φ : CircleFaceLabel Kc →
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
      IsOpen U ∧ Bs.fibre 0 y ⊆ U ∧ IsOpen O ∧ y ∈ O ∧
      (∀ f ∈ circleLabelsAt Kc y, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0) ∧
      (∀ p ∈ Bs.source 0 ∩ U, p ∈ Kc.remainder ↔
        ∀ f ∈ circleLabelsAt Kc y, φ f (C.toChain.stageMap 0 p) ≤ 0) ∧
      (∀ f ∈ circleLabelsAt Kc y, ∀ p ∈ Kc.remainder ∩ U,
        p ∈ circleFaceSet Kc f ↔ φ f (C.toChain.stageMap 0 p) = 0) ∧
      (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
        fun f : circleLabelsAt Kc y =>
          mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) := by
  have hfibM : Bs.fibre 0 y ⊆ Kc.M₂ := circleFibre_subset_M₂ hsat hy
  have hfibR : Bs.fibre 0 y ⊆ Kc.remainder := circleFibre_subset_remainder hsat hy
  obtain ⟨p₀, hp₀⟩ := circleFibre_nonempty hrem hy
  have hp₀y : C.toChain.stageMap 0 p₀ = y := hp₀.2
  set a := Kc.arc j (CompactSlimChoice.arcEnd e) with hadef
  have hL : ∀ f ∈ circleLabelsAt Kc y, f = Sum.inl (Sum.inr (Sum.inr (j, e))) := by
    intro f hf
    rw [mem_circleLabelsAt] at hf
    rcases f with ℓ | u
    · exact congrArg Sum.inl (C.horizontalLabel_unique_of_mem_image Z hrd hrd4 hrdc hprem hθ
        Kc hrem hsat hy (ℓ₁ := ℓ) (ℓ₂ := Sum.inr (Sum.inr (j, e))) hf hje)
    · exact absurd hf hV
  have hjL : (Sum.inl (Sum.inr (Sum.inr (j, e))) : CircleFaceLabel Kc) ∈
      circleLabelsAt Kc y := mem_circleLabelsAt.mpr hje
  have hF4c := C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ
  have hFX : ∀ q ∈ Bs.fibre 0 y, q ∈ Bs.source 2 := fun q hq => (hje hq).1
  have hFa : ∀ q ∈ Bs.fibre 0 y, C.toChain.stageMap 2 q = a := fun q hq => (hje hq).2
  have hFint : ∀ q ∈ Bs.fibre 0 y, q ∈ interior C.toChain.zeroDomainCuspCoreInteriorComplement := by
    intro q hq
    rw [← self_sdiff_frontier]
    refine ⟨(hfibM hq).1, fun hqf => ?_⟩
    rw [hF4c] at hqf
    rcases hqf with hqf | hqf
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hqf
      have hsub := C.fibre_subset_circleFace_of_mem hfibM (Sum.inl (Sum.inl k)) hq hk
      have := C.horizontalLabel_unique_of_mem_image Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hy
        (ℓ₁ := Sum.inl k) (ℓ₂ := Sum.inr (Sum.inr (j, e))) hsub hje
      cases this
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hqf
      have hsub := C.fibre_subset_circleFace_of_mem hfibM (Sum.inl (Sum.inr (Sum.inl i))) hq hi
      have := C.horizontalLabel_unique_of_mem_image Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hy
        (ℓ₁ := Sum.inr (Sum.inl i)) (ℓ₂ := Sum.inr (Sum.inr (j, e))) hsub hje
      cases this
  have hfP : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.edgePiece := fun q hq hqP =>
    hV (C.fibre_subset_verticalFace hfibM hq (hRP ⟨hqP, hfibR hq⟩))
  obtain ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, hreg⟩ := C.exists_slimEnd_side WF Kc j e
  have hf₃ : Continuous (C.toChain.stageMap 2) := (C.contMDiff_stageMap 2).continuous
  have hBX : ∀ q ∈ Bs.source 2, C.toChain.stageMap 2 q ∈ Bs.base 2 := fun q hq =>
    Bs.image_eq 2 ▸ mem_image_of_mem _ hq
  set U : Set W.Carrier := interior C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2 ∩
    C.toChain.stageMap 2 ⁻¹' N ∩ Kc.edgePieceᶜ with hUdef
  have hUo : IsOpen U := ((isOpen_interior.inter (Bs.isOpen_source 2 (by decide))).inter
    (hN.preimage hf₃)).inter hPe.isOpen_compl
  have hintS : ∀ q ∈ U, (q ∈ interior Kc.piece ↔ 0 < χ (C.toChain.stageMap 2 q)) := by
    intro q hqU
    have hqX : q ∈ Bs.source 2 := hqU.1.1.2
    have hqN : C.toChain.stageMap 2 q ∈ N := hqU.1.2
    have hqB := hBX q hqX
    constructor
    · intro hqi
      have hqS : q ∈ Kc.piece := interior_subset hqi
      have h0 : 0 ≤ χ (C.toChain.stageMap 2 q) := (hKN _ ⟨hqB, hqN⟩).mp hqS.2.1
      rcases eq_or_lt_of_le h0 with h0 | hpos
      · exfalso
        have hqa : C.toChain.stageMap 2 q = a := hz _ ⟨hqB, hqN⟩ h0.symm
        obtain ⟨q', hq'i, hq'X, hq'N, hq'neg⟩ := hout q hqX hqa (interior Kc.piece)
          (isOpen_interior.mem_nhds hqi)
        have hq'S : q' ∈ Kc.piece := interior_subset hq'i
        have := (hKN _ ⟨hBX q' hq'X, hq'N⟩).mp hq'S.2.1
        linarith
      · exact hpos
    · intro hpos
      have hG : IsOpen (U ∩ {x | 0 < χ (C.toChain.stageMap 2 x)}) :=
        hUo.inter (isOpen_lt continuous_const (hχs.continuous.comp hf₃))
      refine interior_maximal (fun x hx => ?_) hG ⟨hqU, hpos⟩
      have hxX : x ∈ Bs.source 2 := hx.1.1.1.2
      refine ⟨hxX, (hKN _ ⟨hBX x hxX, hx.1.1.2⟩).mpr hx.2.le, x,
        ⟨interior_subset hx.1.1.1.1, hxX⟩, rfl⟩
  have hdesc : ∀ q ∈ U, (q ∈ Kc.remainder ↔ χ (C.toChain.stageMap 2 q) ≤ 0) := by
    intro q hqU
    have hM := mem_M₂_iff_of_mem_interior (Kc := Kc) hqU.1.1.1
    constructor
    · intro hqR
      exact le_of_not_gt fun hpos => (hM.mp hqR.1) ((hintS q hqU).mpr hpos)
    · intro hle
      refine ⟨hM.mpr fun hqi => absurd ((hintS q hqU).mp hqi) (not_lt.mpr hle), fun hrel => ?_⟩
      exact hqU.2 (relInterior_subset_right _ _ hrel)
  have hcomp : ∀ z, χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 z)) =
      χ (C.toChain.stageMap 2 z) := fun z => by
    rw [C.toChain.stageMap_zero_eq_E]
    rfl
  refine ⟨U, univ, fun _ x => χ ((actualSlots S).stageProj 2 x), hUo,
    fun q hq => ⟨⟨⟨hFint q hq, hFX q hq⟩, by rw [mem_preimage, hFa q hq]; exact haN⟩, hfP q hq⟩,
    isOpen_univ, mem_univ y, ?_, ?_, ?_, ?_⟩
  · intro f _
    refine ⟨(hχs.comp ((actualSlots S).stageProj 2).contDiff).contDiffOn, ?_⟩
    change χ ((actualSlots S).stageProj 2 y) = 0
    rw [← hp₀y, hcomp, hFa p₀ hp₀, hχa]
  · rintro q ⟨-, hqU⟩
    rw [hdesc q hqU]
    constructor
    · intro hle f _
      change χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 q)) ≤ 0
      rw [hcomp]
      exact hle
    · intro h
      have h1 : χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 q)) ≤ 0 := h _ hjL
      rwa [hcomp] at h1
  · rintro f hf q ⟨-, hqU⟩
    rw [hL f hf]
    change q ∈ Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {a} ↔
      χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 q)) = 0
    rw [hcomp]
    constructor
    · rintro ⟨-, hqa⟩
      rw [mem_preimage, mem_singleton_iff] at hqa
      rw [hqa, hχa]
    · intro h0
      exact ⟨hqU.1.1.2, hz _ ⟨hBX q hqU.1.1.2, hqU.1.2⟩ h0⟩
  · intro q hq
    have : Subsingleton (circleLabelsAt Kc y) :=
      ⟨fun a b => Subtype.ext ((hL a.1 a.2).trans (hL b.1 b.2).symm)⟩
    have hfun : (fun z => χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 z))) =
        fun z => χ (C.toChain.stageMap 2 z) := funext hcomp
    have hne : (mvfderiv W.model
        (fun z => χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 z))) q :
        TangentSpace W.model q →ₗ[ℝ] ℝ) ≠ 0 := by
      rw [hfun]
      intro h0
      apply hreg q (hFX q hq) (hFa q hq)
      ext v
      exact congrArg (fun L => L v) h0
    exact surjective_const_of_ne_zero (ι := circleLabelsAt Kc y) _ hne

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}
  {Γ Sg eg : Fin 3 → ℝ}
  {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  {C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj}

namespace SlimLocalModel

theorem mem_M₂_iff_of_mem_interior {Bs : Bases C.toChain} {Kc : CompactSlimChoice Bs}
    {p : W.Carrier}
    (hp : p ∈ interior C.toChain.zeroDomainCuspCoreInteriorComplement) :
    p ∈ Kc.M₂ ↔ p ∉ interior Kc.piece := by
  constructor
  · rintro ⟨-, hrel⟩ hpi
    exact hrel (mem_relInterior_iff.mpr ⟨interior_subset hp, interior Kc.piece,
      isOpen_interior, hpi, fun q hq => interior_subset hq.1⟩)
  · intro hpi
    refine ⟨interior_subset hp, fun hrel => hpi ?_⟩
    obtain ⟨-, O, hO, hpO, hOsub⟩ := mem_relInterior_iff.mp hrel
    exact interior_maximal (fun q hq => hOsub ⟨hq.1, interior_subset hq.2⟩)
      (hO.inter isOpen_interior) ⟨hpO, hp⟩

end SlimLocalModel

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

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

theorem remainder_inter_eq_corner_M₂ {C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj}
    {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    {g : W.Carrier → ℝ} (hgs : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ g) {U : Set W.Carrier}
    (hU : IsOpen U) (hUP : U ⊆ Bs.edgeParent) (hM₂ : ∀ q ∈ U, q ∈ Kc.M₂ ↔ 0 ≤ g q)
    (hcorner : ∀ p ∈ U, g p = 0 → p ∈ Bs.source 1 → p ∈ Kc.M₂ →
      C.toChain.heightRatio p = 4 * Δ → Surjective fun v : TangentSpace W.model p =>
        (mvfderiv W.model g p v, mvfderiv W.model C.toChain.heightRatio p v))
    {p : W.Carrier} (hpX : p ∈ Bs.source 0) (hpU : p ∈ U) :
    p ∈ Kc.remainder ↔ 0 ≤ g p ∧ 4 * Δ ≤ C.toChain.heightRatio p := by
  have hTc : Continuous C.toChain.heightRatio := (C.heightRatio_contMDiff).continuous
  have hgc : Continuous g := hgs.continuous
  have hPe : ∀ q, q ∈ Kc.edgePiece → C.toChain.heightRatio q ≤ 4 * Δ := fun q hq => by
    have hqX := hq.2
    rw [Bs.parent.edgeParent_cut] at hqX
    exact hqX.2
  constructor
  · intro hpR
    refine ⟨(hM₂ p hpU).mp hpR.1, ?_⟩
    by_contra hge
    have hlt : C.toChain.heightRatio p < 4 * Δ := lt_of_not_ge hge
    apply hpR.2
    refine mem_relInterior_iff.mpr ⟨hpR.1, U ∩ {q | C.toChain.heightRatio q < 4 * Δ},
      hU.inter (isOpen_lt hTc continuous_const), ⟨hpU, hlt⟩, fun q ⟨⟨hqU, hqT⟩, hqM⟩ => ⟨hqM, ?_⟩⟩
    rw [Bs.parent.edgeParent_cut]
    exact ⟨hUP hqU, show C.toChain.heightRatio q ≤ 4 * Δ from le_of_lt hqT⟩
  · rintro ⟨h0, hle⟩
    have hpM : p ∈ Kc.M₂ := (hM₂ p hpU).mpr h0
    refine ⟨hpM, fun hrel => ?_⟩
    obtain ⟨-, N, hN, hpN, hNsub⟩ := mem_relInterior_iff.mp hrel
    have hTle : C.toChain.heightRatio p ≤ 4 * Δ := hPe p (hNsub ⟨hpN, hpM⟩)
    have hTeq : C.toChain.heightRatio p = 4 * Δ := le_antisymm hTle hle
    have hint : W.model.IsInteriorPoint p :=
      (W.model.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
        (not_isBoundaryPoint_of_mem_source WF hpX)
    rcases eq_or_lt_of_le h0 with hg0 | hgpos
    · have hpX₂ : p ∈ Bs.source 1 := by
        rw [Bs.parent.edgeParent_cut]
        exact ⟨hUP hpU, hTle⟩
      have hsurj := hcorner p hpU hg0.symm hpX₂ hpM hTeq
      obtain ⟨q, ⟨hqN, hqU⟩, hgq, hTq⟩ := exists_escape_of_surjective hint
        ((hgs p).mdifferentiableAt (by simp))
        ((C.heightRatio_contMDiff p).mdifferentiableAt (by simp)) hsurj
        (Filter.inter_mem (hN.mem_nhds hpN) (hU.mem_nhds hpU))
      have hqM : q ∈ Kc.M₂ := (hM₂ q hqU).mpr (by linarith)
      have := hPe q (hNsub ⟨hqN, hqM⟩)
      linarith
    · have hmax : IsLocalMax C.toChain.heightRatio p := by
        refine Filter.eventually_of_mem
          ((hN.inter (hU.inter (isOpen_lt continuous_const hgc))).mem_nhds ⟨hpN, hpU, hgpos⟩)
          fun q hq => ?_
        have hqM : q ∈ Kc.M₂ := (hM₂ q hq.2.1).mpr (le_of_lt hq.2.2)
        exact (hPe q (hNsub ⟨hq.1, hqM⟩)).trans_eq hTeq.symm
      have hreg : mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p ≠ 0 := by
        intro h0'
        apply C.mvfderiv_heightRatio_ne_zero (hUP hpU) hTeq
        ext v
        change mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p v = 0
        rw [h0']
        rfl
      exact not_isBoundaryPoint_of_mem_source WF hpX
        (isBoundaryPoint_of_isLocalMax_of_mfderiv_ne_zero hmax hreg)

theorem slimCorner_localData {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) {j : Fin Kc.arcCount} {e : Bool}
    (hje : Bs.fibre 0 y ⊆ Kc.edgeFaceSet (Sum.inr (Sum.inr (j, e))))
    (hV : Bs.fibre 0 y ⊆ Kc.verticalFace) :
    ∃ (U : Set W.Carrier) (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
      (φ : CircleFaceLabel Kc →
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
      IsOpen U ∧ Bs.fibre 0 y ⊆ U ∧ IsOpen O ∧ y ∈ O ∧
      (∀ f ∈ circleLabelsAt Kc y, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0) ∧
      (∀ p ∈ Bs.source 0 ∩ U, p ∈ Kc.remainder ↔
        ∀ f ∈ circleLabelsAt Kc y, φ f (C.toChain.stageMap 0 p) ≤ 0) ∧
      (∀ f ∈ circleLabelsAt Kc y, ∀ p ∈ Kc.remainder ∩ U,
        p ∈ circleFaceSet Kc f ↔ φ f (C.toChain.stageMap 0 p) = 0) ∧
      (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
        fun f : circleLabelsAt Kc y =>
          mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) := by
  have hfibM : Bs.fibre 0 y ⊆ Kc.M₂ := circleFibre_subset_M₂ hsat hy
  obtain ⟨p₀, hp₀⟩ := circleFibre_nonempty hrem hy
  have hp₀y : C.toChain.stageMap 0 p₀ = y := hp₀.2
  set a := Kc.arc j (CompactSlimChoice.arcEnd e) with hadef
  have hL : ∀ f ∈ circleLabelsAt Kc y,
      f = Sum.inl (Sum.inr (Sum.inr (j, e))) ∨ f = Sum.inr () := by
    intro f hf
    rw [mem_circleLabelsAt] at hf
    rcases f with ℓ | u
    · exact Or.inl (congrArg Sum.inl (C.horizontalLabel_unique_of_mem_image Z hrd hrd4 hrdc
        hprem hθ Kc hrem hsat hy (ℓ₁ := ℓ) (ℓ₂ := Sum.inr (Sum.inr (j, e))) hf hje))
    · exact Or.inr rfl
  have hjL : (Sum.inl (Sum.inr (Sum.inr (j, e))) : CircleFaceLabel Kc) ∈
      circleLabelsAt Kc y := mem_circleLabelsAt.mpr hje
  have hvL : (Sum.inr () : CircleFaceLabel Kc) ∈ circleLabelsAt Kc y :=
    mem_circleLabelsAt.mpr hV
  have hF4c := C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ
  have hFX : ∀ q ∈ Bs.fibre 0 y, q ∈ Bs.source 2 := fun q hq => (hje hq).1
  have hFa : ∀ q ∈ Bs.fibre 0 y, C.toChain.stageMap 2 q = a := fun q hq => (hje hq).2
  have hFint : ∀ q ∈ Bs.fibre 0 y, q ∈ interior C.toChain.zeroDomainCuspCoreInteriorComplement := by
    intro q hq
    rw [← self_sdiff_frontier]
    refine ⟨(hfibM hq).1, fun hqf => ?_⟩
    rw [hF4c] at hqf
    rcases hqf with hqf | hqf
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hqf
      have hsub := C.fibre_subset_circleFace_of_mem hfibM (Sum.inl (Sum.inl k)) hq hk
      have := C.horizontalLabel_unique_of_mem_image Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hy
        (ℓ₁ := Sum.inl k) (ℓ₂ := Sum.inr (Sum.inr (j, e))) hsub hje
      cases this
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hqf
      have hsub := C.fibre_subset_circleFace_of_mem hfibM (Sum.inl (Sum.inr (Sum.inl i))) hq hi
      have := C.horizontalLabel_unique_of_mem_image Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hy
        (ℓ₁ := Sum.inr (Sum.inl i)) (ℓ₂ := Sum.inr (Sum.inr (j, e))) hsub hje
      cases this
  have hFU₂ : ∀ q ∈ Bs.fibre 0 y, q ∈ Bs.edgeParent := fun q hq =>
    Bs.source_one_subset_edgeParent (hV hq).1.2
  have hFT : ∀ q ∈ Bs.fibre 0 y, C.toChain.heightRatio q = 4 * Δ := fun q hq => (hV hq).2
  obtain ⟨χ, hχs, hχa, N, hN, haN, hKN, hz, hout, hreg⟩ := C.exists_slimEnd_side WF Kc j e
  have hχa' : χ a = 0 := hχa
  have hf₃s := C.contMDiff_stageMap 2
  have hf₃ : Continuous (C.toChain.stageMap 2) := hf₃s.continuous
  have hBX : ∀ q ∈ Bs.source 2, C.toChain.stageMap 2 q ∈ Bs.base 2 := fun q hq =>
    Bs.image_eq 2 ▸ mem_image_of_mem _ hq
  set U : Set W.Carrier := interior C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2 ∩
    C.toChain.stageMap 2 ⁻¹' N ∩ Bs.edgeParent with hUdef
  have hUo : IsOpen U := ((isOpen_interior.inter (Bs.isOpen_source 2 (by decide))).inter
    (hN.preimage hf₃)).inter Bs.parent.isOpen_edgeParent
  have hintS : ∀ q ∈ U, (q ∈ interior Kc.piece ↔ 0 < χ (C.toChain.stageMap 2 q)) := by
    intro q hqU
    have hqX : q ∈ Bs.source 2 := hqU.1.1.2
    have hqN : C.toChain.stageMap 2 q ∈ N := hqU.1.2
    have hqB := hBX q hqX
    constructor
    · intro hqi
      have hqS : q ∈ Kc.piece := interior_subset hqi
      have h0 : 0 ≤ χ (C.toChain.stageMap 2 q) := (hKN _ ⟨hqB, hqN⟩).mp hqS.2.1
      rcases eq_or_lt_of_le h0 with h0 | hpos
      · exfalso
        have hqa : C.toChain.stageMap 2 q = a := hz _ ⟨hqB, hqN⟩ h0.symm
        obtain ⟨q', hq'i, hq'X, hq'N, hq'neg⟩ := hout q hqX hqa (interior Kc.piece)
          (isOpen_interior.mem_nhds hqi)
        have hq'S : q' ∈ Kc.piece := interior_subset hq'i
        have := (hKN _ ⟨hBX q' hq'X, hq'N⟩).mp hq'S.2.1
        exact (not_le_of_gt hq'neg) this
      · exact hpos
    · intro hpos
      have hG : IsOpen (U ∩ {x | 0 < χ (C.toChain.stageMap 2 x)}) :=
        hUo.inter (isOpen_lt continuous_const (hχs.continuous.comp hf₃))
      refine interior_maximal (fun x hx => ?_) hG ⟨hqU, hpos⟩
      have hxX : x ∈ Bs.source 2 := hx.1.1.1.2
      refine ⟨hxX, (hKN _ ⟨hBX x hxX, hx.1.1.2⟩).mpr hx.2.le, x,
        ⟨interior_subset hx.1.1.1.1, hxX⟩, rfl⟩
  set g : W.Carrier → ℝ := fun q => -χ (C.toChain.stageMap 2 q) with hgdef
  have hgs : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ g := ((hχs.contMDiff (n := ∞)).comp hf₃s).neg
  have hM₂ : ∀ q ∈ U, q ∈ Kc.M₂ ↔ 0 ≤ g q := by
    intro q hqU
    rw [mem_M₂_iff_of_mem_interior (Kc := Kc) hqU.1.1.1, hintS q hqU]
    simp only [hgdef, not_lt, neg_nonneg]
  have hcorner : ∀ p ∈ U, g p = 0 → p ∈ Bs.source 1 → p ∈ Kc.M₂ →
      C.toChain.heightRatio p = 4 * Δ → Surjective fun v : TangentSpace W.model p =>
        (mvfderiv W.model g p v, mvfderiv W.model C.toChain.heightRatio p v) := by
    intro p hpU hg0 hpX₁ hpM hT
    have hpX : p ∈ Bs.source 2 := hpU.1.1.2
    have hpa : C.toChain.stageMap 2 p = a := hz _ ⟨hBX p hpX, hpU.1.2⟩ (by
      have : g p = 0 := hg0
      simp only [hgdef, neg_eq_zero] at this
      exact this)
    have hpface : p ∈ Kc.edgeFaceSet (Sum.inr (Sum.inr (j, e))) := ⟨hpX, hpa⟩
    have hdisk := C.edgeDisk_subset_edgeFace Z hrd hrd4 hrdc hprem hθ Kc er hpX₁ hpM hpface
    obtain ⟨P, hP, hfP, hGP⟩ := C.exists_edgeDiskPlane WF hpX₁
    have hzero : ∀ q ∈ Kc.edgeFaceSet (Sum.inr (Sum.inr (j, e))), g q = 0 := fun q hq => by
      have hqa : C.toChain.stageMap 2 q = a := hq.2
      simp only [hgdef, hqa, hχa', neg_zero]
    have hFP := hGP g ((hgs p).mdifferentiableAt (by simp)) fun q hq => by
      rw [hzero q (hdisk hq), hzero p hpface]
    have hFn : mvfderiv W.model g p ≠ 0 := by
      intro h0
      apply hreg p hpX hpa
      have h1 : mfderiv W.model 𝓘(ℝ, ℝ) g p = 0 := by
        ext v
        exact congrArg (fun L => L v) h0
      rw [show g = -fun q => χ (C.toChain.stageMap 2 q) from rfl, mfderiv_neg] at h1
      exact neg_eq_zero.mp h1
    exact C.surjective_faceFun_height_of_plane (Bs.source_one_subset_edgeParent hpX₁) hT
      g hFn P hP hFP hfP
  have hdesc : ∀ q ∈ Bs.source 0, q ∈ U →
      (q ∈ Kc.remainder ↔ 0 ≤ g q ∧ 4 * Δ ≤ C.toChain.heightRatio q) :=
    fun q hqX hqU => remainder_inter_eq_corner_M₂ WF Kc hgs hUo (fun x hx => hx.2) hM₂
      hcorner hqX hqU
  have hcompχ : ∀ z, χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 z)) =
      χ (C.toChain.stageMap 2 z) := fun z => by
    rw [C.toChain.stageMap_zero_eq_E]
    rfl
  have hcompT : ∀ z, 4 * Δ - circleHeight S (C.toChain.stageMap 0 z) =
      4 * Δ - C.toChain.heightRatio z := fun z => by rw [C.circleHeight_comp]
  let φ : CircleFaceLabel Kc → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ :=
    fun f => Sum.elim (fun _ x => χ ((actualSlots S).stageProj 2 x))
      (fun _ x => 4 * Δ - circleHeight S x) f
  refine ⟨U, {x | S.scaleMarker x ≠ 0}, φ, hUo,
    fun q hq => ⟨⟨⟨hFint q hq, hFX q hq⟩, by rw [mem_preimage, hFa q hq]; exact haN⟩, hFU₂ q hq⟩,
    isOpen_ne_fun S.scaleMarker.continuous continuous_const, ?_, ?_, ?_, ?_, ?_⟩
  · change S.scaleMarker y ≠ 0
    rw [← hp₀y, C.toChain.stageMap_zero_eq_E]
    exact (C.scale_pos p₀).2.2.ne'
  · intro f hf
    rcases hL f hf with rfl | rfl
    · refine ⟨(hχs.comp ((actualSlots S).stageProj 2).contDiff).contDiffOn, ?_⟩
      change χ ((actualSlots S).stageProj 2 y) = 0
      rw [← hp₀y, hcompχ, hFa p₀ hp₀, hχa]
    · refine ⟨contDiffOn_const.sub contDiffOn_circleHeight, ?_⟩
      change 4 * Δ - circleHeight S y = 0
      rw [← hp₀y, hcompT, hFT p₀ hp₀, sub_self]
  · rintro q ⟨hqX, hqU⟩
    rw [hdesc q hqX hqU]
    constructor
    · rintro ⟨h0, hT⟩ f hf
      rcases hL f hf with rfl | rfl
      · change χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 q)) ≤ 0
        rw [hcompχ]
        have : 0 ≤ g q := h0
        simp only [hgdef, neg_nonneg] at this
        exact this
      · change 4 * Δ - circleHeight S (C.toChain.stageMap 0 q) ≤ 0
        rw [hcompT]
        exact sub_nonpos.mpr hT
    · intro h
      have h1 : χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 q)) ≤ 0 := h _ hjL
      have h2 : 4 * Δ - circleHeight S (C.toChain.stageMap 0 q) ≤ 0 := h _ hvL
      rw [hcompχ] at h1
      rw [hcompT] at h2
      refine ⟨?_, sub_nonpos.mp h2⟩
      change 0 ≤ -χ (C.toChain.stageMap 2 q)
      exact neg_nonneg.mpr h1
  · rintro f hf q ⟨hqR, hqU⟩
    rcases hL f hf with rfl | rfl
    · change q ∈ Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {a} ↔
        χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 q)) = 0
      rw [hcompχ]
      constructor
      · rintro ⟨-, hqa⟩
        rw [mem_preimage, mem_singleton_iff] at hqa
        rw [hqa, hχa]
      · intro h0
        exact ⟨hqU.1.1.2, hz _ ⟨hBX q hqU.1.1.2, hqU.1.2⟩ h0⟩
    · change q ∈ Kc.verticalFace ↔ 4 * Δ - circleHeight S (C.toChain.stageMap 0 q) = 0
      rw [hcompT, sub_eq_zero]
      constructor
      · intro hqV
        exact hqV.2.symm
      · intro hT
        refine ⟨⟨hqR.1, ?_⟩, hT.symm⟩
        rw [Bs.parent.edgeParent_cut]
        exact ⟨hqU.2, le_of_eq hT.symm⟩
  · intro q hq
    have hqU : q ∈ U := ⟨⟨⟨hFint q hq, hFX q hq⟩, by rw [mem_preimage, hFa q hq]; exact haN⟩,
      hFU₂ q hq⟩
    have hsurj := hcorner q hqU (by simp only [hgdef, hFa q hq, hχa', neg_zero]) (hV hq).1.2
      (hfibM hq) (hFT q hq)
    have hTd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio q :=
      (C.heightRatio_contMDiff q).mdifferentiableAt (by simp)
    have hd1 : ∀ v, mvfderiv W.model
        (fun z => χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 z))) q v =
        -mvfderiv W.model g q v := by
      intro v
      rw [show (fun z => χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 z))) =
          -g from by
        funext z
        rw [hcompχ]
        simp only [hgdef, Pi.neg_apply, neg_neg]]
      change mfderiv W.model 𝓘(ℝ, ℝ) (-g) q v = -(mfderiv W.model 𝓘(ℝ, ℝ) g q v)
      rw [mfderiv_neg]
      rfl
    have hd2 : ∀ v, mvfderiv W.model
        (fun z => 4 * Δ - circleHeight S (C.toChain.stageMap 0 z)) q v =
        -mvfderiv W.model C.toChain.heightRatio q v := by
      intro v
      rw [show (fun z => 4 * Δ - circleHeight S (C.toChain.stageMap 0 z)) =
          (fun _ => 4 * Δ) - C.toChain.heightRatio from funext hcompT,
        mvfderiv_sub mdifferentiableAt_const hTd, mvfderiv_const, zero_sub]
      rfl
    intro wv
    obtain ⟨v, hv⟩ := hsurj (-wv ⟨_, hjL⟩, -wv ⟨_, hvL⟩)
    have hv1 : mvfderiv W.model g q v = -wv ⟨_, hjL⟩ := congrArg Prod.fst hv
    have hv2 : mvfderiv W.model C.toChain.heightRatio q v = -wv ⟨_, hvL⟩ := congrArg Prod.snd hv
    refine ⟨v, funext fun f => ?_⟩
    obtain ⟨f, hf⟩ := f
    rcases hL f hf with rfl | rfl
    · change mvfderiv W.model
        (fun z => χ ((actualSlots S).stageProj 2 (C.toChain.stageMap 0 z))) q v = _
      rw [hd1, hv1, neg_neg]
    · change mvfderiv W.model
        (fun z => 4 * Δ - circleHeight S (C.toChain.stageMap 0 z)) q v = _
      rw [hd2, hv2, neg_neg]

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}
  {Γ Sg eg : Fin 3 → ℝ}
  {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  {C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj}

namespace SlimCorner

theorem remainder_inter_eq_corner_M₂ {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    {g : W.Carrier → ℝ} (hgs : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ g) {U : Set W.Carrier}
    (hU : IsOpen U) (hUP : U ⊆ Bs.edgeParent) (hM₂ : ∀ q ∈ U, q ∈ Kc.M₂ ↔ 0 ≤ g q)
    (hcorner : ∀ p ∈ U, g p = 0 → p ∈ Bs.source 1 → p ∈ Kc.M₂ →
      C.toChain.heightRatio p = 4 * Δ → Surjective fun v : TangentSpace W.model p =>
        (mvfderiv W.model g p v, mvfderiv W.model C.toChain.heightRatio p v))
    {p : W.Carrier} (hpX : p ∈ Bs.source 0) (hpU : p ∈ U) :
    p ∈ Kc.remainder ↔ 0 ≤ g p ∧ 4 * Δ ≤ C.toChain.heightRatio p := by
  have hTc : ContinuousOn C.toChain.heightRatio U := fun q hq =>
    ((Bs.parent.edgeParent_smooth q (hUP hq)).2).continuousAt.continuousWithinAt
  have hgc : Continuous g := hgs.continuous
  have hltOpen : IsOpen (U ∩ C.toChain.heightRatio ⁻¹' Iio (4 * Δ)) :=
    hTc.isOpen_inter_preimage hU (isOpen_Iio (a := 4 * Δ))
  have hPe : ∀ q, q ∈ Kc.edgePiece → C.toChain.heightRatio q ≤ 4 * Δ := fun q hq => by
    have hqX := hq.2
    rw [Bs.parent.edgeParent_cut] at hqX
    exact hqX.2
  constructor
  · intro hpR
    refine ⟨(hM₂ p hpU).mp hpR.1, ?_⟩
    by_contra hge
    have hlt : C.toChain.heightRatio p < 4 * Δ := lt_of_not_ge hge
    apply hpR.2
    refine mem_relInterior_iff.mpr ⟨hpR.1, U ∩ {q | C.toChain.heightRatio q < 4 * Δ},
      hltOpen, ⟨hpU, hlt⟩, fun q ⟨⟨hqU, hqT⟩, hqM⟩ => ⟨hqM, ?_⟩⟩
    rw [Bs.parent.edgeParent_cut]
    exact ⟨hUP hqU, show C.toChain.heightRatio q ≤ 4 * Δ from le_of_lt hqT⟩
  · rintro ⟨h0, hle⟩
    have hpM : p ∈ Kc.M₂ := (hM₂ p hpU).mpr h0
    refine ⟨hpM, fun hrel => ?_⟩
    obtain ⟨-, N, hN, hpN, hNsub⟩ := mem_relInterior_iff.mp hrel
    have hTle : C.toChain.heightRatio p ≤ 4 * Δ := hPe p (hNsub ⟨hpN, hpM⟩)
    have hTeq : C.toChain.heightRatio p = 4 * Δ := le_antisymm hTle hle
    have hint : W.model.IsInteriorPoint p :=
      (W.model.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
        (WF.not_isBoundaryPoint_of_mem_source hpX)
    rcases eq_or_lt_of_le h0 with hg0 | hgpos
    · have hpX₂ : p ∈ Bs.source 1 := by
        rw [Bs.parent.edgeParent_cut]
        exact ⟨hUP hpU, hTle⟩
      have hsurj := hcorner p hpU hg0.symm hpX₂ hpM hTeq
      obtain ⟨q, ⟨hqN, hqU⟩, hgq, hTq⟩ := exists_escape_of_surjective hint
        ((hgs p).mdifferentiableAt (by simp))
        ((Bs.parent.edgeParent_smooth p (hUP hpU)).2.mdifferentiableAt (by simp)) hsurj
        (Filter.inter_mem (hN.mem_nhds hpN) (hU.mem_nhds hpU))
      have hqM : q ∈ Kc.M₂ := (hM₂ q hqU).mpr (by linarith)
      have := hPe q (hNsub ⟨hqN, hqM⟩)
      linarith
    · have hmax : IsLocalMax C.toChain.heightRatio p := by
        refine Filter.eventually_of_mem
          ((hN.inter (hU.inter (isOpen_lt continuous_const hgc))).mem_nhds ⟨hpN, hpU, hgpos⟩)
          fun q hq => ?_
        have hqM : q ∈ Kc.M₂ := (hM₂ q hq.2.1).mpr (le_of_lt hq.2.2)
        exact (hPe q (hNsub ⟨hq.1, hqM⟩)).trans_eq hTeq.symm
      have hreg : mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p ≠ 0 := by
        intro h0'
        apply BoundaryStageChainWithBounds.mvfderiv_heightRatio_ne_zero (Bs := Bs) (C := C) (hUP hpU) hTeq
        ext v
        change mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p v = 0
        rw [h0']
        rfl
      exact WF.not_isBoundaryPoint_of_mem_source hpX
        (isBoundaryPoint_of_isLocalMax_of_mfderiv_ne_zero hmax hreg)

end SlimCorner

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerLabels
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Decomposition
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.WithBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroRatio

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

section ZeroLocal

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem interior_actualZeroDomain (Zd : BoundaryZeroDefining C) (k : S.ZeroIdx) :
    interior (C.actualZeroDomain k) = {p | Zd.defFn k p < 0} := by
  rw [← self_sdiff_frontier, Zd.frontier_eq k, Zd.domain_eq k, Zd.face_eq k]
  ext p
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le, h.ne⟩⟩

theorem M₁_inter_open (Zd : BoundaryZeroDefining C) (k : S.ZeroIdx)
    {U : Set W.Carrier} (hU : IsOpen U) (hZ : ∀ j, j ≠ k → Disjoint U (C.actualZeroDomain j))
    (hcusp : Disjoint U C.cuspCores) :
    C.zeroDomainCuspCoreInteriorComplement ∩ U = {p | 0 ≤ Zd.defFn k p} ∩ U := by
  have hA : ((⋃ j, C.actualZeroDomain j) ∪ C.cuspCores) ∩ U =
      C.actualZeroDomain k ∩ U := by
    ext p
    constructor
    · rintro ⟨hp | hp, hpU⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
        by_cases hjk : j = k
        · exact ⟨hjk ▸ hj, hpU⟩
        · exact absurd hj (Set.disjoint_left.mp (hZ j hjk) hpU)
      · exact absurd hp (Set.disjoint_left.mp hcusp hpU)
    · rintro ⟨hp, hpU⟩
      exact ⟨Or.inl (mem_iUnion.mpr ⟨k, hp⟩), hpU⟩
  have hint : interior ((⋃ j, C.actualZeroDomain j) ∪ C.cuspCores) ∩ U =
      interior (C.actualZeroDomain k) ∩ U := by
    rw [← hU.interior_eq, ← interior_inter, hA, interior_inter, hU.interior_eq]
  ext p
  constructor
  · rintro ⟨hpM, hpU⟩
    refine ⟨?_, hpU⟩
    by_contra hneg
    have hlt : Zd.defFn k p < 0 := lt_of_not_ge hneg
    have hpi : p ∈ interior (C.actualZeroDomain k) := by
      rw [interior_actualZeroDomain Zd k]
      exact hlt
    exact hpM (hint.symm.subset ⟨hpi, hpU⟩).1
  · rintro ⟨hp0, hpU⟩
    refine ⟨fun hpi => ?_, hpU⟩
    have h := (hint.subset ⟨hpi, hpU⟩).1
    rw [interior_actualZeroDomain Zd k] at h
    have hp0' : 0 ≤ Zd.defFn k p := hp0
    exact absurd hp0' (not_le.mpr h)

end ZeroLocal

end DifferentialGeometry.Geometry.Collapse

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

theorem zeroRatio_comp (k : S.ZeroIdx) (p : W.Carrier) :
    zeroRatio S k (C.toChain.stageMap 0 p) =
      C.toChain.zeroCoord k p / C.toChain.zeroMarker k p - 2 / 5 := by
  rw [C.toChain.stageMap_zero_eq_E]
  rfl

theorem blockMarker_comp (k : S.ZeroIdx) (p : W.Carrier) :
    blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.zeroTag k)) (C.toChain.stageMap 0 p) = C.toChain.zeroMarker k p := by
  rw [C.toChain.stageMap_zero_eq_E]
  rfl

theorem fibre_subset_verticalFace {Bs : Bases C.toChain}
    {Kc : CompactSlimChoice Bs}
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hM : Bs.fibre 0 y ⊆ Kc.M₂) {p : W.Carrier} (hp : p ∈ Bs.fibre 0 y)
    (hpV : p ∈ Kc.verticalFace) : Bs.fibre 0 y ⊆ Kc.verticalFace := by
  intro q hq
  have hpX₂ : p ∈ Bs.source 1 := hpV.1.2
  have hy2 : C.toChain.stageMap 1 p ∈ Bs.base 1 := Bs.image_eq 1 ▸ mem_image_of_mem _ hpX₂
  have hsub := BoundarySmoothWholeFiberSpec.circleFibre_subset_rim (C := C.toChain) (Bs := Bs) hy2
    (p := p) ⟨hpX₂, rfl⟩ hpV.2
  have hpy : C.toChain.stageMap 0 p = y := hp.2
  have hq' : q ∈ Bs.fibre 0 (C.toChain.stageMap 0 p) := by
    rw [hpy]
    exact hq
  obtain ⟨hq1, hqT⟩ := hsub hq'
  exact ⟨⟨hM hq, hq1.1⟩, hqT⟩

theorem zeroOnly_localData {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hRP : Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace) (hPe : IsClosed Kc.edgePiece)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) {k : S.ZeroIdx}
    (hk : Bs.fibre 0 y ⊆ C.toChain.actualZeroFace k)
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
  have hL : ∀ f ∈ circleLabelsAt Kc y, f = Sum.inl (Sum.inl k) := by
    intro f hf
    rw [mem_circleLabelsAt] at hf
    rcases f with ℓ | u
    · exact congrArg Sum.inl (C.horizontalLabel_unique_of_mem_image Z hrd hrd4 hrdc hprem hθ
        Kc hrem hsat hy (ℓ₁ := ℓ) (ℓ₂ := Sum.inl k) hf hk)
    · exact absurd hf hV
  have hkL : (Sum.inl (Sum.inl k) : CircleFaceLabel Kc) ∈ circleLabelsAt Kc y :=
    mem_circleLabelsAt.mpr hk
  obtain ⟨OW, hOW, hfOW, hOWr⟩ := Z.ratio_near k
  obtain ⟨Uk, hUk, hfUk, hUkM⟩ := C.exists_open_M₁_zeroFace Z hrd hrd4 hrdc hprem hθ k
  have hSc : IsClosed Kc.piece := by
    rw [← Kc.closure_interior_piece]
    exact isClosed_closure
  obtain ⟨hG1', -, -⟩ := slimCut_faces Z Kc.slimCut
  have hG1 : Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hG1'
  have hF4c := C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ
  have hfS : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.piece := by
    intro q hq hqS
    have hq1 : q ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hF4c ▸ Or.inl (mem_iUnion.mpr ⟨k, hk hq⟩)
    exact (hG1.subset ⟨hqS, hfibM hq⟩).2 hq1
  have hfP : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.edgePiece := by
    intro q hq hqP
    exact hV (C.fibre_subset_verticalFace hfibM hq (hRP ⟨hqP, hfibR hq⟩))
  have hp₀y : C.toChain.stageMap 0 p₀ = y := hp₀.2
  have hdef : ∀ q ∈ Bs.fibre 0 y, Z.defFn k q = 0 := fun q hq => by
    have h := hk hq
    rw [Z.face_eq k] at h
    exact h
  have hratio : ∀ q ∈ OW, zeroRatio S k (C.toChain.stageMap 0 q) = Z.defFn k q :=
    fun q hq => by rw [C.zeroRatio_comp]; exact (hOWr q hq).2.symm
  refine ⟨OW ∩ Uk ∩ Kc.pieceᶜ ∩ Kc.edgePieceᶜ, {x | blockMarkerCLM
      (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.zeroTag k)) x ≠ 0}, fun _ x => -zeroRatio S k x,
    ((hOW.inter hUk).inter hSc.isOpen_compl).inter hPe.isOpen_compl,
    fun q hq => ⟨⟨⟨hfOW (hk hq), hfUk (hk hq)⟩, hfS q hq⟩, hfP q hq⟩,
    isOpen_ne_fun (blockMarkerCLM _).continuous continuous_const, ?_, ?_, ?_, ?_, ?_⟩
  · change blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.zeroTag k)) y ≠ 0
    intro h0
    rw [← hp₀y, C.blockMarker_comp] at h0
    have hr := (hOWr p₀ (hfOW (hk hp₀))).2
    rw [hdef p₀ hp₀, h0, div_zero] at hr
    norm_num at hr
  · intro f _
    refine ⟨(contDiffOn_zeroRatio S k).neg, ?_⟩
    change -zeroRatio S k y = 0
    rw [← hp₀y, hratio p₀ (hfOW (hk hp₀)), hdef p₀ hp₀, neg_zero]
  · rintro p ⟨hpX, ⟨⟨⟨hpOW, hpUk⟩, hpS⟩, hpP⟩⟩
    have hval : -zeroRatio S k (C.toChain.stageMap 0 p) ≤ 0 ↔ 0 ≤ Z.defFn k p := by
      rw [hratio p hpOW]
      exact neg_nonpos
    constructor
    · intro hpR f _
      exact hval.mpr (hUkM.subset ⟨hpR.1.1, hpUk⟩).1
    · intro h
      have hpM1 : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement := (hUkM.symm.subset ⟨hval.mp (h _ hkL), hpUk⟩).1
      have hpM2 : p ∈ Kc.M₂ := ⟨hpM1, fun hrel => hpS (relInterior_subset_right _ _ hrel)⟩
      exact ⟨hpM2, fun hrel => hpP (relInterior_subset_right _ _ hrel)⟩
  · rintro f hf p ⟨-, ⟨⟨⟨hpOW, -⟩, -⟩, -⟩⟩
    rw [hL f hf]
    change p ∈ C.toChain.actualZeroFace k ↔ -zeroRatio S k (C.toChain.stageMap 0 p) = 0
    rw [Z.face_eq k, hratio p hpOW, neg_eq_zero]
    rfl
  · intro p hp
    have : Subsingleton (circleLabelsAt Kc y) :=
      ⟨fun a b => Subtype.ext ((hL a.1 a.2).trans (hL b.1 b.2).symm)⟩
    have hpOW : p ∈ OW := hfOW (hk hp)
    have heq : (fun q => -zeroRatio S k (C.toChain.stageMap 0 q)) =ᶠ[𝓝 p]
        fun q => -Z.defFn k q :=
      Filter.eventually_of_mem (hOW.mem_nhds hpOW) fun q hq => by
        change -zeroRatio S k (C.toChain.stageMap 0 q) = -Z.defFn k q
        rw [hratio q hq]
    have hne : (mvfderiv W.model (fun q => -zeroRatio S k (C.toChain.stageMap 0 q)) p :
        TangentSpace W.model p →ₗ[ℝ] ℝ) ≠ 0 := by
      intro h0
      apply Z.defFn_regular k p (hdef p hp)
      ext v
      have h1 := congrArg (fun L => L v) h0
      have h2 : mvfderiv W.model (fun q => -zeroRatio S k (C.toChain.stageMap 0 q)) p v =
          mfderiv W.model 𝓘(ℝ, ℝ) (fun q => -Z.defFn k q) p v := by
        change mfderiv W.model 𝓘(ℝ, ℝ) _ p v = _
        rw [heq.mfderiv_eq]
        rfl
      simp only [LinearMap.zero_apply] at h1
      change mvfderiv W.model (fun q => -zeroRatio S k (C.toChain.stageMap 0 q)) p v = 0
        at h1
      rw [h2, show (fun q => -Z.defFn k q) = -Z.defFn k from rfl, mfderiv_neg] at h1
      exact neg_eq_zero.mp h1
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

namespace ZeroLocalModel

theorem zeroRatio_comp (h0 : Φ.stageTags 0 = Finset.univ)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier) :
    zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 p) =
      C.toChain.zeroCoord k p / C.toChain.zeroMarker k p - 2 / 5 := by
  rw [C.toChain.stageMap_zero_eq_E h0]
  rfl

end ZeroLocalModel

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

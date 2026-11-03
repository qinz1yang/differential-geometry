module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspBaseEquation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspExit
public import DifferentialGeometry.Topology.Maps.Proper.FibreNeighborhood
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFibreCollarCertificate

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

section Generic

variable {X Y : Type*} [TopologicalSpace X]

theorem exists_open_fibre_subset_of_proper [MetricSpace Y] {f : X → Y} {U : Set X}
    {Bs : Set Y} (hcont : ContinuousOn f U) (himg : f '' U = Bs)
    (hproper : ∀ Kc ⊆ Bs, IsCompact Kc → IsCompact (U ∩ f ⁻¹' Kc)) {N : Set X} (hN : IsOpen N)
    {y₀ : Y} (hy₀ : y₀ ∈ Bs) (hfib : U ∩ f ⁻¹' {y₀} ⊆ N) :
    ∃ O : Set Y, IsOpen O ∧ y₀ ∈ O ∧ ∀ q ∈ U, f q ∈ O → q ∈ N := by
  have hmaps : ∀ q ∈ U, f q ∈ Bs := fun q hq => himg ▸ mem_image_of_mem f hq
  let g : U → Bs := fun q => ⟨f q, hmaps q.1 q.2⟩
  have hgc : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
  have hgp : IsProperMap g := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hgc, fun K hK => ?_⟩
    have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hc := hproper _ (Subtype.coe_image_subset _ _) hK'
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hc using 1
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      exact ⟨q'.2, g q', hq', rfl⟩
    · rintro ⟨hqU, z, hzK, hz⟩
      refine ⟨⟨q, hqU⟩, ?_, rfl⟩
      have : g ⟨q, hqU⟩ = z := Subtype.ext hz.symm
      change g ⟨q, hqU⟩ ∈ K
      rw [this]
      exact hzK
  have hN' : IsOpen {q : U | (q : X) ∈ N} := hN.preimage continuous_subtype_val
  have hfib' : g ⁻¹' {⟨y₀, hy₀⟩} ⊆ {q : U | (q : X) ∈ N} := by
    rintro ⟨q, hqU⟩ hq
    exact hfib ⟨hqU, congrArg Subtype.val hq⟩
  obtain ⟨Osub, hOsub, hyOsub, hOsubN⟩ :=
    DifferentialGeometry.Topology.exists_isOpen_fibre_subset_of_isClosedMap
      hgp.isClosedMap hN' hfib'
  obtain ⟨O, hO, hOpre⟩ := isOpen_induced_iff.mp hOsub
  refine ⟨O, hO, ?_, ?_⟩
  · change (⟨y₀, hy₀⟩ : Bs) ∈ Subtype.val ⁻¹' O
    rw [hOpre]
    exact hyOsub
  · intro q hqU hqO
    have hqOsub : (⟨f q, hmaps q hqU⟩ : Bs) ∈ Osub := by
      rw [← hOpre]
      exact hqO
    have hgq : g ⟨q, hqU⟩ = ⟨f q, hmaps q hqU⟩ := Subtype.ext rfl
    exact hOsubN (by
      change g ⟨q, hqU⟩ ∈ Osub
      rw [hgq]
      exact hqOsub)

theorem relImage_iff_of_local_sublevel {f : X → Y} {U : Set X} {Bs : Set Y}
    (himg : f '' U = Bs) {A Cs M N : Set X} (hM : M = (interior (A ∪ Cs))ᶜ) (hN : IsOpen N)
    {F : X → ℝ} {φ : Y → ℝ} (hF : ContinuousOn F N) (hpb : ∀ q, φ (f q) = F q)
    (hcore : Cs ∩ N = {x | x ∈ N ∧ F x ≤ 0}) (hlev : {x | x ∈ N ∧ F x = 0} ⊆ M) {O : Set Y}
    (hO : ∀ q ∈ U, f q ∈ O → q ∈ N ∧ q ∉ A) {y : Y} (hy : y ∈ Bs ∩ O) :
    y ∈ f '' (M ∩ U) ↔ 0 ≤ φ y := by
  obtain ⟨hyB, hyO⟩ := hy
  constructor
  · rintro ⟨q, ⟨hqM, hqU⟩, rfl⟩
    rw [hpb]
    by_contra hneg
    push Not at hneg
    have hqN := (hO q hqU hyO).1
    have hopen : IsOpen {x | x ∈ N ∧ F x < 0} := hF.isOpen_inter_preimage hN isOpen_Iio
    have hsub : {x | x ∈ N ∧ F x < 0} ⊆ A ∪ Cs := fun x hx => Or.inr (by
      have h : x ∈ Cs ∩ N := by rw [hcore]; exact ⟨hx.1, hx.2.le⟩
      exact h.1)
    rw [hM] at hqM
    exact hqM (interior_maximal hsub hopen ⟨hqN, hneg⟩)
  · intro hφ
    rw [← himg] at hyB
    obtain ⟨q, hqU, rfl⟩ := hyB
    obtain ⟨hqN, hqA⟩ := hO q hqU hyO
    rw [hpb] at hφ
    refine ⟨q, ⟨?_, hqU⟩, rfl⟩
    rcases hφ.lt_or_eq with hpos | hzero
    · rw [hM]
      intro hint
      rcases interior_subset hint with hA | hC
      · exact hqA hA
      · have h : q ∈ Cs ∩ N := ⟨hC, hqN⟩
        rw [hcore] at h
        exact absurd h.2 (not_le.mpr hpos)
    · exact hlev ⟨hqN, hzero.symm⟩

end Generic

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

theorem removed_split (i : Fin S.boundaryCollar.cusp.count) :
    (⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores =
      ((⋃ k, C.toChain.actualZeroDomain k) ∪ ⋃ (j) (_ : j ≠ i), C.toChain.cuspCore j) ∪
        C.toChain.cuspCore i := by
  ext x
  simp only [BoundaryStageChain.cuspCores, mem_union, mem_iUnion]
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hji : j = i
      · exact Or.inr (hji ▸ hj)
      · exact Or.inl (Or.inr ⟨j, hji, hj⟩)
  · rintro ((h | ⟨j, -, hj⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj⟩
    · exact Or.inr ⟨i, h⟩

theorem cuspFront_subset_sep {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) {near : Set W.Carrier} {F : W.Carrier → ℝ}
    (hfront : C.toChain.cuspFront i = {x | x ∈ near ∧ F x = 0})
    (hcore : C.toChain.cuspCore i ∩ near = {x | x ∈ near ∧ F x ≤ 0}) :
    C.toChain.cuspFront i ⊆ near ∩ ((⋃ k, C.toChain.actualZeroDomain k) ∪
      ⋃ (j) (_ : j ≠ i), C.toChain.cuspCore j)ᶜ := by
  intro x hx
  have hx' : x ∈ near ∧ F x = 0 := by rw [hfront] at hx; exact hx
  have hxC : x ∈ C.toChain.cuspCore i := by
    have h : x ∈ C.toChain.cuspCore i ∩ near := by rw [hcore]; exact ⟨hx'.1, hx'.2.le⟩
    exact h.1
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  refine ⟨hx'.1, ?_⟩
  rintro (hZ | hCj)
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hZ
    exact disjoint_left.mp (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i k)
      hxC hk
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hCj
    obtain ⟨hji, hxj⟩ := mem_iUnion.mp hj
    exact disjoint_left.mp (hspec.pairwise_disjoint i j (Ne.symm hji)) hxC hxj

theorem isClosed_removed_sep {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    IsClosed ((⋃ k, C.toChain.actualZeroDomain k) ∪
      ⋃ (j) (_ : j ≠ i), C.toChain.cuspCore j) := by
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  exact (isClosed_iUnion_of_finite fun k => (Z.isCompact_domain k).isClosed).union
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      (hspec.compact_core j).isClosed)

theorem cuspFront_subset_M₁ {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    C.toChain.cuspFront i ⊆ C.toChain.zeroDomainCuspCoreInteriorComplement := by
  intro x hx
  have hfr : x ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := by
    rw [C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ]
    exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  have hcl : IsClosed C.toChain.zeroDomainCuspCoreInteriorComplement := isOpen_interior.isClosed_compl
  exact hcl.frontier_subset hfr

theorem slimBaseDomain_cuspEquation {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count)
    (hX : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty) :
    ∃ y₀ ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y₀ ∧ cuspBaseCLM i y₀ = 0 ∧
      ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
        y₀ ∈ O ∧ ∀ y ∈ Bs.base 2 ∩ O, (y ∈ Bs.slimBaseDomain ↔ 0 ≤ cuspBaseCLM i y) := by
  obtain ⟨y₀, hy₀, hH⟩ := C.cuspFront_eq_fibre_of_nonempty_inter_source WF hrd hrd4 hrdc hprem hθ i hX
  obtain ⟨near, -, hsm, -, hfront, hcore⟩ := C.cuspFnLink hrd hrd4 hrdc hprem hθ i
  have hsep := C.cuspFront_subset_sep hrd hrd4 hrdc hprem hθ i hfront hcore
  have hAcl := C.isClosed_removed_sep Z hrd hrd4 hrdc hprem hθ i
  obtain ⟨O, hO, hy₀O, hOsub⟩ := exists_open_fibre_subset_of_proper
    (C.contMDiff_stageMap 2).continuous.continuousOn (Bs.image_eq 2) (Bs.proper 2)
    (near.isOpen.inter hAcl.isOpen_compl) hy₀ (fun q hq => hsep (hH ▸ hq))
  have hzero : cuspBaseCLM i y₀ = 0 := by
    obtain ⟨p, hp, -⟩ := hX
    have hpf : p ∈ Bs.fibre 2 y₀ := hH ▸ hp
    have hpy : C.toChain.stageMap 2 p = y₀ := hpf.2
    rw [← hpy]
    exact C.cuspBase_front_zero 2 i hp
  have hM : C.toChain.zeroDomainCuspCoreInteriorComplement = (interior (((⋃ k, C.toChain.actualZeroDomain k) ∪
      ⋃ (j) (_ : j ≠ i), C.toChain.cuspCore j) ∪ C.toChain.cuspCore i))ᶜ := by
    unfold BoundaryStageChain.zeroDomainCuspCoreInteriorComplement
    rw [C.removed_split i]
  have hlev : {x | x ∈ near ∧ chainBoundaryU C.toChain.E i x -
      40 * chainBoundaryV C.toChain.E i x = 0} ⊆ C.toChain.zeroDomainCuspCoreInteriorComplement := by
    rw [← hfront]
    exact C.cuspFront_subset_M₁ Z hrd hrd4 hrdc hprem hθ i
  refine ⟨y₀, hy₀, hH, hzero, O, hO, hy₀O, fun y hy => ?_⟩
  exact relImage_iff_of_local_sublevel (Bs.image_eq 2) hM near.isOpen hsm.continuousOn
    (cuspBaseCLM_stageMap C.toChain 2 i) hcore hlev
    (fun q hq hqO => ⟨(hOsub q hq hqO).1, (hOsub q hq hqO).2⟩) hy

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

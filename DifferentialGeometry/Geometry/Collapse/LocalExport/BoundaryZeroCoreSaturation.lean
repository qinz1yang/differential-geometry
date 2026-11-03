module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlot
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCoresSat
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCorollaries
public import DifferentialGeometry.Geometry.Collapse.BoundaryRigidityEstimates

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

variable {X : Type*} [TopologicalSpace X]

theorem mem_interior_of_isPreconnected {A F Z : Set X} (hZ : IsPreconnected Z)
    (hfr : frontier A ⊆ F) (hFA : Disjoint F (interior A))
    (hsat : (Z ∩ F).Nonempty → Z ⊆ F) {p q : X} (hp : p ∈ Z) (hq : q ∈ Z)
    (hqA : q ∈ interior A) : p ∈ interior A := by
  have hZF : ¬ (Z ∩ F).Nonempty := fun h => Set.disjoint_left.mp hFA (hsat h hq) hqA
  have hcover : Z ⊆ interior A ∪ (closure A)ᶜ := by
    intro x hx
    by_cases hxi : x ∈ interior A
    · exact Or.inl hxi
    · refine Or.inr fun hxc => hZF ⟨x, hx, hfr ⟨hxc, hxi⟩⟩
  have hdisj : Disjoint (interior A) (closure A)ᶜ :=
    Set.disjoint_left.mpr fun x hx hxc => hxc (interior_subset.trans subset_closure hx)
  exact hZ.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj hcover
    ⟨q, hq, hqA⟩ hp

theorem isPreconnected_of_homeomorph {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {s : Set X} (e : s ≃ₜ Y) : IsPreconnected s := by
  have h := isPreconnected_range (f := fun y : Y => ((e.symm y : s) : X))
    (continuous_subtype_val.comp e.symm.continuous)
  have hr : range (fun y : Y => ((e.symm y : s) : X)) = s := by
    ext x
    refine ⟨fun ⟨y, hy⟩ => hy ▸ (e.symm y).2, fun hx => ⟨e ⟨x, hx⟩, ?_⟩⟩
    simp
  rwa [hr] at h

theorem frontier_iUnion_subset_of_finite {ι : Type*} [Finite ι] (P : ι → Set X) :
    frontier (⋃ i, P i) ⊆ ⋃ i, frontier (P i) := by
  intro x ⟨hxc, hxi⟩
  rw [closure_iUnion_of_finite] at hxc
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxc
  refine mem_iUnion.mpr ⟨i, hi, fun hint => hxi ?_⟩
  exact interior_mono (subset_iUnion P i) hint

theorem disjoint_iUnion_frontier_interior {ι : Type*} [Finite ι] (P : ι → Set X)
    (hcl : ∀ i, IsClosed (P i)) (hd : Pairwise (Disjoint on P)) :
    Disjoint (⋃ i, frontier (P i)) (interior (⋃ i, P i)) := by
  rw [Set.disjoint_left]
  intro x hx hxA
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
  have hxPj : x ∈ P j := (hcl j).frontier_subset hxj
  set U : Set X := interior (⋃ i, P i) ∩ (⋃ i ∈ ({j}ᶜ : Set ι), P i)ᶜ with hU
  have hcl' : IsClosed (⋃ i ∈ ({j}ᶜ : Set ι), P i) :=
    (Set.toFinite _).isClosed_biUnion fun i _ => hcl i
  have hUo : IsOpen U := isOpen_interior.inter hcl'.isOpen_compl
  have hxU : x ∈ U := by
    refine ⟨hxA, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro i hi hxi
    exact Set.disjoint_left.mp (hd (Ne.symm hi)) hxPj hxi
  have hUP : U ⊆ P j := by
    intro y ⟨hyA, hyo⟩
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (interior_subset hyA)
    by_contra hyj
    have hij : i ≠ j := fun h => hyj (h ▸ hyi)
    exact hyo (mem_biUnion (show i ∈ ({j}ᶜ : Set ι) from hij) hyi)
  exact hxj.2 (interior_maximal hUP hUo hxU)

end Topology

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem zeroTag_mem_stageTagsWithScale
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM) (k : S.ZeroIdx) (st : Fin 3) :
    S.zeroTag k ∈ (markerStageSlotsWithScale S).stageTags st := by
  fin_cases st
  · exact Finset.mem_univ _
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

namespace BoundaryStageChain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem slot_eq_of_stageMap_eq {st : Fin 3} {t : S.IntTag} (ht : t ∈ Φ.stageTags st)
    {p q : W.Carrier} (h : C.stageMap st q = C.stageMap st p) :
    C.E q (Sum.inl t) = C.E p (Sum.inl t) := by
  have h1 := congrArg (fun v : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
    v (Sum.inl t)) h
  simp only [BoundaryStageChain.stageMap] at h1
  change blockRestrict (Φ.stageTagsAug st) (C.E q) (Sum.inl t) =
    blockRestrict (Φ.stageTagsAug st) (C.E p) (Sum.inl t) at h1
  rwa [BoundaryInteriorSlots.stageTagsAug, blockRestrict_disjSum_inl ht,
    blockRestrict_disjSum_inl ht] at h1

def zeroFace (k : S.ZeroIdx) : Set W.Carrier :=
  {p | 9 / 10 * S.zeroRadius k ≤ (C.E p (Sum.inl (S.zeroTag k))).snd ∧
    ((C.E p (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 =
      2 / 5 * (C.E p (Sum.inl (S.zeroTag k))).snd}

def zeroSublevel (k : S.ZeroIdx) : Set W.Carrier :=
  {p | 9 / 10 * S.zeroRadius k ≤ (C.E p (Sum.inl (S.zeroTag k))).snd ∧
    ((C.E p (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 ≤
      2 / 5 * (C.E p (Sum.inl (S.zeroTag k))).snd}

theorem zeroFace_saturated {st : Fin 3} {k : S.ZeroIdx}
    (ht : S.zeroTag k ∈ Φ.stageTags st) {p q : W.Carrier} (hp : p ∈ C.zeroFace k)
    (h : C.stageMap st q = C.stageMap st p) : q ∈ C.zeroFace k := by
  have he := C.slot_eq_of_stageMap_eq ht h
  simp only [zeroFace, Set.mem_ofPred_eq] at hp ⊢
  rw [he]
  exact hp

theorem zeroSublevel_saturated {st : Fin 3} {k : S.ZeroIdx}
    (ht : S.zeroTag k ∈ Φ.stageTags st) {p q : W.Carrier} (hp : p ∈ C.zeroSublevel k)
    (h : C.stageMap st q = C.stageMap st p) : q ∈ C.zeroSublevel k := by
  have he := C.slot_eq_of_stageMap_eq ht h
  simp only [zeroSublevel, Set.mem_ofPred_eq] at hp ⊢
  rw [he]
  exact hp

theorem zero_base_function {st : Fin 3} {k : S.ZeroIdx}
    (ht : S.zeroTag k ∈ Φ.stageTags st) (p : W.Carrier) :
    ((C.stageMap st p (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 /
        (C.stageMap st p (Sum.inl (S.zeroTag k))).snd - 2 / 5 =
      ((C.E p (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 /
        (C.E p (Sum.inl (S.zeroTag k))).snd - 2 / 5 := by
  change ((blockRestrict (Φ.stageTagsAug st) (C.E p) (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 /
        (blockRestrict (Φ.stageTagsAug st) (C.E p) (Sum.inl (S.zeroTag k))).snd - 2 / 5 = _
  rw [BoundaryInteriorSlots.stageTagsAug, blockRestrict_disjSum_inl ht]

end BoundaryStageChain

namespace BoundaryInitialCoresSpec

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryStageBases C}

theorem isPreconnected_fibre (WF : BoundaryWholeFiberSpec C Bs) {st : Fin 3} (hst : st ≠ 1)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)} (hy : y ∈ Bs.base st) :
    IsPreconnected (Bs.fibre st y) := by
  fin_cases st
  · obtain ⟨e⟩ := WF.circle_fibre y hy
    exact isPreconnected_of_homeomorph e
  · exact absurd rfl hst
  · obtain ⟨e⟩ := WF.slim_fibre y hy
    exact isPreconnected_of_homeomorph e

def toSat_of_frontier (ZC : BoundaryInitialCoresSpec C) (WF : BoundaryWholeFiberSpec C Bs)
    (F : Set W.Carrier) (hfr : frontier ((⋃ k, ZC.core k) ∪ C.cuspCores) ⊆ F)
    (hFA : Disjoint F (interior ((⋃ k, ZC.core k) ∪ C.cuspCores)))
    (hFsat : ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
      C.stageMap st q = C.stageMap st p → p ∈ F → q ∈ F) :
    BoundaryInitialCoresSpecSat C Bs where
  toBoundaryInitialCoresSpec := ZC
  face_saturated := fun st hst p hp q hq hpq hpA hqA => by
    have hy : C.stageMap st p ∈ Bs.base st := Bs.image_eq st ▸ mem_image_of_mem _ hp
    have hZ := isPreconnected_fibre WF hst hy
    refine hpA (mem_interior_of_isPreconnected hZ hfr hFA ?_ ⟨hp, rfl⟩ ⟨hq, hpq⟩ hqA)
    rintro ⟨r, ⟨hrX, hr⟩, hrF⟩ x ⟨hxX, hx⟩
    exact hFsat st hst r hrX x hxX (hx.trans hr.symm) hrF

theorem toSat_of_frontier_toSpec (ZC : BoundaryInitialCoresSpec C)
    (WF : BoundaryWholeFiberSpec C Bs) (F : Set W.Carrier)
    (hfr : frontier ((⋃ k, ZC.core k) ∪ C.cuspCores) ⊆ F)
    (hFA : Disjoint F (interior ((⋃ k, ZC.core k) ∪ C.cuspCores)))
    (hFsat : ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
      C.stageMap st q = C.stageMap st p → p ∈ F → q ∈ F) :
    (ZC.toSat_of_frontier WF F hfr hFA hFsat).toBoundaryInitialCoresSpec = ZC :=
  rfl

def toSat_of_faces (ZC : BoundaryInitialCoresSpec C) (WF : BoundaryWholeFiberSpec C Bs)
    (idx : Fin ZC.count → S.ZeroIdx)
    (hZF : ∀ k, frontier (ZC.core k) = C.zeroFace (idx k))
    (hCF : ∀ i, frontier (C.cuspCore i) = C.cuspFront i)
    (hCcl : ∀ i, IsClosed (C.cuspCore i))
    (hZC : ∀ k i, Disjoint (ZC.core k) (C.cuspCore i))
    (hCC : Pairwise (Disjoint on C.cuspCore))
    (htags : ∀ k st, S.zeroTag (idx k) ∈ Φ.stageTags st) :
    BoundaryInitialCoresSpecSat C Bs :=
  ZC.toSat_of_frontier WF (⋃ j, frontier (Sum.elim ZC.core C.cuspCore j))
    (by
      have h := frontier_iUnion_subset_of_finite (Sum.elim ZC.core C.cuspCore)
      rwa [Set.iUnion_sum] at h)
    (by
      have h := disjoint_iUnion_frontier_interior (Sum.elim ZC.core C.cuspCore)
        (fun j => by
          rcases j with k | i
          · exact (ZC.isCompact_core k).isClosed
          · exact hCcl i)
        (by
          rintro (k | i) (k' | i') hne
          · exact ZC.pairwise_disjoint (fun h => hne (congrArg Sum.inl h))
          · exact hZC k i'
          · exact (hZC k' i).symm
          · exact hCC (fun h => hne (congrArg Sum.inr h)))
      have hA : (⋃ j, Sum.elim ZC.core C.cuspCore j) =
          (⋃ k, ZC.core k) ∪ C.cuspCores := Set.iUnion_sum
      rwa [hA] at h)
    (fun st _ p _ q _ hpq hp => by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rcases j with k | i
      · change q ∈ frontier (ZC.core k)
        change p ∈ frontier (ZC.core k) at hj
        rw [hZF] at hj ⊢
        exact C.zeroFace_saturated (htags k st) hj hpq
      · change q ∈ frontier (C.cuspCore i)
        change p ∈ frontier (C.cuspCore i) at hj
        rw [hCF] at hj ⊢
        exact C.cuspFront_saturated st i hj hpq)

end BoundaryInitialCoresSpec

def BoundaryInitialCoresSpec.toSat_of_faces_actualSlots
    {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM} {D : BoundaryAugmentedData S (markerStageSlotsWithScale S)} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryStageBases C}
    (ZC : BoundaryInitialCoresSpec C)
    (WF : BoundaryWholeFiberSpec C Bs) (idx : Fin ZC.count → S.ZeroIdx)
    (hZF : ∀ k, frontier (ZC.core k) = C.zeroFace (idx k))
    (hCF : ∀ i, frontier (C.cuspCore i) = C.cuspFront i)
    (hCcl : ∀ i, IsClosed (C.cuspCore i))
    (hZC : ∀ k i, Disjoint (ZC.core k) (C.cuspCore i))
    (hCC : Pairwise (Disjoint on C.cuspCore)) : BoundaryInitialCoresSpecSat C Bs :=
  ZC.toSat_of_faces WF idx hZF hCF hCcl hZC hCC fun k st =>
    zeroTag_mem_stageTagsWithScale S (idx k) st

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlot
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCoresSat
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceInhabitants
public import DifferentialGeometry.Geometry.Collapse.BoundaryRigidityEstimates
public import DifferentialGeometry.Topology.Connected.Frontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold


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
  change DifferentialGeometry.Geometry.Metric.blockRestrict (Φ.stageTagsAug st) (C.E q) (Sum.inl t) =
    DifferentialGeometry.Geometry.Metric.blockRestrict (Φ.stageTagsAug st) (C.E p) (Sum.inl t) at h1
  rwa [BoundaryInteriorSlots.stageTagsAug, DifferentialGeometry.Geometry.Metric.BlockMap.blockRestrict_disjSum_inl ht,
    DifferentialGeometry.Geometry.Metric.BlockMap.blockRestrict_disjSum_inl ht] at h1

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
  change ((DifferentialGeometry.Geometry.Metric.blockRestrict (Φ.stageTagsAug st) (C.E p) (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 /
        (DifferentialGeometry.Geometry.Metric.blockRestrict (Φ.stageTagsAug st) (C.E p) (Sum.inl (S.zeroTag k))).snd - 2 / 5 = _
  rw [BoundaryInteriorSlots.stageTagsAug, DifferentialGeometry.Geometry.Metric.BlockMap.blockRestrict_disjSum_inl ht]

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
    exact DifferentialGeometry.Topology.isPreconnected_of_homeomorph e
  · exact absurd rfl hst
  · obtain ⟨e⟩ := WF.slim_fibre y hy
    exact DifferentialGeometry.Topology.isPreconnected_of_homeomorph e

def toSatOfFrontier (ZC : BoundaryInitialCoresSpec C) (WF : BoundaryWholeFiberSpec C Bs)
    (F : Set W.Carrier) (hfr : frontier ((⋃ k, ZC.core k) ∪ C.cuspCores) ⊆ F)
    (hFA : Disjoint F (interior ((⋃ k, ZC.core k) ∪ C.cuspCores)))
    (hFsat : ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
      C.stageMap st q = C.stageMap st p → p ∈ F → q ∈ F) :
    BoundaryInitialCoresSpecSat C Bs where
  toBoundaryInitialCoresSpec := ZC
  face_saturated := fun st hst p hp q hq hpq hpA hqA => by
    have hy : C.stageMap st p ∈ Bs.base st := Bs.image_eq st ▸ mem_image_of_mem _ hp
    have hZ := isPreconnected_fibre WF hst hy
    refine hpA (DifferentialGeometry.Topology.mem_interior_of_isPreconnected hZ hfr hFA ?_ ⟨hp, rfl⟩ ⟨hq, hpq⟩ hqA)
    rintro ⟨r, ⟨hrX, hr⟩, hrF⟩ x ⟨hxX, hx⟩
    exact hFsat st hst r hrX x hxX (hx.trans hr.symm) hrF

theorem toSatOfFrontier_toSpec (ZC : BoundaryInitialCoresSpec C)
    (WF : BoundaryWholeFiberSpec C Bs) (F : Set W.Carrier)
    (hfr : frontier ((⋃ k, ZC.core k) ∪ C.cuspCores) ⊆ F)
    (hFA : Disjoint F (interior ((⋃ k, ZC.core k) ∪ C.cuspCores)))
    (hFsat : ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
      C.stageMap st q = C.stageMap st p → p ∈ F → q ∈ F) :
    (ZC.toSatOfFrontier WF F hfr hFA hFsat).toBoundaryInitialCoresSpec = ZC :=
  rfl

def toSatOfFaces (ZC : BoundaryInitialCoresSpec C) (WF : BoundaryWholeFiberSpec C Bs)
    (idx : Fin ZC.count → S.ZeroIdx)
    (hZF : ∀ k, frontier (ZC.core k) = C.zeroFace (idx k))
    (hCF : ∀ i, frontier (C.cuspCore i) = C.cuspFront i)
    (hCcl : ∀ i, IsClosed (C.cuspCore i))
    (hZC : ∀ k i, Disjoint (ZC.core k) (C.cuspCore i))
    (hCC : Pairwise (Disjoint on C.cuspCore))
    (htags : ∀ k st, S.zeroTag (idx k) ∈ Φ.stageTags st) :
    BoundaryInitialCoresSpecSat C Bs :=
  ZC.toSatOfFrontier WF (⋃ j, frontier (Sum.elim ZC.core C.cuspCore j))
    (by
      have h := DifferentialGeometry.Topology.frontier_iUnion_subset_of_finite (Sum.elim ZC.core C.cuspCore)
      rwa [Set.iUnion_sum] at h)
    (by
      have h := DifferentialGeometry.Topology.disjoint_iUnion_frontier_interior (Sum.elim ZC.core C.cuspCore)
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

def BoundaryInitialCoresSpec.toSatOfFacesMarkerStageSlotsWithScale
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
  ZC.toSatOfFaces WF idx hZF hCF hCcl hZC hCC fun k st =>
    zeroTag_mem_stageTagsWithScale S (idx k) st

end DifferentialGeometry.Geometry.Collapse

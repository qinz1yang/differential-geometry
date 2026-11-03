module

public import DifferentialGeometry.Topology.OpenPartialHomeomorph.CollarAdvance
public import DifferentialGeometry.Topology.Manifold.CylinderSlabBoundary
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all DifferentialGeometry.Topology.Manifold.CylinderSlabBoundary

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (slab_boundary_chart)

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem CompactDomain.exists_union_cylinder_slab
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
    (K : CompactDomain M) {c : ℝ} (hc : 0 < c) {U : Set M}
    {F : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ThreeSpaceModel (Sphere 2 × ℝ) M ∞}
    (hsrc : Set.univ ×ˢ Set.Icc (0 : ℝ) c ⊆ F.source)
    (hzero : F '' (Set.univ ×ˢ ({0} : Set ℝ)) = frontier K.carrier)
    (hside : ∀ z t, t ∈ Set.Ioo (0 : ℝ) c → F (z, t) ∉ K.carrier)
    (hU : K.carrier ∪ F '' (Set.univ ×ˢ Set.Icc (0 : ℝ) c) ⊆ U) :
    ∃ L : CompactDomain M,
      L.carrier = K.carrier ∪ F '' (Set.univ ×ˢ Set.Icc (0 : ℝ) c) ∧
      K.carrier ⊆ interior L.carrier ∧
      frontier L.carrier = Set.range (fun z : Sphere 2 => F (z, c)) ∧
      L.carrier ⊆ U := by
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  let A := F.toOpenPartialHomeomorph
  let B : Set M := A '' (Set.univ ×ˢ Set.Icc (0 : ℝ) c)
  let L : Set M := A '' (Set.univ ×ˢ ({0} : Set ℝ))
  have hsource : Set.univ ×ˢ Set.Icc (0 : ℝ) c ⊆ A.source := by
    simpa only [A, PartialDiffeomorph.toOpenPartialHomeomorph] using hsrc
  have hzeroA : L = frontier K.carrier := by
    simpa only [L, A, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using hzero
  have hsideA : ∀ z t, t ∈ Set.Ioo (0 : ℝ) c → A (z, t) ∉ K.carrier := by
    intro z t ht
    simpa only [A, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using hside z t ht
  have hUA : K.carrier ∪ B ⊆ U := by
    simpa only [B, A, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using hU
  have hBc : IsCompact B := by
    exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (A.continuousOn.mono hsource)
  have hBconn : IsConnected B := by
    exact (isConnected_univ.prod
      ((convex_Icc (0 : ℝ) c).isConnected ⟨0, le_rfl, hc.le⟩)).image A
      (A.continuousOn.mono hsource)
  have hfrontK : frontier K.carrier = L ∪ ∅ := by
    rw [hzeroA, union_empty]
  let q : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
  have hqmem : (q, c / 2) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) c :=
    ⟨mem_univ _, half_pos hc, half_lt_self hc⟩
  have hqnot : A (q, c / 2) ∉ K.carrier := hsideA q (c / 2) ⟨half_pos hc, half_lt_self hc⟩
  have hseed : (A '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) c) ∩ K.carrierᶜ).Nonempty := by
    refine ⟨A (q, c / 2), ?_, hqnot⟩
    exact ⟨(q, c / 2), hqmem, rfl⟩
  obtain ⟨hinter, hregular, hfrontier⟩ :=
    A.closed_cylinder_advance hc hsource K.regular_closed isClosed_empty hfrontK
      (disjoint_empty _).symm hseed
  have hBint : interior B = A '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) c) := by
    change interior (A '' (Set.univ ×ˢ Set.Icc (0 : ℝ) c)) = _
    rw [← A.image_interior_of_subset_source hsource, interior_prod_eq, interior_univ,
      interior_Icc]
  have hdisj : Disjoint (interior B) (interior K.carrier) := by
    rw [hBint]
    apply disjoint_left.mpr
    rintro x ⟨⟨z, t⟩, hz, rfl⟩ hx
    exact hsideA z t hz.2 (interior_subset hx)
  have hlowerK : L ⊆ K.carrier := by
    intro x hx
    exact K.compact.isClosed.frontier_subset (hzeroA.symm ▸ hx)
  have hfill : L ⊆ interior (B ∪ K.carrier) := by
    apply A.image_lower_boundary_subset_interior_union hc hsource K.regular_closed
      isClosed_empty hdisj hlowerK
    · change frontier K.carrier ⊆ L ∪ ∅
      rw [hzeroA]
      intro y hy
      exact Or.inl hy
    · exact disjoint_empty L
  have hmeet : (K.carrier ∩ B).Nonempty := by
    refine ⟨A (q, 0), ?_, ?_⟩
    · have hL : A (q, 0) ∈ L := ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
      exact K.compact.isClosed.frontier_subset (hzeroA.symm ▸ hL)
    · exact ⟨(q, 0), ⟨mem_univ _, le_rfl, hc.le⟩, rfl⟩
  have hKint : K.carrier ⊆ interior (K.carrier ∪ B) := by
    intro y hy
    by_cases hytop : y ∈ interior K.carrier
    · exact interior_mono subset_union_left hytop
    · have hyfront : y ∈ frontier K.carrier := ⟨subset_closure hy, hytop⟩
      have hyfill : y ∈ interior (B ∪ K.carrier) := hfill (hzeroA.symm ▸ hyfront)
      simpa only [union_comm] using hyfill
  have hVc : IsCompact (K.carrier ∪ B) := K.compact.union hBc
  have hVconn : IsConnected (K.carrier ∪ B) := K.connected.union hmeet hBconn
  have hVreg : closure (interior (K.carrier ∪ B)) = K.carrier ∪ B := by
    simpa only [union_comm] using hregular
  have hfrontier' : frontier (K.carrier ∪ B) = ∅ ∪ A '' (Set.univ ×ˢ ({c} : Set ℝ)) := by
    simpa only [B, union_comm] using hfrontier
  have hVfront : frontier (K.carrier ∪ B) = Set.range (fun z : Sphere 2 => A (z, c)) := by
    rw [hfrontier', empty_union]
    ext y
    constructor
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, rfl⟩
      exact ⟨z, by rw [show t = c from ht]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, c), ⟨mem_univ _, rfl⟩, rfl⟩
  refine ⟨{ carrier := K.carrier ∪ B
            compact := hVc
            connected := hVconn
            regular_closed := hVreg
            boundary_chart := ?_ }, ?_, hKint, ?_, ?_⟩
  · intro y hy
    rw [hVfront] at hy
    obtain ⟨z, rfl⟩ := hy
    have hnotK : A (z, c) ∉ K.carrier := by
      intro hyK
      have hmem : A (z, c) ∈ B ∩ K.carrier :=
        ⟨⟨(z, c), ⟨mem_univ _, hc.le, le_rfl⟩, rfl⟩, hyK⟩
      rw [hinter] at hmem
      obtain ⟨⟨w, t⟩, ht, heq⟩ := hmem
      have ht0 : t = 0 := ht.2
      have hsrc0 : (w, t) ∈ A.source := hsource ⟨mem_univ _, ht0.symm ▸ le_rfl, ht0.symm ▸ hc.le⟩
      have hsrc1 : (z, c) ∈ A.source := hsource ⟨mem_univ _, hc.le, le_rfl⟩
      have heq' : (z, c) = (w, t) := A.injOn hsrc1 hsrc0 heq.symm
      have hc0 : c = 0 := (congrArg Prod.snd heq').trans ht0
      exact hc.ne' hc0
    obtain ⟨G, hGs, hG0, hGside⟩ := slab_boundary_chart F hc hsrc z
    let G' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict G K.carrierᶜ
      K.compact.isClosed.isOpen_compl
    refine ⟨G', ⟨hGs, hnotK⟩, hG0, ?_⟩
    intro x hx
    have hxG : x ∈ G.source := hx.1
    have hxK : x ∉ K.carrier := hx.2
    have hxB : x ∈ B ↔ (G x) 0 ≤ 0 := by
      simpa only [B, A, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using hGside x hxG
    rw [mem_union]
    simp only [hxK, false_or]
    exact hxB
  · simp only [B, A, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  · simpa only [A, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  · simpa only [B, A, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using hUA

end DifferentialGeometry.Geometry.Neck

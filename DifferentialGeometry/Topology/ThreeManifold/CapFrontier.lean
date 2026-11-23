module

public import DifferentialGeometry.Topology.ThreeManifold.CoreComponentGeometry
public import DifferentialGeometry.Topology.ThreeManifold.CutCapIncidence

public import Mathlib.Topology.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.SetNotation
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Filter.Basic

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallSource
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapSphereFilling
public import DifferentialGeometry.Topology.ThreeManifold.SphereInsideBall

@[expose] public section

section CoreComponentBoundary

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

include C in
theorem exists_boundarySphere_mem_coreComponent_or_image_eq_connectedComponent
    (x : T.core) :
    (∃ (b : T.Boundary) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      T.coreBoundarySphere b q ∈ connectedComponent x) ∨
      Subtype.val '' connectedComponent x = connectedComponent x.val := by
  classical
  by_cases h : ∃ (b : T.Boundary) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      T.coreBoundarySphere b q ∈ connectedComponent x
  · exact Or.inl h
  right
  obtain ⟨_, hconn, _, _, hfront⟩ := C.coreComponent_geometry x
  have hfrontempty : frontier (Subtype.val '' connectedComponent x) = ∅ := by
    rw [hfront]
    apply iUnion_eq_empty.mpr
    intro b
    exact (h ⟨b.val, b.property⟩).elim
  have hcl := isClopen_iff_frontier_eq_empty.mpr hfrontempty
  have hx : x.val ∈ Subtype.val '' connectedComponent x :=
    ⟨x, mem_connectedComponent, rfl⟩
  exact Subset.antisymm (hconn.isPreconnected.subset_connectedComponent hx)
    (hcl.connectedComponent_subset hx)

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem exists_boundarySphere_mem_coreComponent_or_cutIndices_eq_empty
    (x : E.tubes.core) :
    (∃ (b : E.tubes.Boundary) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      E.tubes.coreBoundarySphere b q ∈ connectedComponent x) ∨
      E.cutIndices (ConnectedComponents.mk x.val) = ∅ := by
  rcases E.capping.exists_boundarySphere_mem_coreComponent_or_image_eq_connectedComponent x with h | h
  · exact Or.inl h
  right
  have hcore : connectedComponent x.val ⊆ E.tubes.core := by
    rw [← h]
    rintro z ⟨y, _, rfl⟩
    exact y.property
  apply (E.cutIndices_eq_empty_iff _).mpr
  rintro j ⟨q, hq⟩
  let q₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-2 : ℝ) 2 :=
    (q₀, ⟨0, by norm_num⟩)
  have hzcomp : E.tubes.tube j z ∈ connectedComponent x.val := by
    have htube := (E.tubes.isPreconnected_range_tube j).subset_connectedComponent
      (mem_range_self q) (mem_range_self z)
    rw [ClosedOrientedManifold.componentSet_mk] at hq
    rwa [← connectedComponent_eq hq] at htube
  exact hcore hzcomp (mem_iUnion.mpr ⟨j, z, by norm_num [z], rfl⟩)

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

end CoreComponentBoundary

section FiniteSphereFrontier

open Set Function

namespace DifferentialGeometry.Topology.ThreeManifold

theorem exists_frontier_reduction_of_cap_filling
    {M : Type*} [TopologicalSpace M]
    {ι : Type*} (alive : Finset ι) (sphere : ι → Set M)
    (hsphere_closed : ∀ j ∈ alive, IsClosed (sphere j))
    (hdisjoint : (alive : Set ι).Pairwise (Disjoint on sphere))
    (i : ι) (hi : i ∈ alive) {U : Set M}
    {W : Set M} (hcompact : IsCompact W)
    (hfront : frontier W = ⋃ j ∈ alive, sphere j)
    (hcap : ∀ R : Set M, IsClosed R → frontier W = sphere i ∪ R →
      Disjoint (sphere i) R →
      ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
        frontier K = sphere i ∧ K ⊆ interior U ∧
        (W ⊆ K ∨ K ∩ W = sphere i ∧ closure (interior (W ∪ K)) = W ∪ K ∧
          frontier (W ∪ K) = R ∧ sphere i ⊆ interior (W ∪ K))) :
    ∃ V K : Set M, ∃ next : Finset ι,
      IsCompact V ∧ closure (interior V) = V ∧ W ⊆ V ∧
      IsCompact K ∧ closure (interior K) = K ∧ K ⊆ interior U ∧
      frontier K = sphere i ∧
      frontier V = ⋃ j ∈ next, sphere j ∧
      next ⊆ alive ∧ next.card ≤ alive.card ∧
      (1 < alive.card → next.card < alive.card) ∧
      ((V = K ∧ next = {i}) ∨
        (V = W ∪ K ∧ (next : Set ι) = (alive : Set ι) \ {i} ∧
          K ∩ W = sphere i ∧ sphere i ⊆ interior V ∧ next.card < alive.card)) := by
  classical
  let R : Set M := ⋃ j ∈ alive.erase i, sphere j
  have hRclosed : IsClosed R := by
    apply Set.Finite.isClosed_biUnion (alive.erase i).finite_toSet
    intro j hj
    exact hsphere_closed j (Finset.mem_of_mem_erase hj)
  have hfront' : frontier W = sphere i ∪ R := by
    rw [hfront]
    ext x
    simp only [R, mem_union, mem_iUnion, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, hx⟩
      by_cases hji : j = i
      · subst j
        exact Or.inl hx
      · exact Or.inr ⟨j, ⟨hji, hj⟩, hx⟩
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact ⟨i, hi, hx⟩
      · exact ⟨j, hj.2, hx⟩
  have hdis : Disjoint (sphere i) R := by
    apply disjoint_iUnion_right.mpr
    intro j
    apply disjoint_iUnion_right.mpr
    intro hj
    exact hdisjoint hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  obtain ⟨K, hK, hKr, hKf, hKin, hcases⟩ := hcap R hRclosed hfront' hdis
  rcases hcases with hsub | ⟨hinter, hreg, hfrontV, hfill⟩
  · refine ⟨K, K, {i}, hK, hKr, hsub, hK, hKr, hKin, hKf, ?_, ?_, ?_, ?_,
      Or.inl ⟨rfl, rfl⟩⟩
    · simpa using hKf
    · exact Finset.singleton_subset_iff.mpr hi
    · simpa only [Finset.card_singleton] using Finset.one_le_card.mpr ⟨i, hi⟩
    · simpa only [Finset.card_singleton] using fun h : 1 < alive.card => h
  · have hlt : (alive.erase i).card < alive.card := Finset.card_erase_lt_of_mem hi
    refine ⟨W ∪ K, K, alive.erase i, hcompact.union hK, hreg, subset_union_left,
      hK, hKr, hKin, hKf, hfrontV, Finset.erase_subset _ _, hlt.le, fun _ => hlt,
      Or.inr ⟨rfl, by ext j; simp [and_comm], hinter, hfill, hlt⟩⟩

end DifferentialGeometry.Topology.ThreeManifold

end FiniteSphereFrontier

section SphereFilling

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

theorem CapCore.exists_cap_core_side_of_sphere_embedding
    {U : Set M} (cap : CapCore U)
    (e : Sphere 2 → M) (he : IsSmoothEmbedding SphereModel Topology.Manifold.ThreeSpaceModel ∞ e)
    (hinside : range e ⊆ interior U) :
    ∃ K : Set M, Nonempty (CapCore K) ∧ IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range e ∧ K ⊆ interior U := by
  cases cap with
  | ball C hC hcore =>
    have hCint : C '' Metric.ball (0 : ThreeSpace) 1 = interior U := by
      have h := C.toOpenPartialHomeomorph.image_interior_of_subset_source hC
      change C '' interior (closedBall (0 : ThreeSpace) 1) =
        interior (C '' closedBall (0 : ThreeSpace) 1) at h
      rw [interior_closedBall _ one_ne_zero, hcore] at h
      exact h
    obtain ⟨B, hB, hBs, hBin⟩ :=
      DifferentialGeometry.Topology.ThreeManifold.exists_ball_chart_inside_ball_of_sphere_embedding
        C hC e he (hinside.trans (le_of_eq hCint.symm))
    have hcompact : IsCompact (B '' closedBall (0 : ThreeSpace) 1) :=
      (isCompact_closedBall _ _).image_of_continuousOn (B.contMDiffOn_toFun.continuousOn.mono hB)
    refine ⟨B '' closedBall (0 : ThreeSpace) 1, ⟨CapCore.ball B hB rfl⟩, hcompact, ?_, ?_,
      hBin.trans (le_of_eq hCint)⟩
    · apply B.toOpenPartialHomeomorph.closure_interior_image_of_subset_source hB _ hcompact.isClosed
      rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
    · rw [← B.image_frontier_of_isCompact (isCompact_closedBall _ _) hB,
        frontier_closedBall _ one_ne_zero, hBs]
  | projective Z pr C hC F hF hcore =>
    have hp : IsLocalDiffeomorph (𝓡 3) Topology.Manifold.ThreeSpaceModel ∞ pr.quotient :=
      DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
        pr.quotient pr.smooth (fun x => (pr.local_diffeo x).injective) rfl
    have hC1 : closedBall (0 : ThreeSpace) 1 ⊆ C.source :=
      (_root_.Metric.closedBall_subset_closedBall (show (1 : ℝ) ≤ 2 from one_le_two)).trans hC
    obtain ⟨K, B, hB, _, hmodel, hcompact, hreg, hfront, hsubset⟩ :=
      DifferentialGeometry.Topology.ThreeManifold.exists_compact_side_inside_projective_cap_of_sphere_embedding
        pr.quotient hp pr.onto pr.fibers C F hC1 hF e he
          (hinside.trans (le_of_eq (congrArg interior hcore.symm)))
    refine ⟨K, ?_, hcompact, hreg, hfront,
      hsubset.trans (le_of_eq (congrArg interior hcore))⟩
    rcases hmodel with ⟨hK, havoid⟩ | ⟨hK, havoid⟩
    · have hBF : B '' closedBall (0 : ThreeSpace) 1 ⊆ F.source := by
        intro x hx
        apply hF
        intro h
        exact havoid hx (image_mono ball_subset_closedBall h)
      let B' := B.trans F
      have hB' : closedBall (0 : ThreeSpace) 1 ⊆ B'.source :=
        fun x hx => ⟨hB hx, hBF (mem_image_of_mem B hx)⟩
      refine ⟨CapCore.ball B' hB' ?_⟩
      change (F ∘ B) '' closedBall (0 : ThreeSpace) 1 = K
      rw [Set.image_comp, ← hK]
    · obtain ⟨B', hB', _, hBo, _, _⟩ :=
        PartialDiffeomorph.exists_closedBall_subset_source_of_unit_closedBall B hB 2
      have hBF : (B' '' Metric.ball (0 : ThreeSpace) 1)ᶜ ⊆ F.source := by
        rw [hBo]
        intro x hx
        apply hF
        intro h
        exact havoid hx (image_mono ball_subset_closedBall h)
      refine ⟨CapCore.projective Z pr B' hB' F hBF ?_⟩
      rw [hBo, ← hK]

end DifferentialGeometry.Geometry.Neck

end

end SphereFilling

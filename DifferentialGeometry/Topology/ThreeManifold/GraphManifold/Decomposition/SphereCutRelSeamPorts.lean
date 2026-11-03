module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreCollarAvoidance

@[expose] public section

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem isClosed_of_openPartition {X : Type*} [TopologicalSpace X] {m : ℕ} {O : Fin m → Set X}
    (hOo : ∀ j, IsOpen (O j)) (hOd : Pairwise (Disjoint on O)) (hOc : ∀ x, ∃ j, x ∈ O j)
    (j : Fin m) : IsClosed (O j) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨j', hj'⟩ := hOc x
  have hne : j' ≠ j := fun h => hx (h ▸ hj')
  exact ⟨O j', fun y hy hyj => disjoint_left.mp (hOd hne) hy hyj, hOo j', hj'⟩

theorem eq_of_mem_openPartition {X : Type*} {m : ℕ} {O : Fin m → Set X}
    (hOd : Pairwise (Disjoint on O)) {x : X} {j j' : Fin m} (hj : x ∈ O j) (hj' : x ∈ O j') :
    j = j' := by
  by_contra hne
  exact disjoint_left.mp (hOd hne) hj hj'

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {C : CompactCarrier.{u}} {n : ℕ} (R : BoundaryTori C n)

theorem exists_partitionOwner {m : ℕ} {O : Fin m → Set C.Carrier} (hOo : ∀ j, IsOpen (O j))
    (hOd : Pairwise (Disjoint on O)) (hOc : ∀ x, ∃ j, x ∈ O j) :
    ∃ o : Fin n → Fin m, ∀ i p, p ∈ halfCollarSource → R.collar i p ∈ O (o i) := by
  have h : ∀ i, ∃ j, ∀ p, p ∈ halfCollarSource → R.collar i p ∈ O j := by
    intro i
    let τ₀ : Torus := (1, 1)
    obtain ⟨j, hj⟩ := hOc (R.collar i (τ₀, halfZero))
    refine ⟨j, fun p hp => ?_⟩
    have hc : ContinuousOn (R.collar i) halfCollarSource := by
      rw [← R.source_eq i]
      exact (R.collar i).contMDiffOn.continuousOn
    have hcon := isPreconnected_halfCollarSource.image _ hc
    have hsub := hcon.subset_isClopen ⟨isClosed_of_openPartition hOo hOd hOc j, hOo j⟩
      ⟨_, ⟨(τ₀, halfZero), zero_mem_halfCollarSource τ₀, rfl⟩, hj⟩
    exact hsub ⟨p, hp, rfl⟩
  choose o ho using h
  exact ⟨o, ho⟩

theorem shrink_collar_map {D : CompactCarrier.{u}} (E : BoundaryTori D n) (g : C.Carrier → D.Carrier)
    (s : Set C.Carrier)
    (hg : ∀ i p, p ∈ halfCollarSource → R.collar i p ∈ s → g (R.collar i p) = E.collar i p)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (i : Fin n) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) (hs : (R.shrink hδ hδ1).collar i p ∈ s) :
    g ((R.shrink hδ hδ1).collar i p) = (E.shrink hδ hδ1).collar i p := by
  rw [R.shrink_collar_apply hδ hδ1 i p] at hs ⊢
  rw [E.shrink_collar_apply hδ hδ1 i p]
  exact hg i (p.1, halfSpaceScale hδ p.2) (halfSpaceScale_mem hδ hδ1 hp) hs

theorem exists_shrink_zero_of_mem_image {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : C.Carrier}
    (hx : x ∈ R.image) : ∃ i τ, x = (R.shrink hδ hδ1).collar i (τ, halfZero) := by
  obtain ⟨i, τ, hτ⟩ := mem_iUnion.mp hx
  refine ⟨i, τ, ?_⟩
  rw [← hτ, ← R.shrink_torusMap hδ hδ1]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_portShrink {C : CompactCarrier.{u}} {n : ℕ} (R : BoundaryTori C n) {K : Set C.Carrier}
    (hK : IsCompact K) (hKI : K ⊆ C.interior) {m : ℕ} {O : Fin m → Set C.Carrier}
    (hOo : ∀ j, IsOpen (O j)) (hOd : Pairwise (Disjoint on O)) (hOc : ∀ x, ∃ j, x ∈ O j) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (o : Fin n → Fin m),
      (∀ i p, p ∈ halfCollarSource → (R.shrink hδ hδ1).collar i p ∉ K) ∧
      ∀ i p, p ∈ halfCollarSource → (R.shrink hδ hδ1).collar i p ∈ O (o i) := by
  obtain ⟨δ, hδ, hδ1, hav⟩ := R.exists_shrink_avoiding_compact hK hKI
  obtain ⟨o, ho⟩ := (R.shrink hδ hδ1).exists_partitionOwner hOo hOd hOc
  exact ⟨δ, hδ, hδ1, o, hav, ho⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

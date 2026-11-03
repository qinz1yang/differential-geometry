module

public import DifferentialGeometry.Topology.Connected.CompactComponentFiniteness
public import Mathlib.Data.Set.Image
public import Mathlib.Geometry.Diffeology.Basic
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Order.RelClasses
public import Mathlib.Topology.Defs.Induced
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Order.BourbakiWitt

@[expose] public section

set_option autoImplicit false

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology

variable {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]

theorem isOpen_connectedComponent_of_fibres [CompactSpace T] [T2Space Z] {f : T → Z}
    (hf : Continuous f) (hs : Surjective f) (hfib : ∀ z, IsConnected (f ⁻¹' {z}))
    (hZ : ∀ z : Z, IsOpen (connectedComponent z)) (x : T) : IsOpen (connectedComponent x) := by
  have hco : IsCoinducing f := (hf.isClosedMap.isQuotientMap hf hs).isCoinducing
  rw [← hco.preimage_connectedComponent hfib x]
  exact (hZ (f x)).preimage hf

theorem exists_finite_components_of_embedding [CompactSpace T] {g : T → Z}
    (hg : IsEmbedding g) (h : ∀ x : T, IsOpen (connectedComponent x)) :
    ∃ (m : ℕ) (B : Fin m → Set Z), (∀ i, IsCompact (B i)) ∧ (∀ i, IsConnected (B i)) ∧
      (∀ i, B i ⊆ range g) ∧ Pairwise (Disjoint on B) ∧ range g = ⋃ i, B i := by
  have hfin := finite_connectedComponents_of_isOpen_connectedComponent h
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents T)
  let rep : ConnectedComponents T → T := fun c =>
    Classical.choose (ConnectedComponents.surjective_coe c)
  have hrep : ∀ c, (rep c : ConnectedComponents T) = c := fun c =>
    Classical.choose_spec (ConnectedComponents.surjective_coe c)
  let B : Fin m → Set Z := fun i => g '' connectedComponent (rep (e.symm i))
  refine ⟨m, B, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · exact (isClosed_connectedComponent.isCompact).image hg.continuous
  · exact isConnected_connectedComponent.image g hg.continuous.continuousOn
  · exact image_subset_range _ _
  · intro i j hij
    refine disjoint_left.mpr fun z hzi hzj => hij ?_
    obtain ⟨a, ha, rfl⟩ := hzi
    obtain ⟨b, hb, hba⟩ := hzj
    have hab : b = a := hg.injective hba
    subst hab
    have h4 : e.symm i = e.symm j := by
      rw [← hrep (e.symm i), ← hrep (e.symm j)]
      exact ConnectedComponents.coe_eq_coe.mpr
        ((connectedComponent_eq ha).trans (connectedComponent_eq hb).symm)
    exact e.symm.injective h4
  · apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      refine mem_iUnion.mpr ⟨e (ConnectedComponents.mk x), ?_⟩
      have h5 : (rep (e.symm (e (ConnectedComponents.mk x))) : ConnectedComponents T) =
          ConnectedComponents.mk x := by
        rw [Equiv.symm_apply_apply]
        exact hrep _
      have h6 : connectedComponent (rep (e.symm (e (ConnectedComponents.mk x)))) =
          connectedComponent x := ConnectedComponents.coe_eq_coe.mp h5
      exact ⟨x, h6 ▸ mem_connectedComponent, rfl⟩
    · exact iUnion_subset fun i => image_subset_range _ _

end DifferentialGeometry.Topology

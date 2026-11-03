/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
public import DifferentialGeometry.Topology.Connected.FinitePartition

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_equiv_connectedComponents_of_finite_partition
    (K : Geometry.SimplicialComplex ℝ E) {ι : Type*} [Finite ι] (C : ι → Set E)
    (hC : ∀ i, IsConnected (C i)) (hclosed : ∀ i, IsClosed (C i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : K.space = ⋃ i, C i) :
    ∃ e : ι ≃ ConnectedComponents K.space,
      ∀ i, (connectedComponentComplex K (e i)).space = C i := by
  classical
  choose p hp using fun i => (hC i).nonempty
  have hsub (i : ι) : C i ⊆ K.space := (subset_iUnion C i).trans hcover.symm.subset
  let f : ι → ConnectedComponents K.space := fun i =>
    ConnectedComponents.mk (⟨p i, hsub i (hp i)⟩ : K.space)
  have hcover' : K.space = ⋃ i, C i ∩ K.space := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset hx)
      exact mem_iUnion.mpr ⟨i, hi, hx⟩
    · intro x hx
      obtain ⟨i, hi, -⟩ := mem_iUnion.mp hx
      exact hcover.symm.subset (mem_iUnion.mpr ⟨i, hi⟩)
  have hdisj : ∀ i j, i ≠ j → Disjoint (C i ∩ K.space) (C j ∩ K.space) :=
    fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left
  have hconn : ∀ i, IsConnected (C i ∩ K.space) := by
    intro i
    rw [Set.inter_eq_left.mpr (hsub i)]
    exact hC i
  have hpart (i : ι) : connectedComponentIn K.space (p i) = C i := by
    calc
      connectedComponentIn K.space (p i) = C i ∩ K.space :=
        DifferentialGeometry.Topology.connectedComponentIn_eq_of_finite_closed_partition
          hcover' hclosed hdisj hconn i ⟨hp i, hsub i (hp i)⟩
      _ = C i := Set.inter_eq_left.mpr (hsub i)
  have hf (i : ι) : (connectedComponentComplex K (f i)).space = C i := by
    dsimp only [f]
    rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
    exact hpart i
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heq : C i = C j := (hf i).symm.trans
      ((congrArg (fun c => (connectedComponentComplex K c).space) hij).trans (hf j))
    exact disjoint_left.mp (hdis hne) (hp i) (heq.subset (hp i))
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨x, hx⟩ := (isConnected_connectedComponentComplex_space K c).nonempty
    have hxK : x ∈ K.space := (iUnion_connectedComponentComplex_space K).subset
      (mem_iUnion.mpr ⟨c, hx⟩)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.subset hxK)
    refine ⟨i, ?_⟩
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space K hne)
      ((hf i).symm.subset hxi) hx
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

end DifferentialGeometry.Topology.PiecewiseLinear

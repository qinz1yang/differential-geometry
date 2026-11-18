/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Order.Filter.Bases.Finite

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]

private theorem exists_disjoint_open_nhds {ι : Type*} [Finite ι] (K : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  have hn : Pairwise fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j)) := by
    intro i j hij
    exact (SeparatedNhds.of_isCompact_isCompact_isClosed
      (hK i) (hK j) (hK j).isClosed (hd hij)).disjoint_nhdsSet
  exact hn.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (K i))

variable [LocallyCompactSpace X]

theorem exists_disjoint_compact_nhds {ι : Type*} [Finite ι] (K : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ U : ι → Set X,
      (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ IsCompact (closure (U i))) ∧
      Pairwise fun i j => Disjoint (closure (U i)) (closure (U j)) := by
  obtain ⟨V, hV, hdV⟩ := exists_disjoint_open_nhds K hK hd
  choose U hU hKU hUV hUc using fun i =>
    exists_open_between_and_isCompact_closure (hK i) (hV i).1 (hV i).2
  exact ⟨U, fun i => ⟨hU i, hKU i, hUc i⟩,
    fun i j hij => (hdV hij).mono (hUV i) (hUV j)⟩

theorem exists_continuous_zero_one_of_isCompact_subset_isOpen {K V : Set X}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (U W : Set X) (f : C(X, ℝ)),
      IsOpen U ∧ K ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ V ∧
      IsOpen W ∧ K ⊆ W ∧ EqOn f 1 W ∧ EqOn f 0 Uᶜ ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ HasCompactSupport f := by
  obtain ⟨U, hU, hKU, hUV, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨W, hW, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hfW, hfc, hfU, hfI⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hWc hU hWU
  refine ⟨U, W, f, hU, hKU, hUc, hUV, hW, hKW,
    hfW.mono subset_closure, ?_, hfI, hfc⟩
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx (hfU h))

theorem exists_continuous_partitionOfUnity {n : ℕ} {K : Set X} {U : Fin n → Set X}
    (hK : IsCompact K) (hU : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ (W : Set X) (φ : Fin n → C(X, ℝ)),
      IsOpen W ∧ K ⊆ W ∧ EqOn (∑ i, φ i) 1 W ∧
      (∀ i, HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ U i) ∧
      ∀ i x, φ i x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨W, hW, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK (isOpen_iUnion hU) hcover
  obtain ⟨φ, hφU, hφsum, hφI, hφc⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hU hWc hWU
  exact ⟨W, φ, hW, hKW, hφsum.mono subset_closure,
    fun i => ⟨hφc i, hφU i⟩, hφI⟩

end DifferentialGeometry.Topology

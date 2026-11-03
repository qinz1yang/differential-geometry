module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

open Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_forall_le_of_locally_eventually_le
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℝ → X → ℝ} {a s : ℝ} (hlt : a < s)
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ d ∈ Ico a s, ∃ K : ℝ,
      ∀ t ∈ Ioo d s, ∀ y ∈ U, f t y ≤ K) :
    ∃ d ∈ Ico a s, ∃ K : ℝ, ∀ t ∈ Ioo d s, ∀ y : X, f t y ≤ K := by
  classical
  choose U hUne d hd K hK using h
  choose V hVU hVopen hxV using fun x => mem_nhds_iff.mp (hUne x)
  have hcover : (univ : Set X) ⊆ ⋃ x, V x :=
    fun y _ => mem_iUnion.mpr ⟨y, hxV y⟩
  obtain ⟨tcover, htcover⟩ := isCompact_univ.elim_finite_subcover V hVopen hcover
  let S : Finset (Option X) := insert none (tcover.image some)
  have hSne : S.Nonempty := ⟨none, by simp [S]⟩
  let A : Option X → ℝ := fun o => o.elim a d
  let B : Option X → ℝ := fun o => o.elim 0 K
  have hA : ∀ o ∈ S, A o ∈ Ico a s := by
    intro o _
    rcases o with _ | x
    · exact ⟨le_rfl, hlt⟩
    · exact hd x
  obtain ⟨oA, hoA, hAmax⟩ := S.exists_max_image A hSne
  obtain ⟨oB, hoB, hBmax⟩ := S.exists_max_image B hSne
  refine ⟨A oA, hA oA hoA, B oB, fun t ht y => ?_⟩
  have hy : y ∈ ⋃ i ∈ tcover, V i := htcover (mem_univ y)
  rw [mem_iUnion] at hy
  obtain ⟨x, hy⟩ := hy
  rw [mem_iUnion] at hy
  obtain ⟨hx, hyx⟩ := hy
  have hsome : some x ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hx)
  have hdx : d x ≤ A oA := hAmax (some x) hsome
  have hKx : K x ≤ B oB := hBmax (some x) hsome
  exact (hK x t ⟨hdx.trans_lt ht.1, ht.2⟩ y (hVU x hyx)).trans hKx

end DifferentialGeometry.Topology

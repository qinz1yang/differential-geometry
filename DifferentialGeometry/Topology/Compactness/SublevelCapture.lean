module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

open Set Filter
open scoped _root_.Topology

theorem exists_compact_superset_eventual_sublevel
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {U : Set X} (hU : IsOpen U) {f : ℝ → X → ℝ} {s A : ℝ}
    (hloc : ∀ x ∉ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ t in 𝓝[<] s, ∀ y ∈ V, A < f t y) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ᶠ t in 𝓝[<] s, {y : X | f t y ≤ A} ⊆ K := by
  classical
  let S := Uᶜ
  have hS : IsCompact S := hU.isClosed_compl.isCompact
  have hlocal (x : S) : ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
      ∃ d < s, ∀ t ∈ Ioo d s, ∀ y ∈ V, A < f t y := by
    obtain ⟨V, hVopen, hxV, hV⟩ := hloc x.1 x.2
    obtain ⟨d, hd, hdsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hV
    exact ⟨V, hVopen, hxV, d, hd, fun t ht y hy => hdsub ht y hy⟩
  choose V hVopen hxV d hd hbound using hlocal
  have hcover : S ⊆ ⋃ x : S, V x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover V hVopen hcover
  let O : Set X := ⋃ x ∈ F, V x
  have hO : IsOpen O := isOpen_iUnion fun x => isOpen_iUnion fun _ => hVopen x
  have hSO : S ⊆ O := hF
  have hKU : Oᶜ ⊆ U := by
    intro x hx
    by_contra h
    exact hx (hSO h)
  let T : Finset (Option S) := insert none (F.image some)
  let time : Option S → ℝ := fun x => Option.rec (s - 1) d x
  have htime (x : Option S) : time x < s := by
    cases x with
    | none => dsimp only [time]; linarith
    | some x => exact hd x
  obtain ⟨z, hz, hmax⟩ := T.exists_max_image time ⟨none, by simp [T]⟩
  refine ⟨Oᶜ, hO.isClosed_compl.isCompact, hKU, ?_⟩
  refine mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨time z, htime z, ?_⟩
  intro t ht y hy
  by_contra hmem
  have hyO : y ∈ O := by simpa using hmem
  obtain ⟨x, hxF, hyV⟩ := mem_iUnion₂.mp hyO
  have hsome : some x ∈ T := Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hxF)
  have hle : time (some x) ≤ time z := hmax (some x) hsome
  have htx : t ∈ Ioo (d x) s := ⟨hle.trans_lt ht.1, ht.2⟩
  have := hbound x t htx y hyV
  exact not_lt_of_ge hy this

end DifferentialGeometry.Topology

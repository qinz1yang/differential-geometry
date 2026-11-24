module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Bound

@[expose] public section

set_option autoImplicit false

namespace WellFounded

variable {ι : Type*} {r : ι → ι → Prop}

theorem exists_assignment (hr : WellFounded r) {A : ι → Type*}
    (D : ∀ i, Set (A i))
    (P : ∀ i, (∀ j, r j i → A j) → A i → Prop)
    (h : ∀ i, ∀ v : ∀ j, r j i → A j,
      (∀ j hj, v j hj ∈ D j) → ∃ x ∈ D i, P i v x) :
    ∃ f : ∀ i, A i, (∀ i, f i ∈ D i) ∧ ∀ i, P i (fun j _ => f j) (f i) := by
  classical
  let F (i : ι) (v : ∀ j, r j i → {x : A j // x ∈ D j}) : {x : A i // x ∈ D i} :=
    ⟨(h i (fun j hj => (v j hj).val) (fun j hj => (v j hj).property)).choose,
      (h i (fun j hj => (v j hj).val) (fun j hj => (v j hj).property)).choose_spec.1⟩
  let f := hr.fix F
  refine ⟨fun i => (f i).val, fun i => (f i).property, fun i => ?_⟩
  have heq : f i = F i (fun j _ => f j) := hr.fix_eq F i
  change P i (fun j _ => (f j).val) (f i).val
  conv_rhs => rw [heq]
  exact (h i (fun j _ => (f j).val) (fun j _ => (f j).property)).choose_spec.2

end WellFounded

namespace Relation

theorem wellFounded_of_finite_acyclic {ι : Type*} [Finite ι] {r : ι → ι → Prop}
    (h : ∀ i, ¬ TransGen r i i) : WellFounded r := by
  let : Std.Irrefl (TransGen r) := ⟨h⟩
  let : IsStrictOrder ι (TransGen r) := {}
  have hw : WellFounded (TransGen r) :=
    Set.wellFoundedOn_univ.mp (Set.toFinite (Set.univ : Set ι)).wellFoundedOn
  exact hw.mono (fun _ _ => TransGen.single)

end Relation

namespace Finset

theorem exists_pos_lt_bounds {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) : ∃ x : ℝ, 0 < x ∧ ∀ i ∈ s, x < b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, hxb⟩ := ih (fun j hj => hb j (mem_insert_of_mem hj))
    refine ⟨min x (b i / 2), lt_min hx (by linarith [hb i (mem_insert_self i s)]), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with hji | hj
    · subst j
      exact (min_le_right _ _).trans_lt (by linarith [hb i (mem_insert_self i s)])
    · exact (min_le_left _ _).trans_lt (hxb j hj)

theorem exists_gt_bounds {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    ∃ x : ℝ, ∀ i ∈ s, b i < x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨max x (b i + 1), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with hji | hj
    · subst j
      exact (by linarith : b i < b i + 1).trans_le (le_max_right _ _)
    · exact (hx j hj).trans_le (le_max_left _ _)

end Finset

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.ParameterSelection

theorem exists_dependent_parameter_selection {ι κ : Type*} [Finite ι] {r : ι → ι → Prop}
    (hacyclic : ∀ i, ¬ Relation.TransGen r i i) (mode : ι → Fin 3)
    (upper lower : ι → Finset κ)
    (bound : ∀ i, (∀ j, r j i → ℝ) → κ → ℝ)
    (lo hi : ∀ i, (∀ j, r j i → ℝ) → ℝ)
    (hupper : ∀ i, mode i = 0 → ∀ v, ∀ j ∈ upper i, 0 < bound i v j)
    (hmixed : ∀ i, mode i = 2 → ∀ v, lo i v < hi i v) :
    ∃ f : ι → ℝ, ∀ i,
      (mode i = 0 → 0 < f i ∧ ∀ j ∈ upper i, f i < bound i (fun j _ => f j) j) ∧
      (mode i = 1 → ∀ j ∈ lower i, bound i (fun j _ => f j) j < f i) ∧
      (mode i = 2 → f i ∈ Ioo (lo i (fun j _ => f j)) (hi i (fun j _ => f j))) := by
  classical
  let P (i : ι) (v : ∀ j, r j i → ℝ) (x : ℝ) :=
    (mode i = 0 → 0 < x ∧ ∀ j ∈ upper i, x < bound i v j) ∧
    (mode i = 1 → ∀ j ∈ lower i, bound i v j < x) ∧
    (mode i = 2 → x ∈ Ioo (lo i v) (hi i v))
  have hnode (i : ι) (v : ∀ j, r j i → ℝ) : ∃ x : ℝ, P i v x := by
    have hm : mode i = 0 ∨ mode i = 1 ∨ mode i = 2 := by omega
    rcases hm with hm | hm | hm
    · obtain ⟨x, hx, hb⟩ := Finset.exists_pos_lt_bounds (upper i) (bound i v) (hupper i hm v)
      exact ⟨x, fun _ => ⟨hx, hb⟩, by simp [hm], by simp [hm]⟩
    · obtain ⟨x, hx⟩ := Finset.exists_gt_bounds (lower i) (bound i v)
      exact ⟨x, by simp [hm], fun _ => hx, by simp [hm]⟩
    · have hh := hmixed i hm v
      refine ⟨(lo i v + hi i v) / 2, by simp [hm], by simp [hm], ?_⟩
      intro _
      constructor <;> linarith
  obtain ⟨f, _, hf⟩ := (Relation.wellFounded_of_finite_acyclic hacyclic).exists_assignment
    (A := fun _ => ℝ) (fun _ => univ) P (by
      intro i v _
      obtain ⟨x, hx⟩ := hnode i v
      exact ⟨x, mem_univ x, hx⟩)
  exact ⟨f, hf⟩

end DifferentialGeometry.Analysis.ParameterSelection

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace DifferentialGeometry

theorem exists_reverse_fin_interval_equivs {n : ℕ} (first last : Fin (n + 1))
    (h : first ≤ last) :
    let N := last.val - first.val
    ∃ (j : Fin (N + 1) ≃ {q : Fin (n + 1) // first ≤ q ∧ q ≤ last})
      (e : Fin N ≃ {i : Fin n // first ≤ i.castSucc ∧ i.succ ≤ last}),
      (∀ k, (j k).val.val = last.val - k.val) ∧
      (∀ k, (e k).val.val = last.val - (k.val + 1)) ∧
      (j 0).val = last ∧ (j (Fin.last N)).val = first ∧
      (∀ k, (e k).val.succ = (j k.castSucc).val ∧
        (e k).val.castSucc = (j k.succ).val) ∧
      (∀ F : {q : Fin (n + 1) // first ≤ q ∧ q ≤ last} → ℝ,
        (∑ q, F q) = ∑ k, F (j k)) ∧
      (∀ F : {i : Fin n // first ≤ i.castSucc ∧ i.succ ≤ last} → ℝ,
        (∑ x, F x) = ∑ k, F (e k)) := by
  intro N
  have hfl : first.val ≤ last.val := h
  let j : Fin (N + 1) ≃ {q : Fin (n + 1) // first ≤ q ∧ q ≤ last} :=
    { toFun := fun k =>
        ⟨⟨last.val - k.val, by omega⟩, by
          have hk := k.isLt
          change first.val ≤ last.val - k.val ∧ last.val - k.val ≤ last.val
          dsimp only [N] at hk
          omega⟩
      invFun := fun x =>
        ⟨last.val - x.val.val, by
          have hl := x.property.1
          have hr := x.property.2
          change first.val ≤ x.val.val at hl
          change x.val.val ≤ last.val at hr
          dsimp only [N]
          omega⟩
      left_inv := fun k => by
        apply Fin.ext
        change last.val - (last.val - k.val) = k.val
        have hk := k.isLt
        dsimp only [N] at hk
        omega
      right_inv := fun x => by
        apply Subtype.ext
        apply Fin.ext
        change last.val - (last.val - x.val.val) = x.val.val
        have hx := x.property.2
        change x.val.val ≤ last.val at hx
        omega }
  let e : Fin N ≃ {i : Fin n // first ≤ i.castSucc ∧ i.succ ≤ last} :=
    { toFun := fun k =>
        ⟨⟨last.val - (k.val + 1), by
          have hk := k.isLt
          have hl := last.isLt
          dsimp only [N] at hk
          omega⟩, by
          have hk := k.isLt
          change first.val ≤ last.val - (k.val + 1) ∧
            last.val - (k.val + 1) + 1 ≤ last.val
          dsimp only [N] at hk
          omega⟩
      invFun := fun i =>
        ⟨last.val - (i.val.val + 1), by
          have hf := i.property.1
          have hl := i.property.2
          change first.val ≤ i.val.val at hf
          change i.val.val + 1 ≤ last.val at hl
          dsimp only [N]
          omega⟩
      left_inv := fun k => by
        apply Fin.ext
        change last.val - (last.val - (k.val + 1) + 1) = k.val
        have hk := k.isLt
        dsimp only [N] at hk
        omega
      right_inv := fun i => by
        apply Subtype.ext
        apply Fin.ext
        change last.val - (last.val - (i.val.val + 1) + 1) = i.val.val
        have hl := i.property.2
        change i.val.val + 1 ≤ last.val at hl
        omega }
  refine ⟨j, e, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    change last.val - 0 = last.val
    omega
  · apply Fin.ext
    change last.val - N = first.val
    dsimp only [N]
    omega
  · intro k
    have hk := k.isLt
    dsimp only [N] at hk
    constructor <;> apply Fin.ext
    · change last.val - (k.val + 1) + 1 = last.val - k.val
      omega
    · rfl
  · intro F
    exact (j.sum_comp F).symm
  · intro F
    exact (e.sum_comp F).symm

end DifferentialGeometry

module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {α : Type*}

def chainEDist (S : Set α) (L : α → α → ℝ≥0∞) (z w : α) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (c : ℕ → α) (_ : c 0 = z ∧ c n = w ∧ ∀ i ≤ n, c i ∈ S),
    ∑ i ∈ Finset.range n, L (c i) (c (i + 1))

theorem chainEDist_eq_iInf {S : Set α} {L : α → α → ℝ≥0∞} (z w : α) :
    chainEDist S L z w =
      ⨅ (n : ℕ) (c : ℕ → α) (_ : c 0 = z ∧ c n = w ∧ ∀ i ≤ n, c i ∈ S),
        ∑ i ∈ Finset.range n, L (c i) (c (i + 1)) := rfl

theorem chainEDist_self {S : Set α} {L : α → α → ℝ≥0∞} {z : α} (hz : z ∈ S) :
    chainEDist S L z z = 0 := by
  have h := (iInf_le_of_le (0 : ℕ) (iInf_le_of_le (fun _ : ℕ => z)
    (iInf_le_of_le ⟨rfl, rfl, fun _ _ => hz⟩ le_rfl)) :
      chainEDist S L z z ≤ ∑ i ∈ Finset.range 0, L z z)
  rw [chainEDist_eq_iInf]
  exact le_antisymm h bot_le

theorem chainEDist_le_segment {S : Set α} {L : α → α → ℝ≥0∞} {p p' : α}
    (hp : p ∈ S) (hp' : p' ∈ S) :
    chainEDist S L p p' ≤ L p p' := by
  have h := (iInf_le_of_le (1 : ℕ) (iInf_le_of_le (fun i => if i = 0 then p else p')
    (iInf_le_of_le ⟨by simp, by simp, by
      intro i hi
      by_cases h : i = 0 <;> simp [h, hp, hp']⟩ le_rfl)) :
      chainEDist S L p p' ≤
        ∑ i ∈ Finset.range 1, L ((fun i => if i = 0 then p else p') i)
          ((fun i => if i = 0 then p else p') (i + 1)))
  rw [chainEDist_eq_iInf]
  have h01 : (0 + 1 : ℕ) ≠ 0 := by norm_num
  simpa only [Finset.sum_range_one, ite_eq_right h01, ite_true] using h

theorem exists_chain_lt {S : Set α} {L : α → α → ℝ≥0∞} {z w : α} {r : ℝ≥0∞}
    (h : chainEDist S L z w < r) :
    ∃ (n : ℕ) (c : ℕ → α), c 0 = z ∧ c n = w ∧ (∀ i ≤ n, c i ∈ S) ∧
      ∑ i ∈ Finset.range n, L (c i) (c (i + 1)) < r := by
  unfold chainEDist at h
  simp only [iInf_lt_iff] at h
  obtain ⟨n, c, hc, hlt⟩ := h
  exact ⟨n, c, hc.1, hc.2.1, hc.2.2, hlt⟩

theorem chainEDist_le_append {S : Set α} {L : α → α → ℝ≥0∞} {n₁ n₂ : ℕ}
    {c₁ c₂ : ℕ → α} {z w u : α}
    (h1 : c₁ 0 = z ∧ c₁ n₁ = w ∧ ∀ i ≤ n₁, c₁ i ∈ S)
    (h2 : c₂ 0 = w ∧ c₂ n₂ = u ∧ ∀ i ≤ n₂, c₂ i ∈ S) :
    chainEDist S L z u ≤
      ∑ i ∈ Finset.range n₁, L (c₁ i) (c₁ (i + 1)) +
        ∑ i ∈ Finset.range n₂, L (c₂ i) (c₂ (i + 1)) := by
  set c : ℕ → α := fun i => if i ≤ n₁ then c₁ i else c₂ (i - n₁) with hcdef
  have hc1 : ∀ i ≤ n₁, c i = c₁ i := fun i hi => by simp [hcdef, hi]
  have hc2 : ∀ x, c (n₁ + x) = c₂ x := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp only [add_zero, hcdef, le_refl, ite_true]
      rw [h1.2.1, h2.1]
    · have : ¬ n₁ + x ≤ n₁ := by omega
      simp [hcdef, this]
  have hsum := (iInf_le_of_le (n₁ + n₂) (iInf_le_of_le c (iInf_le_of_le
    ⟨by rw [hc1 0 (Nat.zero_le _)]; exact h1.1,
     by rw [hc2 n₂]; exact h2.2.1,
     by
       intro i hi
       by_cases h : i ≤ n₁
       · rw [hc1 i h]; exact h1.2.2 i h
       · have : i = n₁ + (i - n₁) := by omega
         rw [this, hc2]
         exact h2.2.2 _ (by omega)⟩ le_rfl)) :
    chainEDist S L z u ≤
      ∑ i ∈ Finset.range (n₁ + n₂), L (c i) (c (i + 1)))
  rw [chainEDist_eq_iInf]
  refine hsum.trans ?_
  rw [Finset.sum_range_add]
  apply add_le_add
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n₁ := Finset.mem_range.mp hi
    rw [hc1 i hi'.le, hc1 (i + 1) hi']
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro x _
    rw [hc2 x, show n₁ + x + 1 = n₁ + (x + 1) by ring, hc2 (x + 1)]

theorem chainEDist_triangle {S : Set α} {L : α → α → ℝ≥0∞} {z w u : α} :
    chainEDist S L z u ≤ chainEDist S L z w + chainEDist S L w u := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hb => ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by
    simp [hε.ne']
  have ha : chainEDist S L z w ≠ ⊤ := (ENNReal.add_lt_top.mp hb).1.ne
  have hb' : chainEDist S L w u ≠ ⊤ := (ENNReal.add_lt_top.mp hb).2.ne
  obtain ⟨n₁, c₁, h1a, h1b, h1c, h1d⟩ :=
    exists_chain_lt (S := S) (L := L) (ENNReal.lt_add_right ha hε2)
  obtain ⟨n₂, c₂, h2a, h2b, h2c, h2d⟩ :=
    exists_chain_lt (S := S) (L := L) (ENNReal.lt_add_right hb' hε2)
  calc chainEDist S L z u
      ≤ _ + _ := chainEDist_le_append ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩
    _ ≤ (chainEDist S L z w + (ε : ℝ≥0∞) / 2) +
        (chainEDist S L w u + (ε : ℝ≥0∞) / 2) := add_le_add h1d.le h2d.le
    _ = chainEDist S L z w + chainEDist S L w u + ε := by
        rw [show ∀ a b h : ℝ≥0∞, a + h + (b + h) = a + b + (h + h) from fun a b h => by ring,
          ENNReal.add_halves]

end DifferentialGeometry.Geometry

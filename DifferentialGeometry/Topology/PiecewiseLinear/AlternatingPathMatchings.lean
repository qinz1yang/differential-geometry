module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Preorder.Finite

@[expose] public section

section

namespace Fin

private theorem exists_fixed_between_of_noncrossing {n : ℕ} {σ : Fin n → Fin n}
    (hinv : Function.Involutive σ)
    (hnc : ∀ a b, a < b → b < σ a → σ a < σ b → False)
    (hno : ∀ a, (σ a).val ≠ a.val + 1) {a b : Fin n} (hab : a < b) (hp : σ a = b) :
    ∃ k, a < k ∧ k < b ∧ σ k = k := by
  have aux : ∀ m, ∀ a b : Fin n, b.val = m → a < b → σ a = b →
      ∃ k, a < k ∧ k < b ∧ σ k = k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a b hbm hab hp
      have hgap := hno a
      rw [hp] at hgap
      have hsucc : a.val + 1 < b.val := by omega
      let c : Fin n := ⟨a.val + 1, lt_trans hsucc b.isLt⟩
      have hac : a < c := by change a.val < a.val + 1; omega
      have hcb : c < b := hsucc
      by_cases hfix : σ c = c
      · exact ⟨c, hac, hcb, hfix⟩
      have hσca : σ c ≠ a := by
        intro heq
        have h := congrArg σ heq
        rw [hinv c, hp] at h
        exact (ne_of_lt hcb) h
      have hσcb : σ c ≠ b := by
        intro heq
        have h := hinv.injective (heq.trans hp.symm)
        exact (ne_of_gt hac) h
      have haσc : a < σ c := by
        by_contra hnot
        have hlt : σ c < a := lt_of_le_of_ne (le_of_not_gt hnot) hσca
        have h := hnc (σ c) a hlt
        rw [hinv c, hp] at h
        exact h hac hcb
      have hσcb' : σ c < b := by
        by_contra hnot
        have hlt : b < σ c := lt_of_le_of_ne (le_of_not_gt hnot) hσcb.symm
        exact hnc a c hac (hp ▸ hcb) (hp ▸ hlt)
      rcases lt_or_gt_of_ne hfix with hleft | hright
      · obtain ⟨k, hck, hkc, hk⟩ := ih c.val (by omega) (σ c) c rfl hleft (hinv c)
        exact ⟨k, haσc.trans hck, hkc.trans hcb, hk⟩
      · obtain ⟨k, hck, hkc, hk⟩ :=
          ih (σ c).val (by omega) c (σ c) rfl hright rfl
        exact ⟨k, hac.trans hck, hkc.trans hσcb', hk⟩
  exact aux b.val a b rfl hab hp

theorem strictAnti_of_noncrossing_involution_without_adjacent_pairs
    {n : ℕ} {σ : Fin n → Fin n} (hinv : Function.Involutive σ)
    (hnc : ∀ a b, a < b → b < σ a → σ a < σ b → False)
    (hunique : ∀ a b, σ a = a → σ b = b → a = b)
    (hno : ∀ a, (σ a).val ≠ a.val + 1) : StrictAnti σ := by
  have hcenter (a : Fin n) : ∃ k, σ k = k ∧
      ((a = k ∧ σ a = k) ∨ (a < k ∧ k < σ a) ∨ (σ a < k ∧ k < a)) := by
    rcases lt_trichotomy a (σ a) with hlt | heq | hgt
    · obtain ⟨k, hak, hkσ, hk⟩ :=
        exists_fixed_between_of_noncrossing hinv hnc hno hlt rfl
      exact ⟨k, hk, Or.inr (Or.inl ⟨hak, hkσ⟩)⟩
    · exact ⟨a, heq.symm, Or.inl ⟨rfl, heq.symm⟩⟩
    · obtain ⟨k, hσk, hka, hk⟩ :=
        exists_fixed_between_of_noncrossing hinv hnc hno hgt (hinv a)
      exact ⟨k, hk, Or.inr (Or.inr ⟨hσk, hka⟩)⟩
  intro a b hab
  by_contra hnot
  have hne : σ a ≠ σ b := fun h => (ne_of_lt hab) (hinv.injective h)
  have hσ : σ a < σ b := lt_of_le_of_ne (le_of_not_gt hnot) hne
  obtain ⟨k, hk, hak⟩ := hcenter a
  obtain ⟨l, hl, hbl⟩ := hcenter b
  have hkl := hunique k l hk hl
  subst l
  have hnc₁ := hnc a b hab
  have hnc₂ := hnc (σ a) (σ b) hσ
  rw [hinv a, hinv b] at hnc₂
  have hn₁ : ¬ b < σ a := fun h => hnc₁ h hσ
  have hn₂ : ¬ σ b < a := fun h => hnc₂ h hab
  rcases hak with ⟨ha, hσa⟩ | ⟨hak, hkσa⟩ | ⟨hσak, hka⟩ <;>
    rcases hbl with ⟨hb, hσb⟩ | ⟨hbk, hkσb⟩ | ⟨hσbk, hkb⟩ <;> omega

theorem exists_adjacent_pair_of_distinct_noncrossing_involutions
    {n : ℕ} {σ τ : Fin n → Fin n}
    (hσ : Function.Involutive σ) (hτ : Function.Involutive τ)
    (hσnc : ∀ a b, a < b → b < σ a → σ a < σ b → False)
    (hτnc : ∀ a b, a < b → b < τ a → τ a < τ b → False)
    (hσunique : ∀ a b, σ a = a → σ b = b → a = b)
    (hτunique : ∀ a b, τ a = a → τ b = b → a = b) (hne : σ ≠ τ) :
    ∃ a, (σ a).val = a.val + 1 ∨ (τ a).val = a.val + 1 := by
  by_contra hnot
  have hσno : ∀ a, (σ a).val ≠ a.val + 1 := fun a h => hnot ⟨a, Or.inl h⟩
  have hτno : ∀ a, (τ a).val ≠ a.val + 1 := fun a h => hnot ⟨a, Or.inr h⟩
  have hσanti := strictAnti_of_noncrossing_involution_without_adjacent_pairs
    hσ hσnc hσunique hσno
  have hτanti := strictAnti_of_noncrossing_involution_without_adjacent_pairs
    hτ hτnc hτunique hτno
  have hid := (hσanti.comp hτanti).eq_id
  apply hne
  funext a
  have h := congrArg σ (congrFun hid a)
  simpa only [Function.comp_apply, id_eq, hσ (τ a)] using h.symm

theorem exists_adjacent_pair_of_fixed_point_free_noncrossing_involution
    {n : ℕ} (hn : 0 < n) {σ : Fin n → Fin n} (hinv : Function.Involutive σ)
    (hnc : ∀ a b, a < b → b < σ a → σ a < σ b → False)
    (hfree : ∀ a, σ a ≠ a) : ∃ a, (σ a).val = a.val + 1 := by
  by_contra hnot
  have hno : ∀ a, (σ a).val ≠ a.val + 1 := fun a h => hnot ⟨a, h⟩
  let a : Fin n := ⟨0, hn⟩
  have hlt : a < σ a := by
    have hne := hfree a
    have hval : (σ a).val ≠ 0 := fun h => hne (Fin.ext h)
    change 0 < (σ a).val
    omega
  obtain ⟨k, -, -, hk⟩ := exists_fixed_between_of_noncrossing hinv hnc hno hlt rfl
  exact hfree k hk

end Fin

end

namespace Fin

def alternatingNeighbor {n : ℕ} (c : Fin 2) (i : Fin n) : Fin n :=
  if i.val % 2 = c.val then
    if hi : i.val + 1 < n then ⟨i.val + 1, hi⟩ else i
  else
    if hi : 0 < i.val then ⟨i.val - 1, by omega⟩ else i

theorem alternatingNeighbor_fixed_iff {n : ℕ} (c : Fin 2) (i : Fin n) :
    alternatingNeighbor c i = i ↔
      (i.val = 0 ∧ c.val = 1) ∨ (i.val + 1 = n ∧ i.val % 2 = c.val) := by
  have hi := i.isLt
  have hc := c.isLt
  simp only [alternatingNeighbor, Fin.ext_iff]
  split_ifs <;> (try dsimp) <;> omega

theorem alternatingNeighbor_eq_or_adjacent {n : ℕ} (c : Fin 2) (i : Fin n) :
    alternatingNeighbor c i = i ∨ (alternatingNeighbor c i).val = i.val + 1 ∨
      i.val = (alternatingNeighbor c i).val + 1 := by
  simp only [alternatingNeighbor, Fin.ext_iff]
  split_ifs <;> (try dsimp) <;> omega

theorem involutive_alternatingNeighbor {n : ℕ} (c : Fin 2) :
    Function.Involutive (alternatingNeighbor (n := n) c) := by
  intro i
  apply Fin.ext
  simp only [alternatingNeighbor]
  split_ifs <;> dsimp at * <;> omega

theorem alternatingNeighbor_eq_and_ne_iff {n : ℕ} (c : Fin 2) (i j : Fin n) :
    alternatingNeighbor c i = j ∧ i ≠ j ↔
      (i.val % 2 = c.val ∧ i.val + 1 = j.val) ∨
        (j.val % 2 = c.val ∧ j.val + 1 = i.val) := by
  have hi := i.isLt
  have hj := j.isLt
  have hc := c.isLt
  simp only [alternatingNeighbor, Fin.ext_iff, ne_eq]
  split_ifs <;> (try dsimp) <;> omega

theorem exists_common_adjacent_pair_of_noncrossing_alternation {n : ℕ}
    (hn : 1 < n) (p : Fin n ≃ Fin n)
    (hnc : ∀ (c : Fin 2) (a b : Fin n), a < b →
      b < p (alternatingNeighbor c (p.symm a)) →
      p (alternatingNeighbor c (p.symm a)) <
        p (alternatingNeighbor c (p.symm b)) → False) :
    ∃ i j : Fin n, i.val + 1 = j.val ∧
      ((p i).val + 1 = (p j).val ∨ (p j).val + 1 = (p i).val) := by
  let f (c : Fin 2) (a : Fin n) := p (alternatingNeighbor c (p.symm a))
  have hinv (c : Fin 2) : Function.Involutive (f c) := by
    intro a
    dsimp only [f]
    rw [p.symm_apply_apply, involutive_alternatingNeighbor c, p.apply_symm_apply]
  have hfinish (c : Fin 2) (a : Fin n) (ha : (f c a).val = a.val + 1) :
      ∃ i j : Fin n, i.val + 1 = j.val ∧
        ((p i).val + 1 = (p j).val ∨ (p j).val + 1 = (p i).val) := by
    let i := p.symm a
    let j := alternatingNeighbor c i
    have hij : (p j).val = (p i).val + 1 := by
      simpa only [i, j, f, p.apply_symm_apply] using ha
    rcases alternatingNeighbor_eq_or_adjacent c i with h | h | h
    · have hpi := congrArg (fun z => (p z).val) h
      change (p j).val = (p i).val at hpi
      omega
    · exact ⟨i, j, h.symm, Or.inl hij.symm⟩
    · exact ⟨j, i, h.symm, Or.inr hij.symm⟩
  by_cases heven : n % 2 = 0
  · have hfree (a : Fin n) : f 0 a ≠ a := by
      intro ha
      have h := congrArg p.symm ha
      dsimp only [f] at h
      rw [p.symm_apply_apply] at h
      have hfixed := (alternatingNeighbor_fixed_iff 0 (p.symm a)).mp h
      have hi := (p.symm a).isLt
      simp only [Fin.val_zero] at hfixed
      omega
    obtain ⟨a, ha⟩ := exists_adjacent_pair_of_fixed_point_free_noncrossing_involution
      (by omega) (hinv 0) (hnc 0) hfree
    exact hfinish 0 a ha
  have hodd : n % 2 = 1 := by omega
  have hfix₀ (a : Fin n) (ha : f 0 a = a) : (p.symm a).val + 1 = n := by
    have h := congrArg p.symm ha
    dsimp only [f] at h
    rw [p.symm_apply_apply] at h
    have hfixed := (alternatingNeighbor_fixed_iff 0 (p.symm a)).mp h
    simp only [Fin.val_zero] at hfixed
    omega
  have hfix₁ (a : Fin n) (ha : f 1 a = a) : (p.symm a).val = 0 := by
    have h := congrArg p.symm ha
    dsimp only [f] at h
    rw [p.symm_apply_apply] at h
    have hfixed := (alternatingNeighbor_fixed_iff 1 (p.symm a)).mp h
    change ((p.symm a).val = 0 ∧ 1 = 1) ∨
      ((p.symm a).val + 1 = n ∧ (p.symm a).val % 2 = 1) at hfixed
    omega
  have huniq₀ (a b : Fin n) (ha : f 0 a = a) (hb : f 0 b = b) : a = b := by
    apply p.symm.injective
    apply Fin.ext
    have h₀ := hfix₀ a ha
    have h₁ := hfix₀ b hb
    omega
  have huniq₁ (a b : Fin n) (ha : f 1 a = a) (hb : f 1 b = b) : a = b := by
    apply p.symm.injective
    apply Fin.ext
    rw [hfix₁ a ha, hfix₁ b hb]
  have hne : f 0 ≠ f 1 := by
    intro h
    let z : Fin n := ⟨0, by omega⟩
    have hz : alternatingNeighbor 1 z = z :=
      (alternatingNeighbor_fixed_iff 1 z).mpr (Or.inl ⟨rfl, rfl⟩)
    have h₁ : f 1 (p z) = p z := by
      dsimp only [f]
      rw [p.symm_apply_apply, hz]
    have h₀ : f 0 (p z) = p z := h ▸ h₁
    have hh := hfix₀ (p z) h₀
    rw [p.symm_apply_apply] at hh
    change 0 + 1 = n at hh
    omega
  obtain ⟨a, ha | ha⟩ := exists_adjacent_pair_of_distinct_noncrossing_involutions
    (hinv 0) (hinv 1) (hnc 0) (hnc 1) huniq₀ huniq₁ hne
  · exact hfinish 0 a ha
  · exact hfinish 1 a ha

end Fin

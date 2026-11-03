module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry.Tensor.SlotAlgebra

theorem sum_update_add_sum_update_comp_of_antisymm
    {n : ℕ} {V : Type*} (β : (Fin n → V) → Real) (s d : Fin n → V)
    (σ : Fin n → Fin n) (hσ : ∀ a, σ (σ a) = a)
    (hβ : ∀ u, β u + β (u ∘ σ) = 0) :
    (∑ a : Fin n, β (Function.update s a (d a))) +
      (∑ a : Fin n, β (Function.update (s ∘ σ) a (d (σ a)))) = 0 := by
  classical
  have hupdate : ∀ a : Fin n,
      Function.update (s ∘ σ) (σ a) (d a) = (Function.update s a (d a)) ∘ σ := by
    intro a
    funext b
    by_cases h : b = σ a
    · have hb : σ b = a := by
        rw [h]
        exact hσ a
      simp [Function.update, h, hσ a]
    · have hb : σ b ≠ a := by
        intro hb
        apply h
        have hσb : σ (σ b) = σ a := congrArg σ hb
        rwa [hσ b] at hσb
      simp [Function.update, h, hb]
  have hreindex : (∑ a : Fin n, β (Function.update (s ∘ σ) a (d (σ a)))) =
      ∑ a : Fin n, β (Function.update (s ∘ σ) (σ a) (d a)) := by
    refine Finset.sum_bij (fun a _ => σ a) ?_ ?_ ?_ ?_
    · intro a ha
      simp
    · intro a₁ ha₁ a₂ ha₂ h
      have h' := congrArg σ h
      rwa [hσ a₁, hσ a₂] at h'
    · intro b hb
      refine ⟨σ b, by simp, ?_⟩
      exact hσ b
    · intro a ha
      rw [hσ a]
  calc
    (∑ a : Fin n, β (Function.update s a (d a))) +
        (∑ a : Fin n, β (Function.update (s ∘ σ) a (d (σ a))))
        = (∑ a : Fin n, β (Function.update s a (d a))) +
            (∑ a : Fin n, β (Function.update (s ∘ σ) (σ a) (d a))) := by
          rw [hreindex]
    _ = (∑ a : Fin n, (β (Function.update s a (d a)) +
          β (Function.update (s ∘ σ) (σ a) (d a)))) := by
          simp [Finset.sum_add_distrib]
    _ = 0 := by
          simp [hupdate, hβ]

theorem sum_update_add_sum_update_comp_of_antisymm_three_cycle
    {n : ℕ} {V : Type*} (β : (Fin n → V) → Real) (s d : Fin n → V)
    (τ : Fin n → Fin n) (hτ : ∀ a, τ (τ (τ a)) = a)
    (hβ : ∀ u, β u + β (u ∘ τ) + β (u ∘ τ ∘ τ) = 0) :
    (∑ a : Fin n, β (Function.update s a (d a))) +
      (∑ a : Fin n, β (Function.update (s ∘ τ) a (d (τ a)))) +
      (∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) a (d (τ (τ a))))) = 0 := by
  classical
  have hupdate1 : ∀ a : Fin n,
      Function.update (s ∘ τ) (τ (τ a)) (d a) = (Function.update s a (d a)) ∘ τ := by
    intro a
    funext b
    by_cases h : b = τ (τ a)
    · have hb : τ b = a := by
        rw [h]
        exact hτ a
      simp [Function.update, h, hτ a]
    · have hb : τ b ≠ a := by
        intro hb
        apply h
        have hτb : τ (τ (τ b)) = τ (τ a) := congrArg τ (congrArg τ hb)
        rwa [hτ b] at hτb
      simp [Function.update, h, hb]
  have hupdate2 : ∀ a : Fin n,
      Function.update (s ∘ τ ∘ τ) (τ a) (d a) = (Function.update s a (d a)) ∘ τ ∘ τ := by
    intro a
    funext b
    by_cases h : b = τ a
    · have hb : τ (τ b) = a := by
        rw [h]
        exact hτ a
      simp [Function.update, h, hτ a]
    · have hb : τ (τ b) ≠ a := by
        intro hb
        apply h
        have hτb : τ (τ (τ b)) = τ a := congrArg τ hb
        rwa [hτ b] at hτb
      simp [Function.update, h, hb]
  have hreindex1 : (∑ a : Fin n, β (Function.update (s ∘ τ) a (d (τ a)))) =
      ∑ a : Fin n, β (Function.update (s ∘ τ) (τ (τ a)) (d a)) := by
    refine Finset.sum_bij (fun a _ => τ a) ?_ ?_ ?_ ?_
    · intro a ha
      simp
    · intro a₁ ha₁ a₂ ha₂ h
      have h' := congrArg τ (congrArg τ h)
      rwa [hτ a₁, hτ a₂] at h'
    · intro b hb
      refine ⟨τ (τ b), by simp, ?_⟩
      exact hτ b
    · intro a ha
      rw [hτ a]
  have hreindex2 : (∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) a (d (τ (τ a))))) =
      ∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) (τ a) (d a)) := by
    refine Finset.sum_bij (fun a _ => τ (τ a)) ?_ ?_ ?_ ?_
    · intro a ha
      simp
    · intro a₁ ha₁ a₂ ha₂ h
      have h' := congrArg τ h
      rwa [hτ a₁, hτ a₂] at h'
    · intro b hb
      refine ⟨τ b, by simp, ?_⟩
      exact hτ b
    · intro a ha
      rw [hτ a]
  calc
    (∑ a : Fin n, β (Function.update s a (d a))) +
        (∑ a : Fin n, β (Function.update (s ∘ τ) a (d (τ a)))) +
        (∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) a (d (τ (τ a)))))
        = (∑ a : Fin n, β (Function.update s a (d a))) +
            (∑ a : Fin n, β (Function.update (s ∘ τ) (τ (τ a)) (d a))) +
            (∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) (τ a) (d a))) := by
          rw [hreindex1, hreindex2]
    _ = (∑ a : Fin n, (β (Function.update s a (d a)) +
          β (Function.update (s ∘ τ) (τ (τ a)) (d a)) +
          β (Function.update (s ∘ τ ∘ τ) (τ a) (d a)))) := by
          simp [Finset.sum_add_distrib]
    _ = 0 := by
          simp [hupdate1, hupdate2, hβ]

lemma sum_fin3_fun_eq_triple
    {R ι : Type*} [AddCommMonoid R] [Mul R] [Fintype ι]
    (A B C : ι -> R) (K : ι -> ι -> ι -> R) :
    (∑ r : Fin 3 -> ι, A (r 0) * B (r 1) * C (r 2) * K (r 0) (r 1) (r 2)) =
      ∑ i : ι, ∑ k : ι, ∑ j : ι, A i * B k * C j * K i k j := by
  classical
  let e : (Fin 3 -> ι) ≃ ((ι × ι) × ι) := {
    toFun := fun r => ((r 0, r 1), r 2)
    invFun := fun p q =>
      if q = (0 : Fin 3) then p.1.1
      else if q = (1 : Fin 3) then p.1.2
      else p.2
    left_inv := by
      intro r
      funext q
      fin_cases q <;> simp
    right_inv := by
      intro p
      rcases p with ⟨⟨i, k⟩, j⟩
      simp }
  calc
    (∑ r : Fin 3 -> ι, A (r 0) * B (r 1) * C (r 2) * K (r 0) (r 1) (r 2))
        =
      ∑ p : (ι × ι) × ι,
        A p.1.1 * B p.1.2 * C p.2 * K p.1.1 p.1.2 p.2 := by
        exact Fintype.sum_equiv e _ _ (by
          intro r
          simp [e])
    _ = ∑ i : ι, ∑ k : ι, ∑ j : ι, A i * B k * C j * K i k j := by
      simp [Fintype.sum_prod_type]

lemma double_sum_sub_eq_diag_sub_diag_of_offdiag_swap
    {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (F G : ι → ι → A)
    (h : ∀ q p, q ≠ p → F q p = G p q) :
    (∑ q, ∑ p, F q p) - (∑ q, ∑ p, G q p) =
      (∑ q, F q q) - (∑ q, G q q) := by
  classical
  have hdecomp (H : ι → ι → A) :
      (∑ q, ∑ p, H q p) =
        (∑ q, H q q) + (∑ q, ∑ p, if p = q then 0 else H q p) := by
    calc
      (∑ q, ∑ p, H q p)
          =
          ∑ q, ∑ p,
            ((if p = q then H q p else 0) + (if p = q then 0 else H q p)) := by
            refine Finset.sum_congr rfl ?_
            intro q hq
            refine Finset.sum_congr rfl ?_
            intro p hp
            by_cases hpq : p = q <;> simp [hpq]
      _ =
          ∑ q,
            ((∑ p, if p = q then H q p else 0) +
              (∑ p, if p = q then 0 else H q p)) := by
            simp [Finset.sum_add_distrib]
      _ =
          ∑ q, (H q q + (∑ p, if p = q then 0 else H q p)) := by
            refine Finset.sum_congr rfl ?_
            intro q hq
            have hsingle :
                (∑ p : ι, if p = q then H q p else (0 : A)) = H q q := by
              simp
            rw [hsingle]
      _ =
          (∑ q, H q q) + (∑ q, ∑ p, if p = q then 0 else H q p) := by
            simp [Finset.sum_add_distrib]
  have hoff :
      (∑ q, ∑ p, if p = q then 0 else F q p) =
        (∑ q, ∑ p, if p = q then 0 else G q p) := by
    calc
      (∑ q, ∑ p, if p = q then 0 else F q p)
          = (∑ p, ∑ q, if p = q then 0 else F q p) := by
            rw [Finset.sum_comm]
      _ = (∑ p, ∑ q, if p = q then 0 else G p q) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            refine Finset.sum_congr rfl ?_
            intro q hq
            by_cases hpq : p = q
            · simp [hpq]
            · have hqp : q ≠ p := fun h' => hpq h'.symm
              simp [hpq, h q p hqp]
      _ = (∑ q, ∑ p, if p = q then 0 else G q p) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            refine Finset.sum_congr rfl ?_
            intro q hq
            by_cases hpq : p = q
            · subst q
              simp
            · have hqp : q ≠ p := fun h' => hpq h'.symm
              simp [hpq, hqp]
  calc
    (∑ q, ∑ p, F q p) - (∑ q, ∑ p, G q p)
        =
        ((∑ q, F q q) + (∑ q, ∑ p, if p = q then 0 else F q p)) -
          ((∑ q, G q q) + (∑ q, ∑ p, if p = q then 0 else G q p)) := by
          rw [hdecomp F, hdecomp G]
    _ = (∑ q, F q q) - (∑ q, G q q) := by
          rw [hoff]
          abel

lemma double_update_sum_cancel_diag
    {ι V A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    (eval : (ι → V) → A)
    (slots X Y XY YX : ι → V) :
    - (∑ q, ∑ p,
        eval
          (Function.update
            (Function.update slots q (Y q))
            p
            (if p = q then XY q else X p)))
      + (∑ q, ∑ p,
        eval
          (Function.update
            (Function.update slots q (X q))
            p
            (if p = q then YX q else Y p)))
      =
    - (∑ q, eval (Function.update slots q (XY q)))
      + (∑ q, eval (Function.update slots q (YX q))) := by
  classical
  let F : ι → ι → A :=
    fun q p =>
      eval
        (Function.update
          (Function.update slots q (Y q))
          p
          (if p = q then XY q else X p))
  let G : ι → ι → A :=
    fun q p =>
      eval
        (Function.update
          (Function.update slots q (X q))
          p
          (if p = q then YX q else Y p))
  let SF : A := ∑ q, ∑ p, F q p
  let SG : A := ∑ q, ∑ p, G q p
  let DF0 : A := ∑ q, F q q
  let DG0 : A := ∑ q, G q q
  let DF : A := ∑ q, eval (Function.update slots q (XY q))
  let DG : A := ∑ q, eval (Function.update slots q (YX q))
  have hswap : ∀ q p, q ≠ p → F q p = G p q := by
    intro q p hqp
    dsimp [F, G]
    have hpq : p ≠ q := fun h' => hqp h'.symm
    rw [ite_eq_right hpq, ite_eq_right hqp]
    exact congrArg eval
      (Function.update_comm hqp (Y q) (X p) slots)
  have hdiag0 : SF - SG = DF0 - DG0 := by
    dsimp [SF, SG, DF0, DG0]
    exact double_sum_sub_eq_diag_sub_diag_of_offdiag_swap F G hswap
  have hDF : DF0 = DF := by
    dsimp [DF0, DF, F]
    refine Finset.sum_congr rfl ?_
    intro q hq
    simp
  have hDG : DG0 = DG := by
    dsimp [DG0, DG, G]
    refine Finset.sum_congr rfl ?_
    intro q hq
    simp
  have hdiag : SF - SG = DF - DG := by
    rw [hdiag0, hDF, hDG]
  change -SF + SG = -DF + DG
  calc
    -SF + SG = -(SF - SG) := by abel
    _ = -(DF - DG) := by rw [hdiag]
    _ = -DF + DG := by abel

lemma sum_update_finCons_of_cons
    {s : ℕ} {V A : Type*} [AddCommMonoid A]
    (F : (Fin (s + 1) → V) → A)
    (head dHead : V) (tail dTail : Fin s → V) :
    (∑ a : Fin (s + 1),
      F (Function.update (Fin.cons head tail : Fin (s + 1) → V) a
        ((Fin.cons dHead dTail : Fin (s + 1) → V) a))) =
      F (Fin.cons dHead tail) +
        ∑ q : Fin s, F (Fin.cons head (Function.update tail q (dTail q))) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.update_cons_zero, Fin.cons_succ, ← Fin.cons_update]

lemma sum_update_finCons
    {s : ℕ} {V A : Type*} [AddCommMonoid A]
    (F : (Fin (s + 1) → V) → A)
    (head : V) (tail : Fin s → V) (d : Fin (s + 1) → V) :
    (∑ a : Fin (s + 1),
      F (Function.update (Fin.cons head tail : Fin (s + 1) → V) a
        (d a))) =
      F (Fin.cons (d 0) tail) +
        ∑ q : Fin s, F (Fin.cons head (Function.update tail q (d q.succ))) := by
  simpa only [Fin.cons_self_tail, Fin.tail] using
    sum_update_finCons_of_cons
      (F := F) (head := head) (dHead := d 0) (tail := tail)
      (dTail := Fin.tail d)

lemma sum_rotate3
    {ι κ ι' A : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [AddCommMonoid A] (F : ι → κ → ι' → A) :
    (∑ i : ι, ∑ k : κ, ∑ j : ι', F i k j) =
      ∑ j : ι', ∑ i : ι, ∑ k : κ, F i k j := by
  calc
    (∑ i : ι, ∑ k : κ, ∑ j : ι', F i k j)
        = ∑ i : ι, ∑ j : ι', ∑ k : κ, F i k j := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_comm]
    _ = ∑ j : ι', ∑ i : ι, ∑ k : κ, F i k j := by
          rw [Finset.sum_comm]

lemma sum_rotate4
    {ι κ ι' κ' A : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] [AddCommMonoid A] (F : ι → κ → ι' → κ' → A) :
    (∑ i : ι, ∑ k : κ, ∑ l : ι', ∑ m : κ', F i k l m) =
      ∑ m : κ', ∑ i : ι, ∑ k : κ, ∑ l : ι', F i k l m := by
  calc
    (∑ i : ι, ∑ k : κ, ∑ l : ι', ∑ m : κ', F i k l m)
        = ∑ i : ι, ∑ k : κ, ∑ m : κ', ∑ l : ι', F i k l m := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.sum_comm]
    _ = ∑ m : κ', ∑ i : ι, ∑ k : κ, ∑ l : ι', F i k l m := by
          rw [sum_rotate3]

lemma sum_rotate4_two
    {ι κ ι' κ' A : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] [AddCommMonoid A] (F : ι → κ → ι' → κ' → A) :
    (∑ i : ι, ∑ k : κ, ∑ l : ι', ∑ m : κ', F i k l m) =
      ∑ l : ι', ∑ m : κ', ∑ i : ι, ∑ k : κ, F i k l m := by
  calc
    (∑ i : ι, ∑ k : κ, ∑ l : ι', ∑ m : κ', F i k l m)
        = ∑ i : ι, ∑ l : ι', ∑ k : κ, ∑ m : κ', F i k l m := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_comm]
    _ = ∑ l : ι', ∑ i : ι, ∑ k : κ, ∑ m : κ', F i k l m := by
          rw [Finset.sum_comm]
    _ = ∑ l : ι', ∑ m : κ', ∑ i : ι, ∑ k : κ, F i k l m := by
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [sum_rotate3]

lemma sum_mul_right3
    {ι κ ι' R : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [NonUnitalNonAssocSemiring R] (F : ι → κ → ι' → R) (c : ι' → R) :
    (∑ j : ι', (∑ i : ι, ∑ k : κ, F i k j) * c j) =
      ∑ i : ι, ∑ k : κ, ∑ j : ι', F i k j * c j := by
  calc
    (∑ j : ι', (∑ i : ι, ∑ k : κ, F i k j) * c j)
        = ∑ j : ι', ∑ i : ι, ∑ k : κ, F i k j * c j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          simp [Finset.sum_mul]
    _ = ∑ i : ι, ∑ k : κ, ∑ j : ι', F i k j * c j := by
          rw [← sum_rotate3]

end DifferentialGeometry.Tensor.SlotAlgebra

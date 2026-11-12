module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis.Order

private theorem exists_lt_apply_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (m : ℕ) :
    ∃ j : ℕ, m < f j := by
  have hge : ∀ n : ℕ, n ≤ f n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt (hf (Nat.lt_succ_self n)))
  exact ⟨m + 1, lt_of_lt_of_le (Nat.lt_succ_self m) (hge (m + 1))⟩

theorem exists_strictMono_forall_shift
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hsub : ∀ (n : ℕ) (φ ψ : ℕ → ℕ), P n φ → StrictMono ψ → P n (φ ∘ ψ))
    (hstep : ∀ (n : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ, StrictMono ψ ∧ P n (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, P n (fun k => φ (n + k)) := by
  classical
  let step : (n : ℕ) → {f : ℕ → ℕ // StrictMono f ∧ ∀ j ≤ n, P j f} →
      {f : ℕ → ℕ // StrictMono f ∧ ∀ j ≤ n + 1, P j f} := fun n Fn =>
    ⟨Fn.1 ∘ (hstep (n + 1) Fn.1 Fn.2.1).choose,
      Fn.2.1.comp (hstep (n + 1) Fn.1 Fn.2.1).choose_spec.1,
      by
        intro j hj
        rcases lt_or_eq_of_le hj with hlt | heq
        · exact hsub j Fn.1 _ (Fn.2.2 j (Nat.lt_succ_iff.mp hlt))
            (hstep (n + 1) Fn.1 Fn.2.1).choose_spec.1
        · subst heq
          exact (hstep (n + 1) Fn.1 Fn.2.1).choose_spec.2⟩
  let base : {f : ℕ → ℕ // StrictMono f ∧ ∀ j ≤ 0, P j f} :=
    ⟨(hstep 0 id strictMono_id).choose,
      (hstep 0 id strictMono_id).choose_spec.1,
      by
        intro j hj
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        simpa using (hstep 0 id strictMono_id).choose_spec.2⟩
  let F : (n : ℕ) → {f : ℕ → ℕ // StrictMono f ∧ ∀ j ≤ n, P j f} := fun n =>
    Nat.rec (motive := fun n => {f : ℕ → ℕ // StrictMono f ∧ ∀ j ≤ n, P j f})
      base step n
  have Fstep : ∀ n : ℕ,
      (F (n + 1)).1 = (F n).1 ∘ (hstep (n + 1) (F n).1 (F n).2.1).choose := by
    intro n
    rfl
  let b : ℕ → ℕ := fun k =>
    Nat.rec ((F 0).1 0)
      (fun k prev => (F (k + 1)).1
        (Classical.choose (exists_lt_apply_of_strictMono (F (k + 1)).2.1 prev))) k
  have bmono : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact Classical.choose_spec (exists_lt_apply_of_strictMono (F (k + 1)).2.1 (b k))
  have bmem : ∀ k : ℕ, b k ∈ Set.range (F k).1 := by
    intro k
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k => exact ⟨_, rfl⟩
  have hnest : ∀ n m : ℕ, n ≤ m → Set.range (F m).1 ⊆ Set.range (F n).1 := by
    intro n m hnm
    revert hnm
    induction m with
    | zero =>
      intro hnm
      have hn : n = 0 := Nat.le_zero.mp hnm
      subst hn
      exact fun _ hx => hx
    | succ m ih =>
      intro hnm
      rcases lt_or_eq_of_le hnm with hlt | heq
      · intro x hx
        rw [Fstep m] at hx
        exact ih (Nat.lt_succ_iff.mp hlt) (Set.range_comp_subset_range _ _ hx)
      · subst heq
        exact fun _ hx => hx
  refine ⟨b, bmono, fun n => ?_⟩
  have hmem : ∀ k : ℕ, b (n + k) ∈ Set.range (F n).1 :=
    fun k => hnest n (n + k) (Nat.le_add_right n k) (bmem (n + k))
  let τ : ℕ → ℕ := fun k => Classical.choose (hmem k)
  have hτspec : ∀ k : ℕ, (F n).1 (τ k) = b (n + k) :=
    fun k => Classical.choose_spec (hmem k)
  have hτmono : StrictMono τ := by
    intro a c hac
    have h1 : b (n + a) < b (n + c) := bmono (Nat.add_lt_add_left hac n)
    have h2 : (F n).1 (τ a) < (F n).1 (τ c) := by
      rw [hτspec a, hτspec c]
      exact h1
    exact (F n).2.1.lt_iff_lt.mp h2
  have htail : (fun k => b (n + k)) = (F n).1 ∘ τ := by
    funext k
    exact (hτspec k).symm
  rw [htail]
  exact hsub n (F n).1 τ ((F n).2.2 n le_rfl) hτmono

theorem exists_strictMono_forall
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ (n : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ, StrictMono ψ ∧ P n (φ ∘ ψ))
    (hsub : ∀ (n : ℕ) (φ ψ : ℕ → ℕ), StrictMono ψ → P n φ → P n (φ ∘ ψ))
    (hextend : ∀ (n : ℕ) (φ : ℕ → ℕ) (m : ℕ), P n (fun k => φ (k + m)) → P n φ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, P n φ := by
  obtain ⟨φ, hφ, htail⟩ := exists_strictMono_forall_shift P (fun n φ ψ hP hψ => hsub n φ ψ hψ hP) hstep
  refine ⟨φ, hφ, fun n => ?_⟩
  exact hextend n φ n (by simpa only [Nat.add_comm] using htail n)

end DifferentialGeometry.Analysis.Order

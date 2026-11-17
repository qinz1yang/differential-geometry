module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace DifferentialGeometry.Analysis.Order

open Filter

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


theorem exists_refine {Tno : ℕ → ℝ} (h : Tendsto Tno atTop atTop) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (Θ : ℕ → ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, Θ n ≤ Tno (φ (ψ n)) := by
  have h' : Tendsto (Tno ∘ φ) atTop atTop := h.comp hφ.tendsto_atTop
  have hev : ∀ n, ∀ᶠ k in atTop, Θ n ≤ (Tno ∘ φ) k := fun n => h'.eventually_ge_atTop (Θ n)
  obtain ⟨ψ, hψ, hψΘ⟩ := Filter.extraction_forall_of_eventually hev
  exact ⟨ψ, hψ, hψΘ⟩

theorem index_mono_transfer (Pr : ℕ → ℕ → Prop)
    (hPr : ∀ m n k, n ≤ m → Pr m k → Pr n k) {φ ψ : ℕ → ℕ} (hφ : ∀ m, Pr m (φ m))
    (hψ : StrictMono ψ) : ∀ n, Pr n (φ (ψ n)) :=
  fun n => hPr (ψ n) n _ (hψ.id_le n) (hφ (ψ n))

theorem exists_common_subseq {Tno : ℕ → ℝ} (h : Tendsto Tno atTop atTop)
    (Pr : ℕ → ℕ → Prop) (hPr : ∀ m n k, n ≤ m → Pr m k → Pr n k)
    (hA4 : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, Pr m (φ m)) (Θ : ℕ → ℝ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ (∀ n, Pr n (χ n)) ∧ ∀ n, Θ n ≤ Tno (χ n) := by
  obtain ⟨φ, hφ, hPφ⟩ := hA4
  obtain ⟨ψ, hψ, hΘ⟩ := exists_refine h hφ Θ
  exact ⟨φ ∘ ψ, hφ.comp hψ, fun n => index_mono_transfer Pr hPr hPφ hψ n, hΘ⟩

theorem natCast_add_one_le_comp_of_strictMono {T : ℕ → ℝ} (hT : ∀ k : ℕ, (k : ℝ) + 1 ≤ T k) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) : ∀ k : ℕ, (k : ℝ) + 1 ≤ T (χ k) := by
  intro k
  have : (k : ℝ) ≤ (χ k : ℝ) := by exact_mod_cast hχ.id_le k
  linarith [hT (χ k)]

theorem eventually_comp_of_strictMono {Q : ℕ → Prop} (hQ : ∀ᶠ k in atTop, Q k) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) : ∀ᶠ n in atTop, Q (χ n) :=
  hχ.tendsto_atTop.eventually hQ

theorem guard_or_native_of_tendsto {nr : ℝ → ℝ} {t r : ℕ → ℝ}
    (htop : Tendsto t atTop atTop) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, nr (t (φ n)) ≤ r (φ n)) ∧
      Tendsto (fun n => t (φ n)) atTop atTop) ∨
      ∀ᶠ n in atTop, r n < nr (t n) := by
  by_cases hfreq : ∃ᶠ n in atTop, nr (t n) ≤ r n
  · obtain ⟨φ, hφ, hguard⟩ := extraction_of_frequently_atTop hfreq
    exact Or.inl ⟨φ, hφ, hguard, htop.comp hφ.tendsto_atTop⟩
  · exact Or.inr (by simpa only [not_frequently, not_le] using hfreq)

theorem map_eq_map_shift {φ : ℕ → ℕ} (hφ : StrictMono φ) (N : ℕ) :
    map φ atTop = map (fun m => m + N) (map (fun m => φ (m + N) - N) atTop) := by
  rw [Filter.map_map]
  have hfun : ((fun m => m + N) ∘ fun m => φ (m + N) - N) = φ ∘ fun m => m + N := by
    funext m
    have h1 : m + N ≤ φ (m + N) := hφ.id_le (m + N)
    change φ (m + N) - N + N = φ (m + N)
    exact Nat.sub_add_cancel (le_trans (Nat.le_add_left N m) h1)
  rw [hfun, ← Filter.map_map, Filter.map_add_atTop_eq_nat]

theorem exists_strictMono_forall_shift_ne :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n k : ℕ, φ (n + k) ≠ n := by
  refine exists_strictMono_forall_shift (fun n φ => ∀ k : ℕ, φ k ≠ n) ?_ ?_
  · intro n φ ψ hφ _ k
    exact hφ (ψ k)
  · intro n φ hφ
    refine ⟨fun k => n + 1 + k, strictMono_nat_of_lt_succ fun k => by omega, ?_⟩
    intro k
    change φ (n + 1 + k) ≠ n
    have h : n + 1 + k ≤ φ (n + 1 + k) := hφ.id_le (n + 1 + k)
    omega

end DifferentialGeometry.Analysis.Order

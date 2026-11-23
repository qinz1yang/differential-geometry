module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Analysis.Order.CommonProfile

@[expose] public section

open DifferentialGeometry.Analysis.Order

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Order

theorem commonProfile_tendsto_zero {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, b n < ε) :
    Tendsto (commonProfile b) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun t => ha.trans (commonProfile_pos hb t)
  · intro ε hε
    obtain ⟨n, hn⟩ := hsmall ε hε
    filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
    exact ((commonProfile_interval_budgets hb n t ht).1).trans hn

theorem exists_decaying_commonProfile {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) :
    ∃ δ : ℝ → ℝ, (∀ t, 0 < δ t) ∧ Antitone δ ∧ (∀ t, δ t < 1) ∧
      Tendsto δ atTop (𝓝 0) ∧
      ∀ (n : ℕ) (t : ℝ), (n : ℝ) ≤ t → δ t < b n ∧ δ t < b (n + 1) := by
  simpa using
    (exists_antitone_tendsto_zero_lt_budgets 0
      (b := fun _ : Fin 1 => b) (fun _ n => hb n))

theorem exists_decaying_commonProfile_sq_mul_lt
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ t → 0 < r t)
    (hranti : AntitoneOn r (Ici 0)) :
    ∃ δ : ℝ → ℝ,
      (∀ t, 0 < δ t) ∧ Antitone δ ∧ (∀ t, δ t < 1) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ (n : ℕ) (t : ℝ), (n : ℝ) ≤ t →
        δ t < b n ∧ δ t < b (n + 1)) ∧
      ∀ u : ℝ, 0 ≤ u → δ u ^ 2 * r u < r (2 * u) / (u + 1) := by
  have hr₀ : 0 < r 0 := hr 0 le_rfl
  let a : ℕ → ℝ := fun n => min (b n) (r (2 * (n : ℝ)) / (((n : ℝ) + 1) * r 0))
  have ha : ∀ n, 0 < a n := by
    intro n
    exact lt_min (hb n) (div_pos (hr _ (by positivity)) (by positivity))
  obtain ⟨δ, hδpos, hδanti, hδlt, hδlim, hbudget⟩ := exists_decaying_commonProfile ha
  refine ⟨δ, hδpos, hδanti, hδlt, hδlim, ?_, ?_⟩
  · intro n t ht
    obtain ⟨h₀, h₁⟩ := hbudget n t ht
    exact ⟨h₀.trans_le (min_le_left _ _), h₁.trans_le (min_le_left _ _)⟩
  · intro u hu
    let n : ℕ := ⌊u⌋₊
    let N : ℕ := n + 1
    have hnu : (n : ℝ) ≤ u := Nat.floor_le hu
    have huN : u < (N : ℝ) := by
      simpa only [N, n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one u
    have hδnext : δ u < r (2 * (N : ℝ)) / (((N : ℝ) + 1) * r 0) :=
      ((hbudget n u hnu).2).trans_le (min_le_right _ _)
    have hδsq : δ u ^ 2 ≤ δ u := by
      simpa only [pow_two, mul_one] using
        mul_le_mul_of_nonneg_left (hδlt u).le (hδpos u).le
    have hru : r u ≤ r 0 := hranti (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) hu hu
    have h2u : 0 ≤ 2 * u := by positivity
    have h2N : 0 ≤ 2 * (N : ℝ) := by positivity
    have hcompare : r (2 * (N : ℝ)) ≤ r (2 * u) :=
      hranti h2u h2N (mul_le_mul_of_nonneg_left huN.le (by norm_num))
    calc
      δ u ^ 2 * r u ≤ δ u ^ 2 * r 0 :=
        mul_le_mul_of_nonneg_left hru (sq_nonneg _)
      _ ≤ δ u * r 0 := mul_le_mul_of_nonneg_right hδsq hr₀.le
      _ < (r (2 * (N : ℝ)) / (((N : ℝ) + 1) * r 0)) * r 0 :=
        mul_lt_mul_of_pos_right hδnext hr₀
      _ = r (2 * (N : ℝ)) / ((N : ℝ) + 1) := by
        rw [div_mul_eq_div_div, div_mul_cancel₀ _ hr₀.ne']
      _ ≤ r (2 * u) / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_right hcompare (by positivity)
      _ ≤ r (2 * u) / (u + 1) :=
        div_le_div_of_nonneg_left (hr _ h2u).le (by positivity)
          (add_le_add huN.le (le_refl (1 : ℝ)))

theorem prefixBudget_mono {b c : ℕ → ℝ} (hbc : ∀ n, b n ≤ c n) (n : ℕ) :
    prefixBudget b n ≤ prefixBudget c n := by
  induction n with
  | zero =>
    exact min_le_min (le_refl _) (div_le_div_of_nonneg_right (hbc 0) (by norm_num))
  | succ n ih =>
    exact min_le_min ih (div_le_div_of_nonneg_right (hbc (n + 1)) (by norm_num))

theorem commonProfile_mono {b c : ℕ → ℝ} (hbc : ∀ n, b n ≤ c n) (t : ℝ) :
    commonProfile b t ≤ commonProfile c t :=
  prefixBudget_mono hbc _

theorem exists_antitone_family_minorant {d : ℕ → ℝ → ℝ}
    (hdpos : ∀ n t, 0 ≤ t → 0 < d n t)
    (hdanti : ∀ n, AntitoneOn (d n) (Ici 0)) :
    ∃ α : ℝ → ℝ → ℝ,
      (∀ A t, 0 ≤ t → 0 < α A t) ∧
      (∀ A, AntitoneOn (α A) (Ici 0)) ∧
      (∀ t, Antitone (fun A => α A t)) ∧
      ∀ A t, 0 ≤ t → α A t < d ⌈A⌉₊ t := by
  refine ⟨fun A t => commonProfile (fun n => d n t) A, ?_, ?_, ?_, ?_⟩
  · intro A t ht
    exact commonProfile_pos (fun n => hdpos n t ht) A
  · intro A s hs t ht hst
    exact commonProfile_mono (fun n => hdanti n hs ht hst) A
  · intro t
    exact commonProfile_antitone _
  · intro A t ht
    exact commonProfile_lt_budget (fun n => hdpos n t ht) A ⌈A⌉₊
      (Nat.ceil_le_floor_add_one A)

theorem exists_decaying_commonProfile_sq_mul_lt_and_diagonal
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ t → 0 < r t)
    (hranti : AntitoneOn r (Ici 0))
    {α : ℝ → ℝ → ℝ} (hαpos : ∀ A t, 0 < A → 0 ≤ t → 0 < α A t)
    (hαtime : ∀ A, 0 < A → AntitoneOn (α A) (Ici 0))
    (hαscale : ∀ t, 0 ≤ t → AntitoneOn (fun A => α A t) (Ioi 0)) :
    ∃ δ : ℝ → ℝ,
      (∀ t, 0 < δ t) ∧ Antitone δ ∧ (∀ t, δ t < 1) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ (n : ℕ) (t : ℝ), (n : ℝ) ≤ t →
        δ t < b n ∧ δ t < b (n + 1)) ∧
      (∀ u : ℝ, 0 ≤ u → δ u ^ 2 * r u < r (2 * u) / (u + 1)) ∧
      ∀ t : ℝ, 0 < t → δ t < α (2 * t) (2 * t) := by
  let a : ℕ → ℝ := fun n =>
    min (b n) (α (2 * ((n : ℝ) + 1)) (2 * ((n : ℝ) + 1)))
  have ha : ∀ n, 0 < a n := by
    intro n
    exact lt_min (hb n) (hαpos _ _ (by positivity) (by positivity))
  obtain ⟨δ, hδpos, hδanti, hδlt, hδlim, hbudget, hsq⟩ :=
    exists_decaying_commonProfile_sq_mul_lt ha hr hranti
  refine ⟨δ, hδpos, hδanti, hδlt, hδlim, ?_, hsq, ?_⟩
  · intro n t ht
    obtain ⟨h₀, h₁⟩ := hbudget n t ht
    exact ⟨h₀.trans_le (min_le_left _ _), h₁.trans_le (min_le_left _ _)⟩
  · intro t ht
    have hsample : δ t <
        α (2 * ((⌊t⌋₊ : ℝ) + 1)) (2 * ((⌊t⌋₊ : ℝ) + 1)) :=
      ((hbudget ⌊t⌋₊ t (Nat.floor_le ht.le)).1).trans_le (min_le_right _ _)
    have hcompare : 2 * t ≤ 2 * ((⌊t⌋₊ : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one t).le (by norm_num)
    have h2t : 0 < 2 * t := mul_pos (by norm_num) ht
    have hsamplepos : 0 < 2 * ((⌊t⌋₊ : ℝ) + 1) := by positivity
    have hscale :
        α (2 * ((⌊t⌋₊ : ℝ) + 1)) (2 * ((⌊t⌋₊ : ℝ) + 1)) ≤
          α (2 * t) (2 * ((⌊t⌋₊ : ℝ) + 1)) :=
      hαscale _ hsamplepos.le h2t hsamplepos hcompare
    have htime : α (2 * t) (2 * ((⌊t⌋₊ : ℝ) + 1)) ≤ α (2 * t) (2 * t) :=
      hαtime _ h2t h2t.le hsamplepos.le hcompare
    exact hsample.trans_le (hscale.trans htime)

end DifferentialGeometry.Analysis.Order

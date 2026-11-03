module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

universe u v

theorem exists_bad_between_of_left_accumulation
    {T : Type u} {X : T → Type v} {time : T → ℝ} {Bad : ∀ t, X t → Prop}
    {a σ δ : ℝ}
    (h : ∀ ε > 0, ∃ t z, σ - ε < time t ∧ time t < σ ∧ Bad t z)
    (ha : a < σ) (hδ : 0 < δ) :
    ∃ (t : T) (z : X t), a < time t ∧ time t < σ ∧ σ - time t < δ ∧ Bad t z := by
  obtain ⟨t, z, ht, hs, hb⟩ := h (min (σ - a) δ) (lt_min (sub_pos.mpr ha) hδ)
  have h1 := min_le_left (σ - a) δ
  have h2 := min_le_right (σ - a) δ
  exact ⟨t, z, by linarith, hs, by linarith, hb⟩

theorem exists_seq_tendsto_mul_sub_of_left_accumulation_with_extra
    {T : ℕ → Type u} {X : ∀ n, T n → Type v} {time : ∀ n, T n → ℝ}
    {Bad : ∀ n t, X n t → Prop} {a σ R : ℕ → ℝ}
    {Extra : ∀ n t, X n t → Prop}
    (h : ∀ n, ∀ ε > 0,
      ∃ (t : T n) (z : X n t), σ n - ε < time n t ∧ time n t < σ n ∧
        Bad n t z ∧ Extra n t z)
    (ha : ∀ n, a n < σ n) (hR : ∀ n, 0 < R n) :
    ∃ (t : ∀ n, T n) (z : ∀ n, X n (t n)),
      (∀ n, a n < time n (t n) ∧ time n (t n) < σ n ∧ Bad n (t n) (z n) ∧
        Extra n (t n) (z n)) ∧
      Tendsto (fun n => R n * (σ n - time n (t n))) atTop (𝓝 0) := by
  have key (n : ℕ) : ∃ (t : T n) (z : X n t),
      a n < time n t ∧ time n t < σ n ∧ Bad n t z ∧ Extra n t z ∧
      R n * (σ n - time n t) ≤ 1 / ((n : ℝ) + 1) := by
    let ε : ℝ := min (σ n - a n) (1 / (((n : ℝ) + 1) * R n))
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hright : 0 < 1 / (((n : ℝ) + 1) * R n) :=
      one_div_pos.mpr (mul_pos hn (hR n))
    have hε : 0 < ε := lt_min (sub_pos.mpr (ha n)) hright
    obtain ⟨t, z, ht, hs, hb, hextra⟩ := h n ε hε
    have hlow : a n < time n t := by
      have := min_le_left (σ n - a n) (1 / (((n : ℝ) + 1) * R n))
      linarith
    have hgap : σ n - time n t < 1 / (((n : ℝ) + 1) * R n) := by
      have hg : σ n - time n t < ε := by linarith
      have := min_le_right (σ n - a n) (1 / (((n : ℝ) + 1) * R n))
      linarith
    have hbudget : R n * (σ n - time n t) < 1 / ((n : ℝ) + 1) := by
      calc
        R n * (σ n - time n t) < R n * (1 / (((n : ℝ) + 1) * R n)) :=
          mul_lt_mul_of_pos_left hgap (hR n)
        _ = 1 / ((n : ℝ) + 1) := by
          field_simp [ne_of_gt (hR n)]
    exact ⟨t, z, hlow, hs, hb, hextra, hbudget.le⟩
  choose t z ht hs hb hextra hbudget using key
  refine ⟨t, z, fun n => ⟨ht n, hs n, hb n, hextra n⟩, ?_⟩
  apply squeeze_zero
    (fun n => mul_nonneg (hR n).le (sub_nonneg.mpr (hs n).le))
    (fun n => hbudget n) tendsto_one_div_add_atTop_nhds_zero_nat

theorem exists_seq_tendsto_mul_sub_of_left_accumulation
    {T : ℕ → Type u} {X : ∀ n, T n → Type v} {time : ∀ n, T n → ℝ}
    {Bad : ∀ n t, X n t → Prop} {a σ R : ℕ → ℝ}
    (h : ∀ n, ∀ ε > 0, ∃ t z, σ n - ε < time n t ∧ time n t < σ n ∧ Bad n t z)
    (ha : ∀ n, a n < σ n) (hR : ∀ n, 0 < R n) :
    ∃ (t : ∀ n, T n) (z : ∀ n, X n (t n)),
      (∀ n, a n < time n (t n) ∧ time n (t n) < σ n ∧ Bad n (t n) (z n)) ∧
      Tendsto (fun n => R n * (σ n - time n (t n))) atTop (𝓝 0) := by
  simpa using exists_seq_tendsto_mul_sub_of_left_accumulation_with_extra
    (Extra := fun _ _ _ => True)
    (fun n ε hε => by
      obtain ⟨t, z, ht, hs, hb⟩ := h n ε hε
      exact ⟨t, z, ht, hs, hb, trivial⟩) ha hR

end DifferentialGeometry.Analysis.Calculus

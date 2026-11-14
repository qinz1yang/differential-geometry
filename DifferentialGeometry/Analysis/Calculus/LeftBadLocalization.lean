module

public import DifferentialGeometry.Analysis.Calculus.LeftAccumulation
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Calculus

universe u v

def LeftBadAt {T : Type u} {X : T → Type v} (time : T → ℝ)
    (Bad : ∀ t, X t → Prop) (σ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (t : T) (z : X t),
    σ - δ < time t ∧ time t < σ ∧ Bad t z

def LeftLocalizedBadAt {T : Type u} {X : T → Type v} (time : T → ℝ)
    (Bad : ∀ t, X t → Prop) (scalar : ∀ t, X t → ℝ)
    (seedDistance : ∀ t, X t → ℝ≥0∞) (σ R L : ℝ) (D0 : ℝ≥0∞) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ (t : T) (z : X t),
    σ - δ < time t ∧ time t < σ ∧ Bad t z ∧
      |scalar t z / R - 1| < ε ∧
      seedDistance t z ≤ D0 + ENNReal.ofReal (L / (4 * Real.sqrt R))

theorem LeftLocalizedBadAt.leftBadAt {T : Type u} {X : T → Type v}
    {time : T → ℝ} {Bad : ∀ t, X t → Prop} {scalar : ∀ t, X t → ℝ}
    {seedDistance : ∀ t, X t → ℝ≥0∞} {σ R L : ℝ} {D0 : ℝ≥0∞}
    (h : LeftLocalizedBadAt time Bad scalar seedDistance σ R L D0) :
    LeftBadAt time Bad σ := by
  intro δ hδ
  obtain ⟨t, z, ht, hs, hb, -, -⟩ := h δ hδ 1 one_pos
  exact ⟨t, z, ht, hs, hb⟩

theorem localized_constant_model :
    LeftLocalizedBadAt (id : ℝ → ℝ) (fun _ (_ : Unit) => True)
      (fun _ _ => 1) (fun _ _ => 0) 0 1 1 0 := by
  intro δ hδ ε hε
  refine ⟨-δ / 2, (), ?_, ?_, trivial, ?_, ?_⟩
  · dsimp
    linarith
  · dsimp
    linarith
  · simpa using hε
  · exact zero_le

theorem leftBadAt_not_localized_scalar :
    LeftBadAt (id : ℝ → ℝ) (fun _ (_ : Unit) => True) 0 ∧
      ¬ LeftLocalizedBadAt (id : ℝ → ℝ) (fun _ (_ : Unit) => True)
        (fun _ _ => 0) (fun _ _ => 0) 0 1 1 0 := by
  refine ⟨localized_constant_model.leftBadAt, ?_⟩
  intro h
  obtain ⟨t, z, -, -, -, hq, -⟩ := h 1 one_pos (1 / 2) (by norm_num)
  norm_num at hq

theorem leftBadAt_not_localized_distance :
    LeftBadAt (id : ℝ → ℝ) (fun _ (_ : Unit) => True) 0 ∧
      ¬ LeftLocalizedBadAt (id : ℝ → ℝ) (fun _ (_ : Unit) => True)
        (fun _ _ => 1) (fun _ _ => 1) 0 1 1 0 := by
  refine ⟨localized_constant_model.leftBadAt, ?_⟩
  intro h
  obtain ⟨t, z, -, -, -, -, hd⟩ := h 1 one_pos 1 one_pos
  norm_num at hd

theorem LeftBadAt.exists_in_slab {T : Type u} {X : T → Type v}
    {time : T → ℝ} {Bad : ∀ t, X t → Prop} {a σ δ : ℝ}
    (h : LeftBadAt time Bad σ) (ha : a < σ) (hδ : 0 < δ) :
    ∃ (t : T) (z : X t), a < time t ∧ time t < σ ∧
      σ - time t < δ ∧ Bad t z := by
  exact DifferentialGeometry.Analysis.Calculus.exists_bad_between_of_left_accumulation
    h ha hδ

theorem scaled_left_bad_sequence {T : ℕ → Type u} {X : ∀ n, T n → Type v}
    {time : ∀ n, T n → ℝ} {Bad : ∀ n t, X n t → Prop} {a σ R : ℕ → ℝ}
    (h : ∀ n, LeftBadAt (time n) (Bad n) (σ n))
    (ha : ∀ n, a n < σ n) (hR : ∀ n, 0 < R n) :
    ∃ (t : ∀ n, T n) (z : ∀ n, X n (t n)),
      (∀ n, a n < time n (t n) ∧ time n (t n) < σ n ∧ Bad n (t n) (z n)) ∧
      Tendsto (fun n => R n * (σ n - time n (t n))) atTop (𝓝 0) := by
  exact DifferentialGeometry.Analysis.Calculus.exists_seq_tendsto_mul_sub_of_left_accumulation
    h ha hR

theorem LeftLocalizedBadAt.exists_rerun_parameters {T : Type u} {X : T → Type v}
    {time : T → ℝ} {Bad : ∀ t, X t → Prop} {scalar : ∀ t, X t → ℝ}
    {seedDistance : ∀ t, X t → ℝ≥0∞} {a σ R L : ℝ} {D0 : ℝ≥0∞}
    (h : LeftLocalizedBadAt time Bad scalar seedDistance σ R L D0)
    (ha : a < σ) (hR : 0 < R) (hL : 0 < L) :
    ∃ (t : T) (z : X t), a < time t ∧ time t < σ ∧ Bad t z ∧
      R / 2 ≤ scalar t z ∧ σ - time t ≤ L ^ 2 / (2 * R) ∧
      seedDistance t z ≤ D0 + ENNReal.ofReal (L / (4 * Real.sqrt R)) := by
  have hδ : 0 < min (σ - a) (L ^ 2 / (2 * R)) :=
    lt_min (sub_pos.mpr ha) (by positivity)
  obtain ⟨t, z, ht, hs, hb, hq, hd⟩ := h _ hδ (1 / 2) (by norm_num)
  have h1 := min_le_left (σ - a) (L ^ 2 / (2 * R))
  have h2 := min_le_right (σ - a) (L ^ 2 / (2 * R))
  have hlo := (abs_lt.mp hq).1
  have hhalf : (1 / 2 : ℝ) < scalar t z / R := by linarith
  have hh := (lt_div_iff₀ hR).mp hhalf
  exact ⟨t, z, by linarith, hs, hb, by linarith, by linarith, hd⟩

end DifferentialGeometry.Analysis.Calculus

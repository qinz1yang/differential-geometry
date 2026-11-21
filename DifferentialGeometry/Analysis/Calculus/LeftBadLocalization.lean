module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ENNReal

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


theorem localized_left_bad_sequence {T : ℕ → Type u} {X : ∀ n, T n → Type v}
    {time : ∀ n, T n → ℝ} {Bad : ∀ n t, X n t → Prop}
    {scalar : ∀ n t, X n t → ℝ} {seedDistance : ∀ n t, X n t → ℝ≥0∞}
    {a σ R L : ℕ → ℝ} {D0 : ℕ → ℝ≥0∞}
    (h : ∀ n, LeftLocalizedBadAt (time n) (Bad n) (scalar n) (seedDistance n)
      (σ n) (R n) (L n) (D0 n))
    (ha : ∀ n, a n < σ n) (hR : ∀ n, 0 < R n) (hL : ∀ n, 0 < L n) :
    ∃ (t : ∀ n, T n) (z : ∀ n, X n (t n)),
      (∀ n, a n < time n (t n) ∧ time n (t n) < σ n ∧ Bad n (t n) (z n) ∧
        R n / 2 ≤ scalar n (t n) (z n) ∧
        σ n - time n (t n) ≤ L n ^ 2 / (2 * R n) ∧
        seedDistance n (t n) (z n) ≤
          D0 n + ENNReal.ofReal (L n / (4 * Real.sqrt (R n)))) ∧
      Tendsto (fun n => R n * (σ n - time n (t n))) atTop (𝓝 0) ∧
      Tendsto (fun n => scalar n (t n) (z n) / R n) atTop (𝓝 1) := by
  let Extra : ∀ n (t : T n), X n t → Prop := fun n t z =>
    R n / 2 ≤ scalar n t z ∧
    σ n - time n t ≤ L n ^ 2 / (2 * R n) ∧
    seedDistance n t z ≤ D0 n + ENNReal.ofReal (L n / (4 * Real.sqrt (R n))) ∧
    R n * (σ n - time n t) ≤ 1 / ((n : ℝ) + 1) ∧
    |scalar n t z / R n - 1| ≤ 1 / ((n : ℝ) + 1)
  have hExtra : ∀ n, ∀ ε > 0,
      ∃ (t : T n) (z : X n t), σ n - ε < time n t ∧ time n t < σ n ∧
        Bad n t z ∧ Extra n t z := by
    intro n ε hε
    have hr := hR n
    have hl := hL n
    let δ := min ε (min (σ n - a n)
      (min (L n ^ 2 / (2 * R n)) ((1 / ((n : ℝ) + 1)) / R n)))
    have hδ : 0 < δ :=
      lt_min hε (lt_min (sub_pos.mpr (ha n)) (lt_min (by positivity) (by positivity)))
    have hε' : 0 < min (1 / 2 : ℝ) (1 / ((n : ℝ) + 1)) :=
      lt_min (by norm_num) (by positivity)
    obtain ⟨t, z, ht, hs, hb, hq, hd⟩ := h n δ hδ _ hε'
    have hδε : δ ≤ ε := min_le_left _ _
    have hd1 : δ ≤ σ n - a n := (min_le_right _ _).trans (min_le_left _ _)
    have hdY : δ ≤ min (L n ^ 2 / (2 * R n)) ((1 / ((n : ℝ) + 1)) / R n) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hd2 : δ ≤ L n ^ 2 / (2 * R n) := hdY.trans (min_le_left _ _)
    have hd3 : δ ≤ (1 / ((n : ℝ) + 1)) / R n := hdY.trans (min_le_right _ _)
    have hq1 := hq.trans_le (min_le_left _ _)
    have hq2 := hq.le.trans (min_le_right _ _)
    have hhalf : (1 / 2 : ℝ) < scalar n t z / R n := by
      have := (abs_lt.mp hq1).1
      linarith
    have hh := (lt_div_iff₀ hr).mp hhalf
    have hgap : σ n - time n t < (1 / ((n : ℝ) + 1)) / R n := by linarith
    have hbudget := (lt_div_iff₀ hr).mp hgap
    have hlow : a n < time n t := by linarith
    exact ⟨t, z, by linarith, hs, hb, by linarith, by linarith, hd, by nlinarith, hq2⟩
  obtain ⟨t, z, hmain, hlim⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_seq_tendsto_mul_sub_of_left_accumulation_with_extra
      (Extra := Extra) hExtra ha hR
  have hratio_abs : ∀ n, |scalar n (t n) (z n) / R n - 1| ≤ 1 / ((n : ℝ) + 1) :=
    fun n => (hmain n).2.2.2.2.2.2.2
  refine ⟨t, z, fun n => ⟨(hmain n).1, (hmain n).2.1, (hmain n).2.2.1,
    (hmain n).2.2.2.1, (hmain n).2.2.2.2.1, (hmain n).2.2.2.2.2.1⟩, hlim, ?_⟩
  have habs := squeeze_zero (fun n => abs_nonneg _) hratio_abs
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply Metric.tendsto_nhds.mpr
  intro ε₀ hε₀
  filter_upwards [habs.eventually (eventually_lt_nhds hε₀)] with n hn
  rwa [Real.dist_eq]

end DifferentialGeometry.Analysis.Calculus

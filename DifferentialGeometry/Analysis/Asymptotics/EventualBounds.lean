module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import DifferentialGeometry.Analysis.Real.Inequalities
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Analysis

theorem eventually_le_mul_of_forall_nat_mul_le
    {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x)
    (h : ∀ m : ℕ, ∀ᶠ x in l, ((m : ℝ) + 1) * f x ≤ g x)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x in l, f x ≤ C * g x := by
  obtain ⟨m, hm⟩ := exists_nat_ge C⁻¹
  filter_upwards [h m] with x hx
  have hm1 : 1 ≤ C * ((m : ℝ) + 1) := by
    have hm' : C⁻¹ ≤ (m : ℝ) + 1 := by linarith
    calc (1 : ℝ) = C * C⁻¹ := (mul_inv_cancel₀ hC.ne').symm
      _ ≤ C * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hm' hC.le
  have hpos : 0 < C * ((m : ℝ) + 1) := lt_of_lt_of_le one_pos hm1
  have hinv : (C * ((m : ℝ) + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hfx := hf x
  calc f x = (C * ((m : ℝ) + 1))⁻¹ * (C * ((m : ℝ) + 1) * f x) := by
        field_simp
    _ ≤ 1 * (C * ((m : ℝ) + 1) * f x) :=
        mul_le_mul_of_nonneg_right hinv (mul_nonneg hpos.le hfx)
    _ = C * (((m : ℝ) + 1) * f x) := by ring
    _ ≤ C * g x := mul_le_mul_of_nonneg_left hx hC.le


theorem eventually_map_shift_strictMono {P : ℕ → Prop} (N : ℕ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (∀ᶠ n in map φ atTop, P n) ↔ ∀ᶠ k in map (fun m => φ (m + N) - N) atTop, P (k + N) := by
  have he : ∀ m, φ (m + N) - N + N = φ (m + N) := fun m =>
    Nat.sub_add_cancel ((Nat.le_add_left N m).trans (hφ.id_le (m + N)))
  rw [Filter.eventually_map, Filter.eventually_map]
  simp only [he]
  constructor
  · intro h
    exact (tendsto_add_atTop_nat N).eventually h
  · intro h
    obtain ⟨K, hK⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨K + N, fun n hn => ?_⟩
    have hNn : N ≤ n := (Nat.le_add_left N K).trans hn
    have hnK : K ≤ n - N := by omega
    simpa [Nat.sub_add_cancel hNn] using hK (n - N) hnK

theorem exists_le_and_ge_inv_of_tendsto_zero (β : ℝ → ℝ) (hβ : ∀ t, 0 < β t)
    (hβ0 : Filter.Tendsto β Filter.atTop (nhds 0)) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    ∃ Tb : ℝ, ∀ t : ℝ, Tb ≤ t → β t ≤ δ ∧ M ≤ (β t)⁻¹ := by
  obtain ⟨Tb, hTb⟩ := Filter.eventually_atTop.1
    ((hβ0.eventually (gt_mem_nhds hδ)).and (hβ0.eventually (gt_mem_nhds (inv_pos.2 hM))))
  refine ⟨Tb, fun t ht => ⟨(hTb t ht).1.le, ?_⟩⟩
  have h := inv_anti₀ (hβ t) (hTb t ht).2.le
  rwa [inv_inv] at h

theorem tendsto_mul_atTop_of_pos_le (theta : ℝ) (htheta : 0 < theta)
    (t Q : ℕ → ℝ) (ht : ∀ i, theta ≤ t i) (hQ : Tendsto Q atTop atTop) :
    Tendsto (fun i => t i * Q i) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  by_cases hB : B ≤ 0
  · filter_upwards [hQ.eventually_ge_atTop 0] with i hi
    have hti : 0 ≤ t i := htheta.le.trans (ht i)
    nlinarith [mul_nonneg hti hi]
  · have hB0 : 0 < B := lt_of_not_ge hB
    filter_upwards [hQ.eventually_ge_atTop (B / theta)] with i hi
    have hQ0 : 0 ≤ Q i := (div_nonneg hB0.le htheta.le).trans hi
    have h1 : B ≤ theta * Q i := by
      have hmul := mul_le_mul_of_nonneg_left hi htheta.le
      rwa [mul_div_cancel₀ B (ne_of_gt htheta)] at hmul
    have h2 : theta * Q i ≤ t i * Q i := mul_le_mul_of_nonneg_right (ht i) hQ0
    linarith

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis.Asymptotics

theorem tendsto_Tn_atTop_of_scale_le {Tn c : ℕ → ℝ} {C : ℝ} (hc : ∀ k, 0 < c k)
    (hbd : ∀ k, c k ≤ C) (hlate : ∀ k : ℕ, (k : ℝ) + 1 ≤ c k * Tn k) :
    Tendsto Tn atTop atTop := by
  have hC : 0 < C := (hc 0).trans_le (hbd 0)
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / C) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const hC
  refine tendsto_atTop_mono (fun k => ?_) h1
  rw [div_le_iff₀ hC]
  have hTk : 0 ≤ Tn k := by
    by_contra h
    have := mul_neg_of_pos_of_neg (hc k) (not_le.mp h)
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith [hlate k]
  calc (k : ℝ) + 1 ≤ c k * Tn k := hlate k
    _ ≤ C * Tn k := mul_le_mul_of_nonneg_right (hbd k) hTk
    _ = Tn k * C := mul_comm _ _

theorem tendsto_atTop_of_nat_succ_le {T : ℕ → ℝ} (h : ∀ n : ℕ, (n : ℝ) + 1 ≤ T n) :
    Tendsto T atTop atTop :=
  tendsto_atTop_mono h (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem exists_slow_reindex (T : ℕ → ℝ) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ∀ᶠ n in atTop, ∀ i, n ≤ i → T (σ n) ≤ s i := by
  classical
  have hN : ∀ m, ∃ N : ℕ, ∀ i, N ≤ i → T m ≤ s i := fun m =>
    eventually_atTop.mp (hs.eventually_ge_atTop (T m))
  let N : ℕ → ℕ := fun m => Nat.find (hN m)
  have hNspec : ∀ m i, N m ≤ i → T m ≤ s i := fun m => Nat.find_spec (hN m)
  let σ : ℕ → ℕ := fun n => Nat.findGreatest (fun m => N m ≤ n) n
  refine ⟨σ, tendsto_atTop.mpr fun m₀ => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max m₀ (N m₀))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn i hi
    have hσ : N (σ n) ≤ n := Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) hn
    exact hNspec _ _ (hσ.trans hi)

theorem three_div_le_of_tendsto {R : ℕ → ℝ} {Qb : ℝ} (hQb : 1 ≤ Qb)
    (hRlim : Tendsto R atTop atTop) :
    ∀ᶠ k in atTop, 3 / (1 : ℝ) ^ 2 ≤ 2 * (Qb * R k) := by
  filter_upwards [hRlim.eventually_ge_atTop (3 / 2)] with k hk
  have h1 : (3 : ℝ) / 1 ^ 2 = 3 := by norm_num
  have h2 := mul_le_mul hQb hk (by norm_num) (by linarith)
  rw [h1]
  linarith

theorem exists_not_le_of_tendsto_atTop_mul_pos {Q : ℝ → ℝ} (hQ : Tendsto Q atTop atTop)
    {h : ℝ} (hh : 0 < h) (Cb : ℝ) : ∃ v : ℝ, ¬ (2 * Q v * h ≤ Cb) := by
  obtain ⟨v, hv⟩ := (hQ.eventually_gt_atTop (Cb / (2 * h))).exists
  refine ⟨v, fun hle => ?_⟩
  have h2 : Cb / (2 * h) * (2 * h) = Cb := div_mul_cancel₀ Cb (by positivity)
  have h3 := mul_lt_mul_of_pos_right hv (by positivity : 0 < 2 * h)
  nlinarith

theorem exists_uniformly_locally_bounded_not_globally_bounded :
    ∃ f : ℕ → ℕ → ℝ, ∃ d : ℕ → ℕ → ℝ,
      (∀ rho : ℝ, 0 < rho → ∃ C : ℝ, ∀ i n, d i n ≤ rho → f i n ≤ C) ∧
        ¬ ∃ C : ℝ, ∀ i n, f i n ≤ C := by
  refine ⟨fun _ n => (n : ℝ), fun _ n => (n : ℝ), ?_, ?_⟩
  · intro rho _h
    exact ⟨rho, fun _ n hn => hn⟩
  · rintro ⟨C, hC⟩
    have h₁ : ((Nat.ceil (C + 1) : ℕ) : ℝ) ≤ C := hC 0 (Nat.ceil (C + 1))
    have h₂ : C + 1 ≤ ((Nat.ceil (C + 1) : ℕ) : ℝ) := Nat.le_ceil (C + 1)
    linarith

theorem tendsto_recenteredDepth {iota : Type*} {l : Filter iota}
    {Hd s : iota → ℝ} {B : ℝ} (hB : 0 < B)
    (hHd : Filter.Tendsto Hd l Filter.atTop)
    (hs : ∀ᶠ i in l, -(Hd i / 2) ≤ s i) :
    Filter.Tendsto (fun i => B * (Hd i + s i)) l Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun b => ?_
  filter_upwards [hHd.eventually_ge_atTop (2 * b / B), hs] with i hi hsi
  have hmul := (div_le_iff₀ hB).1 hi
  have hhalf := DifferentialGeometry.Analysis.Real.recenteredDepth_ge_half hB.le hsi
  nlinarith


end DifferentialGeometry.Analysis.Asymptotics

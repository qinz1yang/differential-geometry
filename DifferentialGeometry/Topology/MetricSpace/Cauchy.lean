module

public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators

theorem cauchySeq_of_norm_sub_sq_le_sum {X : Type*} [SeminormedAddCommGroup X]
    {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)]
    {F : ℕ → X} {f : (i : ι) → X → Y i} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖x - y‖ ^ 2 ≤ C * (∑ i, ‖f i x - f i y‖ ^ 2))
    (hf : ∀ i, CauchySeq (fun n => f i (F n))) : CauchySeq F := by
  classical
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let D : ℝ := (C + 1) * ((Fintype.card ι : ℝ) + 1)
  have hDpos : 0 < D := mul_pos (by linarith) (by positivity)
  let δ : ℝ := ε / (2 * Real.sqrt D)
  have hδpos : 0 < δ := by
    exact div_pos hε (mul_pos (by norm_num) (Real.sqrt_pos.mpr hDpos))
  have hcoord : ∀ i : ι, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖f i (F m) - f i (F n)‖ ≤ δ := by
    intro i
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp (hf i)) δ hδpos
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist := hN m hm n hn
    rw [dist_eq_norm] at hdist
    exact hdist.le
  choose N hN using hcoord
  let Nmax : ℕ := Finset.univ.sup N
  refine ⟨Nmax, fun m hm n hn => ?_⟩
  have hN_le : ∀ i : ι, N i ≤ Nmax := by
    intro i
    exact Finset.le_sup (s := Finset.univ) (f := N) (Finset.mem_univ i)
  have hsum : ∑ i, ‖f i (F m) - f i (F n)‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * δ ^ 2 := by
    calc
      ∑ i, ‖f i (F m) - f i (F n)‖ ^ 2 ≤ ∑ _i : ι, δ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hN i m (hN_le i |>.trans hm)
          n (hN_le i |>.trans hn)) 2
      _ = (Fintype.card ι : ℝ) * δ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hCC : C * (Fintype.card ι : ℝ) ≤ D := by
    have hcard : (0 : ℝ) ≤ Fintype.card ι := by positivity
    dsimp [D]
    nlinarith [mul_nonneg hC hcard]
  have hmain : ‖F m - F n‖ ^ 2 ≤ D * δ ^ 2 := by
    calc
      ‖F m - F n‖ ^ 2 ≤ C * ∑ i, ‖f i (F m) - f i (F n)‖ ^ 2 := h _ _
      _ ≤ C * ((Fintype.card ι : ℝ) * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hC
      _ ≤ D * δ ^ 2 := by
        rw [show C * ((Fintype.card ι : ℝ) * δ ^ 2) =
            (C * (Fintype.card ι : ℝ)) * δ ^ 2 from by ring]
        exact mul_le_mul_of_nonneg_right hCC (sq_nonneg δ)
  have hDdelta : D * δ ^ 2 = (ε / 2) ^ 2 := by
    dsimp [δ]
    rw [div_pow]
    have hsqrt_sq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hDpos.le
    rw [mul_pow, hsqrt_sq]
    norm_num
    field_simp [ne_of_gt hDpos]
    ring
  have hsq : ‖F m - F n‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rwa [hDdelta] at hmain
  have hnorm_le : ‖F m - F n‖ ≤ ε / 2 :=
    abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  rw [dist_eq_norm]
  linarith

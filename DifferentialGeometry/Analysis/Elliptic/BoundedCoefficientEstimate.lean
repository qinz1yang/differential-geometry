module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

private lemma abs_fderiv_single_le_norm
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (m : Fin n) :
    |fderiv ℝ f y (EuclideanSpace.single m (1 : ℝ))| ≤ ‖fderiv ℝ f y‖ := by
  have h := (fderiv ℝ f y).le_opNorm (EuclideanSpace.single m (1 : ℝ))
  have h1 : ‖EuclideanSpace.single m (1 : ℝ)‖ = 1 := by simp
  rw [h1, mul_one] at h
  exact h

private lemma abs_secondPartial_le_iteratedFDeriv_two
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (k l : Fin n)
    (hf : ContDiffAt ℝ 2 f y) :
    |fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single k (1 : ℝ))) y
      (EuclideanSpace.single l (1 : ℝ))| ≤ ‖iteratedFDeriv ℝ 2 f y‖ := by
  classical
  have hf_fderiv_cd1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := by
    have h2 : ContDiffAt ℝ ((1 : ℕ) + 1) f y := by
      change ContDiffAt ℝ 2 f y
      exact hf
    exact h2.fderiv_right_succ
  have hf_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) y :=
    hf_fderiv_cd1.differentiableAt_one
  set ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k (1 : ℝ)
  set el : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single l (1 : ℝ)
  set evalEk : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ek with hEvalEk_def
  have h_apply_def :
      (fun z => fderiv ℝ f z ek) = evalEk ∘ (fderiv ℝ f) := by
    funext z
    rfl
  have h_diff_evalEk : DifferentiableAt ℝ evalEk (fderiv ℝ f y) :=
    evalEk.differentiable.differentiableAt
  have h_fderiv_evalEk_at :
      fderiv ℝ evalEk (fderiv ℝ f y) = evalEk :=
    ContinuousLinearMap.fderiv evalEk
  have h_diff_app : DifferentiableAt ℝ
      (fun z => fderiv ℝ f z ek) y :=
    h_diff_evalEk.comp y hf_fderiv_diff
  have h_fderiv_app :
      fderiv ℝ (fun z => fderiv ℝ f z ek) y =
        evalEk.comp (fderiv ℝ (fderiv ℝ f) y) := by
    rw [h_apply_def]
    rw [fderiv_comp y h_diff_evalEk hf_fderiv_diff]
    rw [h_fderiv_evalEk_at]
  have h_eval_el :
      fderiv ℝ (fun z => fderiv ℝ f z ek) y el =
        fderiv ℝ (fderiv ℝ f) y el ek := by
    rw [h_fderiv_app]
    simp [evalEk, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
  have h_two_apply :
      iteratedFDeriv ℝ 2 f y (![el, ek] : Fin 2 → _) =
        fderiv ℝ (fderiv ℝ f) y el ek := by
    have := iteratedFDeriv_two_apply (𝕜 := ℝ) f y (![el, ek])
    simpa using this
  have h_opNorm :
      ‖iteratedFDeriv ℝ 2 f y (![el, ek] : Fin 2 → _)‖ ≤
        ‖iteratedFDeriv ℝ 2 f y‖ *
          ∏ i : Fin 2, ‖(![el, ek] : Fin 2 → _) i‖ :=
    (iteratedFDeriv ℝ 2 f y).le_opNorm _
  have h_norm_el : ‖el‖ = 1 := by simp [el]
  have h_norm_ek : ‖ek‖ = 1 := by simp [ek]
  have h_prod : (∏ i : Fin 2, ‖(![el, ek] : Fin 2 → _) i‖) = 1 := by
    rw [Fin.prod_univ_two]
    simp [h_norm_el, h_norm_ek]
  have h_value :
      fderiv ℝ (fun z => fderiv ℝ f z ek) y el =
        iteratedFDeriv ℝ 2 f y (![el, ek] : Fin 2 → _) := by
    rw [h_eval_el, ← h_two_apply]
  rw [h_value]
  have h := h_opNorm
  rw [h_prod, mul_one] at h
  simpa only [Real.norm_eq_abs] using h

private lemma univ_sum_sq_le_card_mul_sum_sq
    {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
  classical
  simpa only [Finset.card_univ] using
    (sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset ι)) (f := f))

private lemma double_univ_sum_sq_le_cards_mul_sum_sq
    {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    (∑ i, ∑ j, f i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
        ∑ i, ∑ j, f i j ^ 2 := by
  classical
  have hsum : (∑ i, ∑ j, f i j) = ∑ p : ι × κ, f p.1 p.2 := by
    rw [← Finset.sum_product']
    rfl
  have hsq : (∑ i, ∑ j, f i j ^ 2) = ∑ p : ι × κ, f p.1 p.2 ^ 2 := by
    rw [← Finset.sum_product']
    rfl
  rw [hsum, hsq]
  simpa only [Fintype.card_prod, Nat.cast_mul] using
    (univ_sum_sq_le_card_mul_sum_sq (fun p : ι × κ => f p.1 p.2))

private lemma uniform_coeff_double_sum_sq_le_of_abs_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f N : ι → κ → ℝ) (B : ℝ)
    (h : ∀ i j, |f i j| ≤ B * N i j) :
    (∑ i, ∑ j, f i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B ^ 2 *
        ∑ i, ∑ j, (N i j) ^ 2 := by
  classical
  have h_abs : |∑ i, ∑ j, f i j| ≤ B * (∑ i, ∑ j, N i j) := by
    calc
      |∑ i, ∑ j, f i j| ≤ ∑ i, |∑ j, f i j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |f i j| :=
        Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, B * N i j :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))
      _ = B * (∑ i, ∑ j, N i j) := by
        simp only [Finset.mul_sum]
  calc
    (∑ i, ∑ j, f i j) ^ 2 = |∑ i, ∑ j, f i j| ^ 2 := (sq_abs _).symm
    _ ≤ (B * (∑ i, ∑ j, N i j)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    _ = B ^ 2 * (∑ i, ∑ j, N i j) ^ 2 := mul_pow _ _ 2
    _ ≤ B ^ 2 * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
        ∑ i, ∑ j, (N i j) ^ 2) :=
      mul_le_mul_of_nonneg_left (double_univ_sum_sq_le_cards_mul_sum_sq N)
        (sq_nonneg B)
    _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B ^ 2 *
        ∑ i, ∑ j, (N i j) ^ 2 := by ring

private lemma uniform_coeff_fin_double_sum_sq_le_const
    {n : ℕ} (f : Fin n → Fin n → ℝ) (B N : ℝ)
    (h : ∀ k l, |f k l| ≤ B * N) :
    (∑ k, ∑ l, f k l) ^ 2 ≤ (n : ℝ) ^ 4 * B ^ 2 * N ^ 2 := by
  classical
  calc
    (∑ k, ∑ l, f k l) ^ 2 ≤
        ((n : ℝ) * (n : ℝ)) * B ^ 2 * ((n : ℝ) * ((n : ℝ) * N ^ 2)) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using uniform_coeff_double_sum_sq_le_of_abs_le f (fun _ _ => N) B h
    _ = (n : ℝ) ^ 4 * B ^ 2 * N ^ 2 := by ring

private lemma uniform_coeff_triple_sum_sq_le_of_abs_le
    {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (f : ι → κ → ν → ℝ) (N : ι → κ → ℝ) (B : ℝ)
    (h : ∀ i j m, |f i j m| ≤ B * N i j) :
    (∑ i, ∑ j, ∑ m, f i j m) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
        (Fintype.card ν : ℝ) ^ 2 * B ^ 2 * ∑ i, ∑ j, (N i j) ^ 2 := by
  classical
  have h_inner : ∀ i j, |∑ m, f i j m| ≤ B * ((Fintype.card ν : ℝ) * N i j) := by
    intro i j
    calc
      |∑ m, f i j m| ≤ ∑ m, |f i j m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : ν, B * N i j := Finset.sum_le_sum (fun m _ => h i j m)
      _ = B * ((Fintype.card ν : ℝ) * N i j) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have h_double := uniform_coeff_double_sum_sq_le_of_abs_le
    (fun i j => ∑ m, f i j m) (fun i j => (Fintype.card ν : ℝ) * N i j) B h_inner
  simp only [mul_pow, ← Finset.mul_sum] at h_double
  calc
    (∑ i, ∑ j, ∑ m, f i j m) ^ 2 ≤
        (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B ^ 2 *
          ((Fintype.card ν : ℝ) ^ 2 * ∑ i, ∑ j, (N i j) ^ 2) := h_double
    _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
        (Fintype.card ν : ℝ) ^ 2 * B ^ 2 * ∑ i, ∑ j, (N i j) ^ 2 := by ring

private lemma uniform_coeff_double_sum_single_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] (H : ι → κ → ℝ)
    (hH : ∀ i j, 0 ≤ H i j) (i : ι) (j : κ) :
    H i j ≤ ∑ i', ∑ j', H i' j' := by
  classical
  exact (Finset.single_le_sum (fun j' _ => hH i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum
      (fun i' _ => Finset.sum_nonneg (fun j' _ => hH i' j')) (Finset.mem_univ i))

private lemma uniform_coeff_three_blocks_sq_le
    (a b c A B C S : ℝ)
    (ha : a ^ 2 ≤ A * S) (hb : b ^ 2 ≤ B * S) (hc : c ^ 2 ≤ C * S) :
    (a + b + c) ^ 2 ≤ 3 * (A + B + C) * S := by
  have h_sq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    calc
      (a + b + c) ^ 2 = 3 * (a ^ 2 + b ^ 2 + c ^ 2) -
          ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) := by ring
      _ ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) :=
        sub_le_self _ (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  calc
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := h_sq
    _ ≤ 3 * (A * S + B * S + C * S) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) (by norm_num)
    _ = 3 * (A + B + C) * S := by ring

theorem bounded_coefficient_second_order_operator_sq_le_jet_norm
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C₂ : Fin n → Fin n → ℝ) (C₁ : ι → κ → Fin n → ℝ) (C₀ : ι → κ → ℝ)
    (B₂ B₁ B₀ : ℝ) (hB₂ : 0 ≤ B₂) (hB₁ : 0 ≤ B₁)
    (hC₂ : ∀ k l, |C₂ k l| ≤ B₂)
    (hC₁ : ∀ i j m, |C₁ i j m| ≤ B₁)
    (hC₀ : ∀ i j, |C₀ i j| ≤ B₀)
    (f : ι → κ → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i₀ : ι) (j₀ : κ)
    (hf : ContDiffAt ℝ 2 (f i₀ j₀) y) :
    ((∑ k, ∑ l, C₂ k l *
        fderiv ℝ (fun z => fderiv ℝ (f i₀ j₀) z (EuclideanSpace.single k (1 : ℝ))) y
          (EuclideanSpace.single l (1 : ℝ))) +
      (∑ i, ∑ j, ∑ m, C₁ i j m *
        fderiv ℝ (f i j) y (EuclideanSpace.single m (1 : ℝ))) +
      (∑ i, ∑ j, C₀ i j * f i j y)) ^ 2 ≤
      3 * ((n : ℝ) ^ 4 * B₂ ^ 2 +
        (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (n : ℝ) ^ 2 * B₁ ^ 2 +
        (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B₀ ^ 2) *
        (∑ i, ∑ j, (‖iteratedFDeriv ℝ 2 (f i j) y‖ ^ 2 +
          ‖fderiv ℝ (f i j) y‖ ^ 2 + (f i j y) ^ 2)) := by
  classical
  set Block2 : ℝ := ∑ k : Fin n, ∑ l : Fin n,
    C₂ k l * fderiv ℝ (fun z => fderiv ℝ (f i₀ j₀) z
      (EuclideanSpace.single k (1 : ℝ))) y (EuclideanSpace.single l (1 : ℝ))
  set Block1 : ℝ := ∑ i, ∑ j, ∑ m : Fin n,
    C₁ i j m * fderiv ℝ (f i j) y (EuclideanSpace.single m (1 : ℝ))
  set Block0 : ℝ := ∑ i, ∑ j, C₀ i j * f i j y
  let N_iter : ι → κ → ℝ :=
    fun i j => ‖iteratedFDeriv ℝ 2 (f i j) y‖
  let N_fd : ι → κ → ℝ :=
    fun i j => ‖fderiv ℝ (f i j) y‖
  let R0 : ι → κ → ℝ :=
    fun i j => f i j y
  let H : ι → κ → ℝ :=
    fun i j => (N_iter i j) ^ 2 + (N_fd i j) ^ 2 + (R0 i j) ^ 2
  have hH_nn : ∀ i j, 0 ≤ H i j := by
    intro i j
    have h1 : 0 ≤ (N_iter i j) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (N_fd i j) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (R0 i j) ^ 2 := sq_nonneg _
    exact add_nonneg (add_nonneg h1 h2) h3
  let BigSum : ℝ := ∑ i, ∑ j, H i j
  have hBigSum_nn : 0 ≤ BigSum :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hH_nn _ _))
  let f_ij : EuclideanSpace ℝ (Fin n) → ℝ := f i₀ j₀
  have h_iter_dom : ‖iteratedFDeriv ℝ 2 f_ij y‖ ^ 2 ≤ BigSum := by
    have h_le_H : (N_iter i₀ j₀) ^ 2 ≤ H i₀ j₀ :=
      (le_add_of_nonneg_right (sq_nonneg (N_fd i₀ j₀))).trans
        (le_add_of_nonneg_right (sq_nonneg (R0 i₀ j₀)))
    exact h_le_H.trans (uniform_coeff_double_sum_single_le H hH_nn i₀ j₀)
  have h_fd_dom : (∑ i, ∑ j, (N_fd i j) ^ 2) ≤ BigSum := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    exact (le_add_of_nonneg_left (sq_nonneg (N_iter i j))).trans
      (le_add_of_nonneg_right (sq_nonneg (R0 i j)))
  have h_raw_dom : (∑ i, ∑ j, (R0 i j) ^ 2) ≤ BigSum := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    exact le_add_of_nonneg_left
      (add_nonneg (sq_nonneg (N_iter i j)) (sq_nonneg (N_fd i j)))
  have h_Block2_BigSum : Block2 ^ 2 ≤ (n : ℝ) ^ 4 * B₂ ^ 2 * BigSum := by
    have h_each : ∀ k l : Fin n,
        |C₂ k l * fderiv ℝ (fun z => fderiv ℝ f_ij z
          (EuclideanSpace.single k (1 : ℝ))) y (EuclideanSpace.single l (1 : ℝ))| ≤
          B₂ * ‖iteratedFDeriv ℝ 2 f_ij y‖ := by
      intro k l
      have h_abs : |fderiv ℝ (fun z => fderiv ℝ f_ij z
          (EuclideanSpace.single k (1 : ℝ))) y (EuclideanSpace.single l (1 : ℝ))| ≤
          ‖iteratedFDeriv ℝ 2 f_ij y‖ :=
        abs_secondPartial_le_iteratedFDeriv_two k l hf
      rw [abs_mul]
      exact mul_le_mul (hC₂ k l) h_abs (abs_nonneg _) hB₂
    have h_block : Block2 ^ 2 ≤ (n : ℝ) ^ 4 * B₂ ^ 2 *
        ‖iteratedFDeriv ℝ 2 f_ij y‖ ^ 2 :=
      uniform_coeff_fin_double_sum_sq_le_const
        (fun k l => C₂ k l * fderiv ℝ (fun z => fderiv ℝ f_ij z
          (EuclideanSpace.single k (1 : ℝ))) y (EuclideanSpace.single l (1 : ℝ)))
        B₂ ‖iteratedFDeriv ℝ 2 f_ij y‖ h_each
    exact h_block.trans (mul_le_mul_of_nonneg_left h_iter_dom
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4) (sq_nonneg B₂)))
  have h_Block1_BigSum : Block1 ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (n : ℝ) ^ 2 * B₁ ^ 2 *
        BigSum := by
    have h_each : ∀ (i : ι) (j : κ) (m : Fin n),
        |C₁ i j m * fderiv ℝ (f i j) y (EuclideanSpace.single m (1 : ℝ))| ≤
          B₁ * N_fd i j := by
      intro i j m
      have h_abs : |fderiv ℝ (f i j) y (EuclideanSpace.single m (1 : ℝ))| ≤
          N_fd i j := abs_fderiv_single_le_norm m
      rw [abs_mul]
      exact mul_le_mul (hC₁ i j m) h_abs (abs_nonneg _) hB₁
    have h_block : Block1 ^ 2 ≤
        (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * (n : ℝ) ^ 2 * B₁ ^ 2 *
          (∑ i, ∑ j, (N_fd i j) ^ 2) := by
      simpa only [Fintype.card_fin] using
        uniform_coeff_triple_sum_sq_le_of_abs_le
          (fun i j m => C₁ i j m * fderiv ℝ (f i j) y
            (EuclideanSpace.single m (1 : ℝ))) N_fd B₁ h_each
    exact h_block.trans (mul_le_mul_of_nonneg_left h_fd_dom
      (mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι))
          (Nat.cast_nonneg (Fintype.card κ))) (sq_nonneg (n : ℝ))) (sq_nonneg B₁)))
  have h_Block0_BigSum : Block0 ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B₀ ^ 2 * BigSum := by
    have h_each : ∀ (i : ι) (j : κ),
        |C₀ i j * R0 i j| ≤ B₀ * |R0 i j| := by
      intro i j
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hC₀ i j) (abs_nonneg _)
    have h_block : Block0 ^ 2 ≤ (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B₀ ^ 2 *
        (∑ i, ∑ j, (R0 i j) ^ 2) := by
      simpa only [sq_abs] using uniform_coeff_double_sum_sq_le_of_abs_le
        (fun i j => C₀ i j * R0 i j) (fun i j => |R0 i j|) B₀ h_each
    exact h_block.trans (mul_le_mul_of_nonneg_left h_raw_dom
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι))
        (Nat.cast_nonneg (Fintype.card κ))) (sq_nonneg B₀)))
  exact uniform_coeff_three_blocks_sq_le _ _ _ _ _ _ _
    h_Block2_BigSum h_Block1_BigSum h_Block0_BigSum

end Elliptic
end Analysis
end DifferentialGeometry

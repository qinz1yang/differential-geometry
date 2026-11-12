module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

section ActiveBlocks

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ t, NormedAddCommGroup (V t)]

theorem norm_le_of_active_blocks (v : PiLp 2 V) (s : Finset κ) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ t ∈ s, ‖v t‖ ≤ b) (hz : ∀ t, t ∉ s → v t = 0) :
    ‖v‖ ≤ Real.sqrt (s.card : ℝ) * b := by
  classical
  have hsq : ‖v‖ ^ 2 ≤ (s.card : ℝ) * b ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ t, ‖v t‖ ^ 2 = ∑ t, if t ∈ s then ‖v t‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : t ∈ s
          · rw [ite_eq_left ht]
          · rw [ite_eq_right ht, hz t ht, norm_zero]
            norm_num
      _ ≤ ∑ t, if t ∈ s then b ^ 2 else 0 := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases ht : t ∈ s
          · rw [ite_eq_left ht, ite_eq_left ht]
            exact pow_le_pow_left₀ (norm_nonneg _) (hs t ht) 2
          · rw [ite_eq_right ht, ite_eq_right ht]
      _ = (s.card : ℝ) * b ^ 2 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h0 : 0 ≤ Real.sqrt (s.card : ℝ) * b := by positivity
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq h0]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hsq

end ActiveBlocks

variable {ι : Type*} [Fintype ι] {B : ι → Type*} [∀ j, NormedAddCommGroup (B j)]
  [∀ j, NormedSpace ℝ (B j)]

omit [∀ j, NormedSpace ℝ (B j)] in
theorem norm_le_sqrt_card_mul_of_blocks (v : PiLp 2 B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ‖v j‖ ≤ c) : ‖v‖ ≤ Real.sqrt (Fintype.card ι) * c := by
  rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq hc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ∑ j, ‖v j‖ ^ 2 ≤ ∑ _j : ι, c ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2
    _ = (Fintype.card ι : ℝ) * c ^ 2 := by simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_continuousLinearMap_le_of_blocks (A : V →L[ℝ] PiLp 2 B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ‖(PiLp.proj 2 (𝕜 := ℝ) B j).comp A‖ ≤ c) :
    ‖A‖ ≤ Real.sqrt (Fintype.card ι) * c := by
  refine A.opNorm_le_bound (by positivity) (fun v => ?_)
  rw [mul_assoc]
  refine norm_le_sqrt_card_mul_of_blocks (A v) (mul_nonneg hc (norm_nonneg v)) (fun j => ?_)
  have := ((PiLp.proj 2 (𝕜 := ℝ) B j).comp A).le_opNorm v
  exact this.trans (mul_le_mul_of_nonneg_right (h j) (norm_nonneg v))

theorem norm_continuousMultilinearMap_le_of_blocks {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) (PiLp 2 B)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ‖(PiLp.proj 2 (𝕜 := ℝ) B j).compContinuousMultilinearMap M‖ ≤ c) :
    ‖M‖ ≤ Real.sqrt (Fintype.card ι) * c := by
  refine M.opNorm_le_bound (by positivity) (fun m => ?_)
  rw [mul_assoc]
  refine norm_le_sqrt_card_mul_of_blocks (M m)
    (mul_nonneg hc (Finset.prod_nonneg fun i _ => norm_nonneg (m i))) (fun j => ?_)
  have := ((PiLp.proj 2 (𝕜 := ℝ) B j).compContinuousMultilinearMap M).le_opNorm m
  exact this.trans (mul_le_mul_of_nonneg_right (h j)
    (Finset.prod_nonneg fun i _ => norm_nonneg (m i)))

theorem norm_fderiv_le_of_blocks (f : V → PiLp 2 B) {x : V} (hf : DifferentiableAt ℝ f x)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, ‖fderiv ℝ (fun y => f y j) x‖ ≤ c) :
    ‖fderiv ℝ f x‖ ≤ Real.sqrt (Fintype.card ι) * c := by
  refine norm_continuousLinearMap_le_of_blocks _ hc (fun j => ?_)
  have hcomp : (fun y => f y j) = (PiLp.proj 2 (𝕜 := ℝ) B j) ∘ f := rfl
  have hj := h j
  rw [hcomp, fderiv_comp x (PiLp.proj 2 (𝕜 := ℝ) B j).differentiableAt hf,
    ContinuousLinearMap.fderiv] at hj
  exact hj

theorem norm_iteratedFDeriv_le_of_blocks (f : V → PiLp 2 B) {N : WithTop ℕ∞} {x : V}
    (hf : ContDiffAt ℝ N f x) {n : ℕ} (hn : (n : WithTop ℕ∞) ≤ N) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ‖iteratedFDeriv ℝ n (fun y => f y j) x‖ ≤ c) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ Real.sqrt (Fintype.card ι) * c := by
  refine norm_continuousMultilinearMap_le_of_blocks _ hc (fun j => ?_)
  have hcomp : (fun y => f y j) = (PiLp.proj 2 (𝕜 := ℝ) B j) ∘ f := rfl
  have hj := h j
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_left _ hf hn] at hj
  exact hj

theorem c1_dist_le_of_blocks (F G : V → PiLp 2 B) {x : V} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) {c : ℝ} (hc : 0 ≤ c)
    (hval : ∀ j, ‖F x j - G x j‖ ≤ c)
    (hder : ∀ j, ‖fderiv ℝ (fun y => F y j) x - fderiv ℝ (fun y => G y j) x‖ ≤ c) :
    ‖F x - G x‖ ≤ Real.sqrt (Fintype.card ι) * c ∧
      ‖fderiv ℝ F x - fderiv ℝ G x‖ ≤ Real.sqrt (Fintype.card ι) * c := by
  refine ⟨norm_le_sqrt_card_mul_of_blocks _ hc (fun j => ?_), ?_⟩
  · simpa using hval j
  · rw [← fderiv_sub hF hG]
    refine norm_fderiv_le_of_blocks _ (hF.sub hG) hc (fun j => ?_)
    have hFj : DifferentiableAt ℝ (fun y => F y j) x :=
      (PiLp.proj 2 (𝕜 := ℝ) B j).differentiableAt.comp x hF
    have hGj : DifferentiableAt ℝ (fun y => G y j) x :=
      (PiLp.proj 2 (𝕜 := ℝ) B j).differentiableAt.comp x hG
    have hsub' : (fun y => (F - G) y j) = (fun y => F y j) - (fun y => G y j) := rfl
    rw [hsub', fderiv_sub hFj hGj]
    exact hder j

end DifferentialGeometry.Analysis

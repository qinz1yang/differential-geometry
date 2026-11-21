module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
section

set_option autoImplicit false

open Metric Set

namespace DifferentialGeometry.Analysis.Calculus

theorem norm_fderiv_le_interp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {g' : E → E →L[ℝ] F}
    {g'' : E → E →L[ℝ] E →L[ℝ] F} {x : E} {t S M : ℝ} (ht : 0 < t)
    (hg : ∀ y ∈ closedBall x t, HasFDerivWithinAt g (g' y) (closedBall x t) y)
    (hg' : ∀ y ∈ closedBall x t, HasFDerivWithinAt g' (g'' y) (closedBall x t) y)
    (hS : ∀ y ∈ closedBall x t, ‖g y‖ ≤ S) (hM : ∀ y ∈ closedBall x t, ‖g'' y‖ ≤ M) :
    ‖g' x‖ ≤ 2 * S / t + t * M := by
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  have hconv : Convex ℝ (closedBall x t) := convex_closedBall x t
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hd : ∀ y ∈ closedBall x t, ‖g' y - g' x‖ ≤ M * t := fun y hy =>
    (hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hg' hM hx hy).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hy) hM0)
  have hφ : ∀ y ∈ closedBall x t, HasFDerivWithinAt (fun z => g z - g' x z) (g' y - g' x)
      (closedBall x t) y := fun y hy => (hg y hy).sub (g' x).hasFDerivWithinAt
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x hx)
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (div_nonneg (by linarith) ht.le) (mul_nonneg ht.le hM0)) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set w : E := (t / ‖v‖) • v with hw
  have hwn : ‖w‖ = t := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht hvpos), div_mul_cancel₀ _ hvpos.ne']
  have hy : x + w ∈ closedBall x t := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hwn]
  have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hd hx hy
  rw [add_sub_cancel_left, hwn, map_add] at hmv
  have hgw : ‖g' x w‖ ≤ 2 * S + M * t * t := by
    have h1 : g' x w = (g (x + w) - g x) - (g (x + w) - (g' x x + g' x w) - (g x - g' x x)) := by
      abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_sub_le (g (x + w)) (g x)
    linarith [hS _ hy, hS x hx]
  have hgv : g' x w = (t / ‖v‖) • g' x v := by rw [hw, map_smul]
  rw [hgv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht hvpos)] at hgw
  have key : ‖g' x v‖ ≤ (2 * S + M * t * t) * ‖v‖ / t := by
    rw [le_div_iff₀ ht]
    have h3 : t / ‖v‖ * ‖g' x v‖ * ‖v‖ = ‖g' x v‖ * t := by field_simp
    have := mul_le_mul_of_nonneg_right hgw hvpos.le
    rw [h3] at this
    exact this
  calc ‖g' x v‖ ≤ (2 * S + M * t * t) * ‖v‖ / t := key
    _ = (2 * S / t + t * M) * ‖v‖ := by field_simp

end DifferentialGeometry.Analysis.Calculus

end

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

open Metric Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Calculus

theorem norm_iteratedFDeriv_succ_le_interp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {s : Set E}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) {x : E} {t S M : ℝ} (ht : 0 < t)
    (hball : closedBall x t ⊆ s) (j : ℕ)
    (hS : ∀ y ∈ closedBall x t, ‖iteratedFDeriv ℝ j u y‖ ≤ S)
    (hM : ∀ y ∈ closedBall x t, ‖iteratedFDeriv ℝ (j + 2) u y‖ ≤ M) :
    ‖iteratedFDeriv ℝ (j + 1) u x‖ ≤ 2 * S / t + t * M := by
  have hd : ∀ (i : ℕ), ∀ y ∈ closedBall x t, DifferentiableAt ℝ (iteratedFDeriv ℝ i u) y :=
    fun i y hy => (hu.contDiffAt (hs.mem_nhds (hball hy))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top i)
  have hfd : fderiv ℝ (iteratedFDeriv ℝ j u) =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F ∘
        iteratedFDeriv ℝ (j + 1) u := fderiv_iteratedFDeriv
  have hdd : ∀ y ∈ closedBall x t,
      DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ j u)) y := fun y hy => by
    rw [hfd]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).differentiable.differentiableAt.comp
      y (hd (j + 1) y hy)
  have hnorm : ∀ y, ‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ j u)) y‖ =
      ‖iteratedFDeriv ℝ (j + 2) u y‖ := fun y => by
    rw [hfd, LinearIsometryEquiv.comp_fderiv, ← norm_fderiv_iteratedFDeriv]
    exact LinearIsometry.norm_toContinuousLinearMap_comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).toLinearIsometry
  have key := norm_fderiv_le_interp (g := iteratedFDeriv ℝ j u)
    (g' := fderiv ℝ (iteratedFDeriv ℝ j u))
    (g'' := fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ j u))) ht
    (fun y hy => (hd j y hy).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy => (hdd y hy).hasFDerivAt.hasFDerivWithinAt) hS
    (fun y hy => (hnorm y).le.trans (hM y hy))
  rwa [norm_fderiv_iteratedFDeriv] at key

theorem small_iteratedFDeriv_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∀ j : ℕ, j ≤ k → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ (u : E → F) (s : Set E), IsOpen s →
      ContDiffOn ℝ ∞ u s → (∀ i : ℕ, i ≤ k + 1 → ∀ z ∈ s, ‖iteratedFDeriv ℝ i u z‖ ≤ B) →
      (∀ z ∈ s, ‖u z‖ ≤ η) → ∀ y : E, closedBall y (j * c) ⊆ s →
      ‖iteratedFDeriv ℝ j u y‖ < ε := by
  intro j
  induction j with
  | zero =>
    intro _ ε hε
    refine ⟨ε / 2, by positivity, fun u s _ _ _ hη y hy => ?_⟩
    have hys : y ∈ s := hy (mem_closedBall_self (by simp))
    rw [norm_iteratedFDeriv_zero]
    linarith [hη y hys]
  | succ j ih =>
    intro hj ε hε
    set t : ℝ := min c (ε / (2 * (B + 1))) with ht_def
    have ht : 0 < t := lt_min hc (by positivity)
    have htc : t ≤ c := min_le_left _ _
    have htB : t * B < ε / 2 := by
      have h1 : t ≤ ε / (2 * (B + 1)) := min_le_right _ _
      have h2 : ε / (2 * (B + 1)) * B < ε / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_right h1 hB).trans_lt h2
    obtain ⟨η, hη, hP⟩ := ih (by omega) (ε * t / 8) (by positivity)
    refine ⟨η, hη, fun u s hs hu hBd hηb y hy => ?_⟩
    have hjc : ((j + 1 : ℕ) : ℝ) * c = j * c + c := by push_cast; ring
    have hj0 : 0 ≤ (j : ℝ) * c := mul_nonneg (Nat.cast_nonneg j) hc.le
    have hball : closedBall y t ⊆ s :=
      (closedBall_subset_closedBall (by rw [hjc]; linarith)).trans hy
    have hsub : ∀ z ∈ closedBall y t, closedBall z (j * c) ⊆ s := fun z hz =>
      (closedBall_subset_closedBall' (by rw [hjc]; rw [mem_closedBall] at hz; linarith)).trans hy
    have key := norm_iteratedFDeriv_succ_le_interp hs hu ht hball j
      (S := ε * t / 8) (M := B) (fun z hz => (hP u s hs hu hBd hηb z (hsub z hz)).le)
      (fun z hz => hBd (j + 2) (by omega) z (hball hz))
    have h3 : 2 * (ε * t / 8) / t = ε / 4 := by field_simp; ring
    rw [h3] at key
    linarith

end DifferentialGeometry.Analysis.Calculus

module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped ContDiff

theorem norm_iteratedFDeriv_mul_le_of_tsupport_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ gg : E → ℝ} (r : ℕ) (hχ : ContDiff ℝ ∞ χ) (hgg : ContDiff ℝ ∞ gg)
    {Bχ Bg : ℝ} (hBχ0 : 0 ≤ Bχ) (hBg0 : 0 ≤ Bg)
    (hχbd : ∀ x ∈ tsupport χ, ∀ i : ℕ, i ≤ r → ‖iteratedFDeriv ℝ i χ x‖ ≤ Bχ)
    (hgbd : ∀ x ∈ tsupport χ, ∀ j : ℕ, j ≤ r → ‖iteratedFDeriv ℝ j gg x‖ ≤ Bg)
    (x : E) :
    ‖iteratedFDeriv ℝ r (fun y : E => χ y * gg y) x‖ ≤ 2 ^ r * Bχ * Bg := by
  refine le_trans (norm_iteratedFDeriv_mul_le hχ hgg x (by exact_mod_cast le_top)) ?_
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖
          * ‖iteratedFDeriv ℝ (r - i) gg x‖
        ≤ (r.choose i : ℝ) * (Bχ * Bg) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    by_cases hx : x ∈ tsupport χ
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (hχbd x hx i hir) (hgbd x hx (r - i) (Nat.sub_le r i))
        (norm_nonneg _) hBχ0
    · have hχx : iteratedFDeriv ℝ i χ x = 0 := by
        have heq : χ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [(heq.iteratedFDeriv ℝ i).eq_of_nhds]
        simp [iteratedFDeriv_fun_zero]
      rw [hχx]
      simp only [norm_zero, mul_zero, zero_mul]
      positivity
  refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

theorem bumpMul_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (htsupp : tsupport χ ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) :
    ContDiff ℝ ∞ (fun x : E => χ x * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hχ.contDiffAt).mul (hg.contDiffAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h => hx (htsupp h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with z hz
    have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [hχz]

end CheegerGromovCompactness
end DifferentialGeometry

module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Topology BigOperators

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_norm_iteratedFDeriv_sum_mul_le_of_bounded
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : K ⊆ Ω) {ι : Type*} [Fintype ι]
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C) {c u : ι → E → ℝ}
    (hc : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (c i) Ω)
    (hcb : ∀ i, ∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (c i) x‖ ≤ C)
    (hu : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (u i) Ω) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x ∈ K, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun z => ∑ j, c j z * u j z) x‖ ≤
        K' * ∑ j, ∑ l ∈ Finset.range (i + 1),
          ‖iteratedFDeriv ℝ l (u j) x‖ := by
  classical
  set Ki : ℕ → ℝ := fun n => ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * C with hKi_def
  set K' : ℝ := ∑ i ∈ Finset.range (m + 1), Ki i with hK'_def
  have hKi_nn : ∀ n, 0 ≤ Ki n := fun n => by
    dsimp [Ki]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (by positivity) hC)
  have hK'_nn : 0 ≤ K' := by
    dsimp [K']
    exact Finset.sum_nonneg (fun i _ => hKi_nn i)
  refine ⟨K', hK'_nn, ?_⟩
  intro x hxK i hi
  have hxΩ : x ∈ Ω := hK hxK
  have hn_top : (i : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (i : ℕ∞) ≤ (⊤ : ℕ∞))
  let w : ι → E → ℝ := fun j z => c j z * u j z
  have hw_smooth : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (w j) Ω := fun j =>
    (hc j).mul (hu j)
  have h_within_sum :
      iteratedFDerivWithin ℝ i (fun z => ∑ j, w j z) Ω x =
        ∑ j, iteratedFDerivWithin ℝ i (w j) Ω x := by
    simpa using iteratedFDerivWithin_fun_sum_apply hΩ.uniqueDiffOn hxΩ
      (fun j _ => ((hw_smooth j).contDiffWithinAt hxΩ).of_le (by
        exact_mod_cast (le_top : (i : ℕ∞) ≤ (⊤ : ℕ∞))))
  have h_global_eq :
      iteratedFDerivWithin ℝ i (fun z => ∑ j, w j z) Ω x =
        iteratedFDeriv ℝ i (fun z => ∑ j, w j z) x :=
    iteratedFDerivWithin_of_isOpen i hΩ hxΩ
  have hc_within : ∀ j, ∀ l ≤ i, ‖iteratedFDerivWithin ℝ l (c j) Ω x‖ ≤ C := by
    intro j l hl
    rw [iteratedFDerivWithin_of_isOpen l hΩ hxΩ]
    exact hcb j l (hl.trans hi) x hxK
  have hu_within : ∀ j, ∀ l,
      iteratedFDerivWithin ℝ l (u j) Ω x = iteratedFDeriv ℝ l (u j) x := fun j l =>
    iteratedFDerivWithin_of_isOpen l hΩ hxΩ
  have hterm : ∀ j,
      ‖iteratedFDerivWithin ℝ i (w j) Ω x‖ ≤
        ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * C *
          ‖iteratedFDeriv ℝ (i - l) (u j) x‖ := by
    intro j
    have hmul := norm_iteratedFDerivWithin_mul_le (f := c j) (g := u j)
      (s := Ω) (x := x) (n := i) (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (hc j) (hu j) hΩ.uniqueDiffOn hxΩ hn_top
    calc
      ‖iteratedFDerivWithin ℝ i (w j) Ω x‖
          ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) *
              ‖iteratedFDerivWithin ℝ l (c j) Ω x‖ *
              ‖iteratedFDerivWithin ℝ (i - l) (u j) Ω x‖ := by
            simpa [w] using hmul
      _ ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * C *
              ‖iteratedFDerivWithin ℝ (i - l) (u j) Ω x‖ := by
            refine Finset.sum_le_sum ?_
            intro l hl
            have hnn1 : 0 ≤ (i.choose l : ℝ) := by positivity
            have hnn2 : 0 ≤ ‖iteratedFDerivWithin ℝ (i - l) (u j) Ω x‖ := norm_nonneg _
            have hl' : l ≤ i := by
              rw [Finset.mem_range] at hl
              omega
            have hstep : (i.choose l : ℝ) * ‖iteratedFDerivWithin ℝ l (c j) Ω x‖ ≤
                (i.choose l : ℝ) * C :=
              mul_le_mul_of_nonneg_left (hc_within j l hl') hnn1
            exact mul_le_mul_of_nonneg_right hstep hnn2
      _ = ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * C *
              ‖iteratedFDeriv ℝ (i - l) (u j) x‖ := by
            refine Finset.sum_congr rfl ?_
            intro l hl
            rw [hu_within j (i - l)]
  have hKi_le : Ki i ≤ K' := by
    dsimp [K']
    exact Finset.single_le_sum (f := Ki) (fun i' _ => hKi_nn i')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hstep_inner : ∀ l ≤ i, (i.choose l : ℝ) * C ≤ Ki i := by
    intro l hl
    dsimp [Ki]
    exact Finset.single_le_sum
      (f := fun l' => (i.choose l' : ℝ) * C)
      (fun l' _ => mul_nonneg (by positivity) hC)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  calc
    ‖iteratedFDeriv ℝ i (fun z => ∑ j, w j z) x‖
        = ‖iteratedFDerivWithin ℝ i (fun z => ∑ j, w j z) Ω x‖ := by
          rw [h_global_eq]
    _ = ‖∑ j, iteratedFDerivWithin ℝ i (w j) Ω x‖ := by rw [h_within_sum]
    _ ≤ ∑ j, ‖iteratedFDerivWithin ℝ i (w j) Ω x‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * C *
            ‖iteratedFDeriv ℝ (i - l) (u j) x‖ := by
          exact Finset.sum_le_sum (fun j _ => hterm j)
    _ ≤ ∑ j, ∑ l ∈ Finset.range (i + 1), Ki i *
            ‖iteratedFDeriv ℝ (i - l) (u j) x‖ := by
          refine Finset.sum_le_sum ?_
          intro j _
          refine Finset.sum_le_sum ?_
          intro l hl
          have hl' : l ≤ i := by
            rw [Finset.mem_range] at hl
            omega
          exact mul_le_mul_of_nonneg_right (hstep_inner l hl') (norm_nonneg _)
    _ = ∑ j, Ki i * (∑ l ∈ Finset.range (i + 1),
            ‖iteratedFDeriv ℝ (i - l) (u j) x‖) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          exact (Finset.mul_sum (Finset.range (i + 1))
            (fun l => ‖iteratedFDeriv ℝ (i - l) (u j) x‖) (Ki i)).symm
    _ = ∑ j, Ki i * (∑ l ∈ Finset.range (i + 1),
            ‖iteratedFDeriv ℝ l (u j) x‖) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          refine congr_arg (fun s : ℝ => Ki i * s) ?_
          simpa using (Finset.sum_range_reflect
            (fun l => ‖iteratedFDeriv ℝ l (u j) x‖) (i + 1))
    _ ≤ ∑ j, K' * (∑ l ∈ Finset.range (i + 1),
            ‖iteratedFDeriv ℝ l (u j) x‖) := by
          refine Finset.sum_le_sum ?_
          intro j _
          exact mul_le_mul_of_nonneg_right hKi_le
            (Finset.sum_nonneg (fun l _ => norm_nonneg _))
    _ = K' * (∑ j, ∑ l ∈ Finset.range (i + 1),
            ‖iteratedFDeriv ℝ l (u j) x‖) := by
          rw [← Finset.mul_sum]

end DifferentialGeometry.Analysis.Calculus

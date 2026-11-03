module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DifferentialGeometry.Analysis

noncomputable section

open Filter
open scoped Topology

open Classical in
theorem contDiff_radialProfile {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q ρ : ℝ → ℝ} {c : ℝ} (hq' : Tendsto (fun b : ℝ => q b / b) (𝓝[>] 0) (𝓝 c))
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρpos : ∀ s, 0 ≤ s → 0 < ρ s)
    (hfac : ∀ s, 0 ≤ s → q s = s * ρ s) :
    ContDiff ℝ (⊤ : ℕ∞)
        (fun w : E => if w = 0 then 0 else (Real.sqrt (q (‖w‖ ^ 2)) / ‖w‖) • w) ∧
      Tendsto (fun w : E => Real.sqrt (ρ (‖w‖ ^ 2))) (𝓝 0) (𝓝 (Real.sqrt c)) := by
  have hρc : ρ 0 = c := by
    classical
    have h1 : Tendsto (fun b : ℝ => q b / b) (𝓝[>] (0 : ℝ)) (𝓝 (ρ 0)) := by
      have hcont : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 (ρ 0)) :=
        hρ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hb0 : 0 < b := hb
      rw [hfac b (le_of_lt hb0)]
      field_simp
    exact tendsto_nhds_unique h1 hq'
  have hF_eq : (fun w : E => if w = 0 then 0 else (Real.sqrt (q (‖w‖ ^ 2)) / ‖w‖) • w) =
      fun w : E => Real.sqrt (ρ (‖w‖ ^ 2)) • w := by
    funext w
    by_cases hw : w = 0
    · subst hw
      simp
    · rw [ite_eq_right hw]
      have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      have hq_eq : q (‖w‖ ^ 2) = ‖w‖ ^ 2 * ρ (‖w‖ ^ 2) := hfac (‖w‖ ^ 2) (le_of_lt hw2)
      have hsq : Real.sqrt (q (‖w‖ ^ 2)) = ‖w‖ * Real.sqrt (ρ (‖w‖ ^ 2)) := by
        rw [hq_eq, Real.sqrt_mul (le_of_lt hw2), Real.sqrt_sq (norm_nonneg w)]
      rw [hsq]
      field_simp [norm_ne_zero_iff.mpr hw]
  constructor
  · rw [hF_eq]
    have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun w : E => ρ (‖w‖ ^ 2)) := by
      have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun w : E => ‖w‖ ^ 2) := contDiff_norm_sq ℝ
      exact hρ.comp hnorm
    exact (hbase.sqrt fun w => ne_of_gt (hρpos _ (sq_nonneg _))).smul contDiff_id
  · rw [← hρc]
    have hcont : ContinuousAt (fun w : E => ρ (‖w‖ ^ 2)) 0 := by
      have hnorm : ContinuousAt (fun w : E => ‖w‖ ^ 2) 0 := by fun_prop
      exact hρ.continuous.continuousAt.comp hnorm
    have h2 := (Real.continuous_sqrt.continuousAt.comp hcont).tendsto
    simpa [Function.comp_def] using h2

end

end DifferentialGeometry.Analysis

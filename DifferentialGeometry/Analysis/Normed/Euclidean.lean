module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis.EuclideanSpace

theorem norm_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq]
  have hsq : (∑ i, ‖v i‖ ^ 2) ≤ (∑ i, |v i|) ^ 2 := by
    simpa only [Real.norm_eq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg
        (s := Finset.univ) (f := fun i : Fin n => |v i|)
        (fun i _ => abs_nonneg (v i)))
  calc
    √(∑ i, ‖v i‖ ^ 2) ≤ √((∑ i, |v i|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ i, |v i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg (v i))

theorem abs_withLp_prod_fst_zero_and_snd_le_norm
    (w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    |(w.fst : EuclideanSpace ℝ (Fin 2)) 0| ≤ ‖w‖ ∧ |w.snd| ≤ ‖w‖ := by
  refine ⟨?_, ?_⟩
  · have h1 : |(w.fst : EuclideanSpace ℝ (Fin 2)) 0| ≤ ‖w.fst‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le w.fst 0
    exact h1.trans (WithLp.norm_fst_le (x := w))
  · rw [← Real.norm_eq_abs]
    exact WithLp.norm_snd_le (x := w)

end DifferentialGeometry.Analysis.EuclideanSpace

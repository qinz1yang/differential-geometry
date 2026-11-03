module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace MeasureTheory

theorem integrable_norm_rpow_mul_exp_neg_mul_sq_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    Integrable (fun x : V => Real.rpow ‖x‖ p * Real.exp (-a * ‖x‖ ^ 2)) := by
  by_cases hV : Nontrivial V
  · let f : ℝ → ℝ := fun r => Real.rpow r p * Real.exp (-a * r ^ 2)
    have hf : IntegrableOn
        (fun y : ℝ => y ^ (Module.finrank ℝ V - 1) • f y) (Ioi 0) := by
      have hs : -1 < ((Module.finrank ℝ V - 1 : ℕ) : ℝ) + p := by
        have hd : 0 ≤ ((Module.finrank ℝ V - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      refine (integrableOn_rpow_mul_exp_neg_mul_sq ha hs).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      simp only [f, smul_eq_mul]
      rw [Real.rpow_add hy0, Real.rpow_natCast, Real.rpow_eq_pow]
      ring
    simpa only [f] using
      (@integrable_fun_norm_addHaar V _ _ _ ℝ _ _ hV (volume : Measure V) _ _ _
        (f := f)).2 hf
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    have hzero : (fun x : V => Real.rpow ‖x‖ p * Real.exp (-a * ‖x‖ ^ 2)) =
        fun _ => 0 := by
      funext x
      have hx : x = 0 := @Subsingleton.elim V hsub x 0
      rw [hx]
      rw [norm_zero]
      simp [Real.rpow_def, hp.ne']
    rw [hzero]
    exact integrable_zero _ _ _

end MeasureTheory

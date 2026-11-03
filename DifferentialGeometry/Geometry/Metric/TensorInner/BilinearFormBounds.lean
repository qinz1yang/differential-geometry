module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.TensorMetric

theorem sum_sq_le_card_mul_sq {ι : Type*} [Fintype ι] {f : ι → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hf : ∀ i, |f i| ≤ δ) :
    ∑ i, (f i) ^ 2 ≤ (Fintype.card ι : ℝ) * δ ^ 2 := by
  have hterm : ∀ i, (f i) ^ 2 ≤ δ ^ 2 := by
    intro i
    nlinarith [abs_nonneg (f i), sq_abs (f i), hf i]
  calc
    ∑ i, (f i) ^ 2 ≤ ∑ _i : ι, δ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = (Fintype.card ι : ℝ) * δ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_sq_bilinForm_orthonormalBasis_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hB : ∀ v w, |B v w| ≤ δ * ‖v‖ * ‖w‖) :
    (∑ i, ∑ j, (B (b i) (b j)) ^ 2) ≤ (n : ℝ) ^ 2 * δ ^ 2 := by
  classical
  have hf : ∀ p : Fin n × Fin n, |B (b p.1) (b p.2)| ≤ δ := by
    intro p
    simpa only [b.orthonormal.norm_eq_one, mul_one] using hB (b p.1) (b p.2)
  have h := sum_sq_le_card_mul_sq (ι := Fin n × Fin n)
    (f := fun p : Fin n × Fin n => B (b p.1) (b p.2)) hδ0 hf
  rw [Fintype.sum_prod_type] at h
  rw [Fintype.card_prod, Fintype.card_fin] at h
  simpa only [Nat.cast_mul, pow_two] using h

end DifferentialGeometry.TensorMetric

end

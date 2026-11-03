module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant

@[expose] public section

open scoped BigOperators ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

theorem iteratedWeakSobolevNorm_finset_sum_le
    {d k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (atom : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : ι → κ) (hπ : ∀ j ∈ S, π j ∈ T) {C : ℝ}
    (hF : ∀ j ∈ S, MemWkp k p (F j) Ω)
    (hbd : ∀ j ∈ S, iteratedWeakSobolevNorm k p (F j) Ω ≤
      ENNReal.ofReal C * iteratedWeakSobolevNorm k p (atom (π j)) Ω) :
    iteratedWeakSobolevNorm k p (fun y => ∑ j ∈ S, F j y) Ω ≤
      ENNReal.ofReal (C * S.card) * ∑ t ∈ T, iteratedWeakSobolevNorm k p (atom t) Ω := by
  classical
  by_cases hC : 0 ≤ C
  · have h_tri := wkpNorm_sum_le (d := d) hp hΩ S F hF
    have h_step : ∑ j ∈ S, iteratedWeakSobolevNorm (d := d) k p (F j) Ω ≤
        ∑ _j ∈ S, ENNReal.ofReal C *
          ∑ t ∈ T, iteratedWeakSobolevNorm (d := d) k p (atom t) Ω := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      refine (hbd j hj).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (zero_le)
      exact Finset.single_le_sum
        (f := fun t => iteratedWeakSobolevNorm (d := d) k p (atom t) Ω)
        (fun t _ => zero_le) (hπ j hj)
    have h_const : ∑ _j ∈ S, ENNReal.ofReal C *
          ∑ t ∈ T, iteratedWeakSobolevNorm (d := d) k p (atom t) Ω =
        (S.card : ℝ≥0∞) * (ENNReal.ofReal C *
          ∑ t ∈ T, iteratedWeakSobolevNorm (d := d) k p (atom t) Ω) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h_cast : (S.card : ℝ≥0∞) * ENNReal.ofReal C =
        ENNReal.ofReal (C * S.card) := by
      rw [mul_comm C, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    calc
      iteratedWeakSobolevNorm (d := d) k p (fun y => ∑ j ∈ S, F j y) Ω
          ≤ ∑ j ∈ S, iteratedWeakSobolevNorm (d := d) k p (F j) Ω := h_tri
      _ ≤ ∑ _j ∈ S, ENNReal.ofReal C *
            ∑ t ∈ T, iteratedWeakSobolevNorm (d := d) k p (atom t) Ω := h_step
      _ = (S.card : ℝ≥0∞) * (ENNReal.ofReal C *
            ∑ t ∈ T, iteratedWeakSobolevNorm (d := d) k p (atom t) Ω) := h_const
      _ = ((S.card : ℝ≥0∞) * ENNReal.ofReal C) *
            ∑ t ∈ T, iteratedWeakSobolevNorm (d := d) k p (atom t) Ω := by
            rw [mul_assoc]
      _ = ENNReal.ofReal (C * S.card) *
            ∑ t ∈ T, iteratedWeakSobolevNorm (d := d) k p (atom t) Ω := by
            rw [h_cast]
  · have hCneg : C < 0 := lt_of_not_ge hC
    have hzeroC : ENNReal.ofReal C = 0 := (ENNReal.ofReal_eq_zero).mpr (le_of_lt hCneg)
    have hzeroTerm : ∀ j ∈ S,
        iteratedWeakSobolevNorm (d := d) k p (F j) Ω = 0 := by
      intro j hj
      have hle := hbd j hj
      rw [hzeroC, zero_mul] at hle
      exact le_antisymm hle zero_le
    have hsumZero : ∑ j ∈ S, iteratedWeakSobolevNorm (d := d) k p (F j) Ω = 0 :=
      Finset.sum_eq_zero hzeroTerm
    have hleft : iteratedWeakSobolevNorm (d := d) k p (fun y => ∑ j ∈ S, F j y) Ω = 0 := by
      refine le_antisymm ?_ zero_le
      exact (wkpNorm_sum_le (d := d) hp hΩ S F hF).trans (le_of_eq hsumZero)
    have hright : ENNReal.ofReal (C * S.card) = 0 := by
      apply (ENNReal.ofReal_eq_zero).mpr
      nlinarith [hCneg, Nat.cast_nonneg (α := ℝ) S.card]
    rw [hleft, hright, zero_mul]

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

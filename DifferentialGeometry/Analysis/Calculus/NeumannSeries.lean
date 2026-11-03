module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

@[expose] public section

noncomputable section

namespace ContinuousLinearEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem norm_symm_sub_one_le
    (T : V ≃L[ℝ] V) {δ : ℝ} (hδ1 : δ < 1)
    (hT : ‖(T : V →L[ℝ] V) - 1‖ ≤ δ) :
    ‖((T.symm : V →L[ℝ] V) - 1)‖ ≤ δ / (1 - δ) := by
  let D : V →L[ℝ] V := (T : V →L[ℝ] V) - 1
  have hD : ‖D‖ ≤ δ := by simpa [D] using hT
  have hDlt : ‖D‖ < 1 := lt_of_le_of_lt hD hδ1
  have hT_eq : (T : V →L[ℝ] V) = 1 + D := by
    dsimp [D]
    abel
  have hseries : (∑' i : ℕ, (-D) ^ i) = (T.symm : V →L[ℝ] V) := by
    rw [geom_series_eq_inverse (-D) (by simpa using hDlt)]
    rw [show (1 : V →L[ℝ] V) - (-D) = (T : V →L[ℝ] V) by
      rw [hT_eq]
      abel]
    rw [ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  have hsub : (T.symm : V →L[ℝ] V) - 1 = ∑' i : ℕ, (-D) ^ (i + 1) := by
    rw [geom_series_succ (-D) (by simpa using hDlt)]
    rw [hseries]
  rw [hsub]
  have hgeom : Summable (fun i : ℕ => ‖D‖ ^ (i + 1)) := by
    exact (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg D) hDlt)
  have hnorm_summable : Summable (fun i : ℕ => ‖(-D) ^ (i + 1)‖) :=
    Summable.of_nonneg_of_le (f := fun i : ℕ => ‖D‖ ^ (i + 1))
      (g := fun i : ℕ => ‖(-D) ^ (i + 1)‖)
      (fun i => norm_nonneg _)
      (fun i => by
        calc ‖(-D) ^ (i + 1)‖ ≤ ‖-D‖ ^ (i + 1) := norm_pow_le' _ (Nat.succ_pos i)
          _ = ‖D‖ ^ (i + 1) := by rw [norm_neg])
      hgeom
  have hgeom_tsum : (∑' i : ℕ, ‖D‖ ^ (i + 1)) = ‖D‖ / (1 - ‖D‖) := by
    rw [geom_series_succ (‖D‖) (by simpa using hDlt),
      geom_series_eq_inverse (‖D‖) (by simpa using hDlt),
      Ring.inverse_eq_inv, div_eq_mul_inv]
    change (1 - ‖D‖)⁻¹ - 1 = ‖D‖ * (1 - ‖D‖)⁻¹
    have hr : (1 - ‖D‖) ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hDlt))
    have h1 : (1 - ‖D‖)⁻¹ - 1 = (1 - (1 - ‖D‖)) * (1 - ‖D‖)⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hr]
    rw [h1]
    ring
  calc
    ‖∑' i : ℕ, (-D) ^ (i + 1)‖ ≤ ∑' i : ℕ, ‖(-D) ^ (i + 1)‖ :=
      norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ ∑' i : ℕ, ‖D‖ ^ (i + 1) :=
      Summable.tsum_le_tsum (f := fun i : ℕ => ‖(-D) ^ (i + 1)‖)
        (g := fun i : ℕ => ‖D‖ ^ (i + 1))
        (fun i => by
          calc ‖(-D) ^ (i + 1)‖ ≤ ‖-D‖ ^ (i + 1) := norm_pow_le' _ (Nat.succ_pos i)
            _ = ‖D‖ ^ (i + 1) := by rw [norm_neg])
        hnorm_summable hgeom
    _ = ‖D‖ / (1 - ‖D‖) := hgeom_tsum
    _ ≤ δ / (1 - δ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hD, hδ1, norm_nonneg D]

end ContinuousLinearEquiv

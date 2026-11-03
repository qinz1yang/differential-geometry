module

public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectedGraphRank

@[expose] public section

set_option autoImplicit false
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_mul_le_norm_adjoint_apply_of_real_target [CompleteSpace V] (L : V →L[ℝ] ℝ)
    (z : ℝ) : ‖L‖ * ‖z‖ ≤ ‖L.adjoint z‖ := by
  have hz : L.adjoint z = z • L.adjoint 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have hnorm : ‖L.adjoint‖ ≤ ‖L.adjoint 1‖ := by
    refine L.adjoint.opNorm_le_bound (norm_nonneg _) (fun w => ?_)
    rw [show L.adjoint w = w • L.adjoint 1 by rw [← map_smul, smul_eq_mul, mul_one],
      norm_smul, mul_comm]
  have hiso : ‖L.adjoint‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ L
  rw [hz, norm_smul, mul_comm (‖z‖)]
  rw [hiso] at hnorm
  exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg z)

variable [FiniteDimensional ℝ V]

theorem projected_rank_of_one_dimensional_reference (T : ℝ →L[ℝ] H)
    (hT : ∀ z, ‖z‖ ≤ ‖T z‖) {C e : ℝ} (hTC : ‖T‖ ≤ C) (dη : V →L[ℝ] ℝ)
    (hlow : 9 / 10 < ‖dη‖) (hup : ‖dη‖ ≤ 2) (D : V →L[ℝ] H)
    (hD : ‖D - T.comp dη‖ ≤ e) (he : e < 2 / 5) (heC : e ≤ C) :
    let P := T.range.orthogonalProjectionOnto.comp D
    Function.Surjective P ∧ ‖D - T.range.subtypeL.comp P‖ ≤ e ∧
      ∀ v ∈ P.kerᗮ, 1 / 2 * ‖v‖ ≤ ‖P v‖ ∧ ‖P v‖ ≤ 3 * C * ‖v‖ := by
  have hadj : ∀ z, 9 / 10 * ‖z‖ ≤ ‖dη.adjoint z‖ := fun z =>
    (mul_le_mul_of_nonneg_right hlow.le (norm_nonneg z)).trans
      (norm_mul_le_norm_adjoint_apply_of_real_target dη z)
  obtain ⟨hsurj, hnormal, hsv⟩ := projected_range_surjective_of_approximation T dη D
    (by norm_num : (0 : ℝ) < 9 / 10) (by linarith) hadj hT hTC hup hD
  refine ⟨hsurj, hnormal, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hsv v hv
  have hv0 := norm_nonneg v
  constructor
  · nlinarith
  · nlinarith

end ContinuousLinearMap

namespace DifferentialGeometry.Analysis

theorem eq_of_full_marker_block {R ζ η a : ℝ} (hR : 0 < R) (hvec : R * ζ * η = R * a)
    (hmarker : R * ζ = R) : ζ = 1 ∧ η = a := by
  have hζ : ζ = 1 := by
    have := mul_left_cancel₀ hR.ne' (hmarker.trans (mul_one R).symm)
    exact this
  refine ⟨hζ, ?_⟩
  rw [hζ, mul_one] at hvec
  exact mul_left_cancel₀ hR.ne' hvec

end DifferentialGeometry.Analysis

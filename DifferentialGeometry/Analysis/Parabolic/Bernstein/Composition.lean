module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

theorem cutoff_profile_operator_bound
    {a U c Q Ceta E r P ep epp G : Real}
    (ha0 : 0 ≤ a)
    (hU : 0 ≤ U) (hc : 0 ≤ c) (hQ : 0 ≤ Q) (hCeta : 0 ≤ Ceta)
    (hE0 : 0 ≤ E) (hEU : E ≤ U) (hr : 0 < r)
    (hactive : 1 ≤ a * E * r)
    (hP : -E * (2 * c / r + Q) ≤ P)
    (hep0 : ep ≤ 0) (hep : |ep| ≤ Ceta) (hepp : |epp| ≤ Ceta)
    (hG0 : 0 ≤ G) (hG : G ≤ a ^ 2 * U ^ 2) :
    ep * (a * P) - epp * G ≤
      Ceta * (2 * c * a ^ 2 * U ^ 2 + a * U * Q + a ^ 2 * U ^ 2) := by
  have hE_sq : E ^ 2 ≤ U ^ 2 :=
    (sq_le_sq₀ hE0 hU).2 hEU
  have hinv : 1 / r ≤ a * E := by
    exact (div_le_iff₀ hr).2 (by simpa [mul_assoc] using hactive)
  have hAEdiv : a * E / r ≤ a ^ 2 * U ^ 2 := by
    calc
      a * E / r = a * E * (1 / r) := by ring
      _ ≤ a * E * (a * E) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg ha0 hE0)
      _ = a ^ 2 * E ^ 2 := by ring
      _ ≤ a ^ 2 * U ^ 2 :=
        mul_le_mul_of_nonneg_left hE_sq (sq_nonneg a)
  have hA :
      a * E * (2 * c / r + Q) ≤
        2 * c * a ^ 2 * U ^ 2 + a * U * Q := by
    calc
      a * E * (2 * c / r + Q) =
          2 * c * (a * E / r) + a * E * Q := by ring
      _ ≤ 2 * c * (a ^ 2 * U ^ 2) + a * U * Q :=
        add_le_add
          (mul_le_mul_of_nonneg_left hAEdiv
            (mul_nonneg (by norm_num) hc))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hEU ha0) hQ)
      _ = 2 * c * a ^ 2 * U ^ 2 + a * U * Q := by ring
  have hA0 : 0 ≤ a * E * (2 * c / r + Q) := by
    positivity
  have hPu :
      -(a * E * (2 * c / r + Q)) ≤ a * P := by
    have h := mul_le_mul_of_nonneg_left hP ha0
    nlinarith
  have hep_neg : -ep ≤ Ceta := by
    linarith [(abs_le.mp hep).1]
  have hepp_neg : -epp ≤ Ceta := by
    linarith [(abs_le.mp hepp).1]
  have hfirst :
      ep * (a * P) ≤
        Ceta * (2 * c * a ^ 2 * U ^ 2 + a * U * Q) := by
    calc
      ep * (a * P) ≤
          ep * (-(a * E * (2 * c / r + Q))) :=
        mul_le_mul_of_nonpos_left hPu hep0
      _ = (-ep) * (a * E * (2 * c / r + Q)) := by ring
      _ ≤ Ceta * (a * E * (2 * c / r + Q)) :=
        mul_le_mul_of_nonneg_right hep_neg hA0
      _ ≤ Ceta * (2 * c * a ^ 2 * U ^ 2 + a * U * Q) :=
        mul_le_mul_of_nonneg_left hA hCeta
  have hsecond : -epp * G ≤ Ceta * (a ^ 2 * U ^ 2) := by
    calc
      -epp * G ≤ Ceta * G :=
        mul_le_mul_of_nonneg_right hepp_neg hG0
      _ ≤ Ceta * (a ^ 2 * U ^ 2) :=
        mul_le_mul_of_nonneg_left hG hCeta
  calc
    ep * (a * P) - epp * G =
        ep * (a * P) + (-epp * G) := by ring
    _ ≤ Ceta * (2 * c * a ^ 2 * U ^ 2 + a * U * Q) +
          Ceta * (a ^ 2 * U ^ 2) :=
      add_le_add hfirst hsecond
    _ = Ceta * (2 * c * a ^ 2 * U ^ 2 + a * U * Q + a ^ 2 * U ^ 2) := by
      ring

end DifferentialGeometry.Analysis.Parabolic

module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Connection

theorem norm_le_two_mul_of_metric_quadratic_bound {δ na nb nD : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hna : 0 ≤ na) (hnb : 0 ≤ nb) (hnD : 0 ≤ nD)
    (hquad : (1 - δ) * nD ^ 2 ≤ (3 / 2 : ℝ) * (δ * na * nb * nD)) :
    nD ≤ 2 * δ * na * nb := by
  have hP : 0 ≤ δ * na * nb := by positivity
  by_contra hcon
  have hcon' : 2 * δ * na * nb < nD := lt_of_not_ge hcon
  have h1 : 2 * δ * na * nb * nD ≤ nD * nD :=
    mul_le_mul_of_nonneg_right hcon'.le hnD
  nlinarith

theorem norm_leviCivita_sub_le_of_metric_close
    {E : Type*} [Sub E] {G H : E → E → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hHnonneg : ∀ v : E, 0 ≤ H v v)
    (hclose : ∀ v : E, (1 - δ) * H v v ≤ G v v)
    (γ Γ a b : E) (nT : E → E → E → ℝ)
    (hkey : ∀ c : E, G (γ - Γ) c =
      (1 / 2 : ℝ) * (nT a b c + nT b c a - nT c a b))
    (hnT : ∀ x y z : E, |nT x y z| ≤
      δ * Real.sqrt (H x x) * Real.sqrt (H y y) * Real.sqrt (H z z)) :
    Real.sqrt (H (γ - Γ) (γ - Γ)) ≤
      2 * δ * Real.sqrt (H a a) * Real.sqrt (H b b) := by
  set Dv : E := γ - Γ with hDvdef
  set na : ℝ := Real.sqrt (H a a) with hna
  set nb : ℝ := Real.sqrt (H b b) with hnb
  set nD : ℝ := Real.sqrt (H Dv Dv) with hnD
  have hna0 : 0 ≤ na := Real.sqrt_nonneg _
  have hnb0 : 0 ≤ nb := Real.sqrt_nonneg _
  have hnD0 : 0 ≤ nD := Real.sqrt_nonneg _
  have hDsq : H Dv Dv = nD ^ 2 := (Real.sq_sqrt (hHnonneg Dv)).symm
  have b1 := abs_le.mp (hnT a b Dv)
  have b2 := abs_le.mp (hnT b Dv a)
  have b3 := abs_le.mp (hnT Dv a b)
  have hup : G Dv Dv ≤ (3 / 2 : ℝ) * (δ * na * nb * nD) := by
    rw [hkey Dv]
    nlinarith [b1.2, b2.2, b3.1]
  have hquad : (1 - δ) * nD ^ 2 ≤ (3 / 2 : ℝ) * (δ * na * nb * nD) := by
    rw [← hDsq]
    exact (hclose Dv).trans hup
  have hnDle : nD ≤ 2 * δ * na * nb :=
    norm_le_two_mul_of_metric_quadratic_bound hδ0 hδ hna0 hnb0 hnD0 hquad
  simpa [nD, na, nb, Dv] using hnDle

end Connection
end Geometry
end DifferentialGeometry

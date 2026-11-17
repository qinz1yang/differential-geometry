module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphPhase
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryHypGaugeArg
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.GaugeReflection
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.Angle

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ClosedTriangle

namespace Sph

theorem psiS_ofReal (a : ℝ) (z : ℂ) : psiS a z = -arg (1 + a * z) := by
  rw [psiS, conj_ofReal]

theorem psiS_sub_psiS_of_wall {a : ℝ} {b z : ℂ} (hz : 0 < (1 + a * z).re)
    (hB : 0 < (1 + a * b).re) (hY : 0 < (1 + conj (discA a b) * discA a z).re)
    (hY' : (1 + conj (discA a b) * discA a z).im = 0) :
    psiS b z - psiS a z = arg (1 + a * b) := by
  have hz0 : 1 + (a : ℂ) * z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hz0' : 1 + z * (a : ℂ) ≠ 0 := by simpa [mul_comm] using hz0
  have hb0 : 1 + (a : ℂ) * b ≠ 0 := fun h => by rw [h] at hB; simp at hB
  have hYne : 1 + conj (discA a b) * discA a z ≠ 0 := by
    intro h
    rw [h] at hY
    simp at hY
  have ha : (1 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hR := one_add_conj_mul_div hz0 hb0
  have hcB : conj (1 + (a : ℂ) * b) / (1 + (a : ℂ) ^ 2) ≠ 0 :=
    div_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hb0) ha
  have h1 : 1 + conj b * z ≠ 0 := by
    intro h
    rw [h, zero_div] at hR
    exact (mul_ne_zero hcB hYne) hR.symm
  by_cases hdb : discA a b = 0
  · have hba : b = (a : ℂ) := by
      have hnum : b - (a : ℂ) = 0 := by
        have h := hdb
        unfold discA at h
        exact (div_eq_zero_iff.mp h).resolve_right hb0
      exact sub_eq_zero.mp hnum
    subst hba
    have harg : arg (1 + (a : ℂ) * (a : ℂ)) = 0 := by
      rw [show 1 + (a : ℂ) * (a : ℂ) = ((1 + a ^ 2 : ℝ) : ℂ) by push_cast; ring,
        arg_ofReal_of_nonneg (le_of_lt (by positivity))]
    rw [harg, sub_self]
  · let κ : ℂ := discA a b / conj (discA a b)
    have hconjdb0 : conj (discA a b) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hdb
    have hκ : κ * conj (discA a b) = discA a b := by
      dsimp only [κ]
      exact div_mul_cancel₀ _ hconjdb0
    have hYreal : conj (discA a b) * discA a z =
        (((conj (discA a b) * discA a z).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hY'
    have hcross : discA a b * conj (discA a z) = conj (discA a b) * discA a z := by
      calc
        discA a b * conj (discA a z) = conj (conj (discA a b) * discA a z) := by simp
        _ = conj (((conj (discA a b) * discA a z).re : ℝ) : ℂ) := by
          conv_lhs => rw [hYreal]
        _ = ((conj (discA a b) * discA a z).re : ℝ) := by simp
        _ = conj (discA a b) * discA a z := hYreal.symm
    have hκz : κ * conj (discA a z) = discA a z := by
      dsimp only [κ]
      rw [div_mul_eq_mul_div, hcross]
      field_simp [hconjdb0]
    have hdenz : 1 - (a : ℂ) * discA a z ≠ 0 := by
      unfold discA
      rw [show 1 - (a : ℂ) * ((z - (a : ℂ)) / (1 + (a : ℂ) * z)) =
          (1 + (a : ℂ) ^ 2) / (1 + (a : ℂ) * z) by field_simp [hz0]; ring]
      exact div_ne_zero ha hz0
    have hdiscInv : discInvA a (discA a z) = z := by
      unfold discInvA
      rw [div_eq_iff hdenz]
      unfold discA
      field_simp [hz0, hz0']
      ring
    have hrefl : reflA a κ z = z := by
      unfold reflA
      rw [hκz]
      exact hdiscInv
    have hd0 : 1 - (a : ℂ) * (κ * conj (discA a z)) ≠ 0 := by
      rw [hκz]
      exact hdenz
    have h1' : 1 + conj b * reflA a κ z ≠ 0 := by
      rw [hrefl]
      exact h1
    have hang := disk_coordinate_gauge_defect (a := a) (b := b) (κ := κ) (z := z)
      hκ hz0 hb0 hd0 h1 h1'
    rw [hrefl] at hang
    set Y := 1 + conj (discA a b) * discA a z with hYdef
    have hYr : Y = ((Y.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hY'
    set r := Y.re with hrdef
    have hpos : (0 : ℝ) < r / (1 + a ^ 2) := by
      have hrpos : 0 < r := by simpa [hrdef] using hY
      positivity
    have heq : 1 + conj b * z =
        ((r / (1 + a ^ 2) : ℝ) : ℂ) * (conj (1 + a * b) * (1 + a * z)) := by
      rw [← div_mul_cancel₀ (1 + conj b * z) hz0, hR, hYr]
      push_cast
      ring
    have hcB' : conj (1 + (a : ℂ) * b) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hb0
    have hargB : |arg (1 + (a : ℂ) * b)| < Real.pi / 2 :=
      abs_arg_lt_pi_div_two_iff.2 (Or.inl hB)
    have hargz : |arg (1 + (a : ℂ) * z)| < Real.pi / 2 :=
      abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
    have hne : arg (1 + (a : ℂ) * b) ≠ Real.pi := by
      intro h
      rw [h, abs_of_pos Real.pi_pos] at hargB
      linarith [Real.pi_pos]
    have hconj : arg (conj (1 + (a : ℂ) * b)) = -arg (1 + (a : ℂ) * b) := by
      rw [arg_conj]
      simp [hne]
    have hmul : arg (conj (1 + (a : ℂ) * b) * (1 + a * z)) =
        arg (conj (1 + (a : ℂ) * b)) + arg (1 + a * z) := by
      apply arg_mul hcB' hz0
      rw [hconj]
      constructor <;> linarith [abs_lt.1 hargB, abs_lt.1 hargz]
    have hargs : arg (1 + conj b * z) = -arg (1 + (a : ℂ) * b) + arg (1 + a * z) := by
      rw [heq, arg_real_mul _ hpos, hmul, hconj]
    have hang' : ((2 * (arg (1 + conj b * z) - arg (1 + a * z)) : ℝ) : Real.Angle) =
        ((-2 * arg (1 + (a : ℂ) * b) : ℝ) : Real.Angle) := by
      rw [← hang]
      congr 1
      ring
    have hbound : |2 * (arg (1 + conj b * z) - arg (1 + a * z)) -
        (-2 * arg (1 + (a : ℂ) * b))| < 2 * Real.pi := by
      rw [hargs]
      ring_nf
      rw [abs_zero]
      positivity
    have hreal := Real.Angle.eq_of_coe_angle_eq_of_abs_sub_lt_two_pi
      hang' hbound
    rw [psiS, psiS, conj_ofReal]
    linarith

end Sph

end ClosedTriangle

end Seifert

end ThreeManifold

end Topology

end DifferentialGeometry

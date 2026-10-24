import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace
import DifferentialGeometry.Geometry.Exponential.Flat.OrthogonalFiniteTrace
import DifferentialGeometry.Geometry.Affine.Crystallographic.Involution

set_option autoImplicit false

noncomputable section

open Module

namespace DifferentialGeometry.Geometry.FlatSurface

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem involution_fixedVector_uniqueLine (L : E3 ≃ₗᵢ[ℝ] E3) (hp : L ^ 2 = 1)
    (hne : L ≠ 1) (hpos : 0 < LinearMap.det L.toLinearMap) (q v : E3)
    (hq : q ≠ 0) (hfixq : L q = q) (hfixv : L v = v) : ∃ a : ℝ, v = a • q := by
  obtain ⟨q₀, hq₀, huniq⟩ :=
    DifferentialGeometry.Geometry.OrthogonalThree.fixedSpace_finrank_one_of_involution
      L hp hne hpos
  obtain ⟨a, ha⟩ := huniq q hfixq
  obtain ⟨b, hb⟩ := huniq v hfixv
  have ha0 : a ≠ 0 := by
    intro hz
    apply hq
    rw [ha, hz, zero_smul]
  refine ⟨b / a, ?_⟩
  rw [hb, ha, smul_smul, div_mul_cancel₀ b ha0]

theorem commuting_involution_preserves_axis (L K : E3 ≃ₗᵢ[ℝ] E3)
    (hp : L ^ 2 = 1) (hne : L ≠ 1) (hpos : 0 < LinearMap.det L.toLinearMap)
    (hc : Commute L K) (q : E3) (hq : q ≠ 0) (hfixq : L q = q) : K q = q ∨ K q = -q := by
  have he := congrArg (fun T : E3 ≃ₗᵢ[ℝ] E3 => T q) hc.eq
  change L (K q) = K (L q) at he
  rw [hfixq] at he
  obtain ⟨a, ha⟩ := involution_fixedVector_uniqueLine L hp hne hpos q (K q) hq hfixq he
  have hm : |a| * ‖q‖ = 1 * ‖q‖ := by
    have hn := K.norm_map q
    rw [ha, norm_smul, Real.norm_eq_abs] at hn
    simpa only [one_mul] using hn
  have habs : |a| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hq) hm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with h | h
  · left
    rw [h, one_smul] at ha
    exact ha
  · right
    rw [h, neg_one_smul] at ha
    exact ha

end DifferentialGeometry.Geometry.FlatSurface

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

namespace Matrix

open scoped BigOperators

theorem quadraticForm_inv_le_of_quadraticForm_le
    {n : Type*} [Fintype n] [DecidableEq n]
    {G H : Matrix n n ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {Lambda : ℝ} (hLambda : 1 ≤ Lambda)
    (h : ∀ v : n → ℝ,
      Lambda⁻¹ * (v ⬝ᵥ G *ᵥ v) ≤ v ⬝ᵥ H *ᵥ v) :
    ∀ ξ : n → ℝ,
      ξ ⬝ᵥ H⁻¹ *ᵥ ξ ≤ Lambda * (ξ ⬝ᵥ G⁻¹ *ᵥ ξ) := by
  classical
  intro ξ
  have hLambda_pos : 0 < Lambda := lt_of_lt_of_le zero_lt_one hLambda
  let y : n → ℝ := H⁻¹ *ᵥ ξ
  let z : n → ℝ := G⁻¹ *ᵥ ξ
  let QH : ℝ := ξ ⬝ᵥ H⁻¹ *ᵥ ξ
  let QG : ℝ := ξ ⬝ᵥ G⁻¹ *ᵥ ξ
  have hHH : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hGG : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)
  have hHy : H *ᵥ y = ξ := by
    rw [show y = H⁻¹ *ᵥ ξ from rfl, Matrix.mulVec_mulVec, hHH, Matrix.one_mulVec]
  have hGz : G *ᵥ z = ξ := by
    rw [show z = G⁻¹ *ᵥ ξ from rfl, Matrix.mulVec_mulVec, hGG, Matrix.one_mulVec]
  have hyH : y ⬝ᵥ H *ᵥ y = QH := by
    calc y ⬝ᵥ H *ᵥ y = y ⬝ᵥ ξ := by rw [hHy]
      _ = ξ ⬝ᵥ y := dotProduct_comm _ _
      _ = QH := by rfl
  have hzG : z ⬝ᵥ G *ᵥ z = QG := by
    calc z ⬝ᵥ G *ᵥ z = z ⬝ᵥ ξ := by rw [hGz]
      _ = ξ ⬝ᵥ z := dotProduct_comm _ _
      _ = QG := by rfl
  have hQG_nonneg : 0 ≤ QG := by
    exact hG.inv.posSemidef.dotProduct_mulVec_nonneg ξ
  have hGy_le : y ⬝ᵥ G *ᵥ y ≤ Lambda * QH := by
    have hscale := mul_le_mul_of_nonneg_left (h y) hLambda_pos.le
    have hscale' : y ⬝ᵥ G *ᵥ y ≤ Lambda * (y ⬝ᵥ H *ᵥ y) := by
      rw [← mul_assoc, mul_inv_cancel₀ hLambda_pos.ne', one_mul] at hscale
      exact hscale
    simpa [hyH] using hscale'
  have hcauchy : QH * QH ≤ (y ⬝ᵥ G *ᵥ y) * QG := by
    have hc := hG.star_dotProduct_mulVec_mul_le y z
    have hyGz : y ⬝ᵥ G *ᵥ z = QH := by
      calc y ⬝ᵥ G *ᵥ z = y ⬝ᵥ ξ := by rw [hGz]
        _ = y ⬝ᵥ H *ᵥ y := by rw [hHy]
        _ = QH := hyH
    simpa [hyGz, hyH, hzG] using hc
  by_cases hξ : ξ = 0
  · rw [hξ]
    simp
  have hQH_pos : 0 < QH := by
    exact hH.inv.dotProduct_mulVec_pos hξ
  have hsq : QH * QH ≤ (Lambda * QG) * QH := by
    calc QH * QH ≤ (y ⬝ᵥ G *ᵥ y) * QG := hcauchy
      _ ≤ (Lambda * QH) * QG :=
          mul_le_mul_of_nonneg_right hGy_le hQG_nonneg
      _ = (Lambda * QG) * QH := by ring
  exact le_of_mul_le_mul_right hsq hQH_pos

end Matrix

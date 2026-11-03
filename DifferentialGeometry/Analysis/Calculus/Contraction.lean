module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace DifferentialGeometry

theorem exists_fixedPoint_affineSimilarity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E ≃ₗᵢ[ℝ] E) (scale : ℝ) (hs : 0 < scale) (hne : scale ≠ 1) (b : E) :
    ∃ z : E, scale • L z + b = z := by
  let H (z : E) := scale • L z + b
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc : ContractingWith ⟨scale, hs.le⟩ H := by
      refine ⟨hlt, LipschitzWith.of_dist_le_mul ?_⟩
      intro z w
      change dist (scale • L z + b) (scale • L w + b) ≤ scale * dist z w
      rw [dist_add_right, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs, ← dist_eq_norm, L.dist_map]
    exact ⟨hc.fixedPoint H, hc.fixedPoint_isFixedPt⟩
  · let G (z : E) := L.symm (scale⁻¹ • (z - b))
    have hinv : 0 < scale⁻¹ := inv_pos.mpr hs
    have hc : ContractingWith ⟨scale⁻¹, hinv.le⟩ G := by
      refine ⟨(inv_lt_one₀ hs).mpr hgt, LipschitzWith.of_dist_le_mul ?_⟩
      intro z w
      change dist (L.symm (scale⁻¹ • (z - b))) (L.symm (scale⁻¹ • (w - b))) ≤
        scale⁻¹ * dist z w
      rw [L.symm.dist_map, dist_eq_norm, ← smul_sub,
        show (z - b) - (w - b) = z - w by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hinv, ← dist_eq_norm]
    have hinverse (z : E) : H (G z) = z := by
      change scale • L (L.symm (scale⁻¹ • (z - b))) + b = z
      rw [L.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, sub_add_cancel]
    let z := hc.fixedPoint G
    have hz : G z = z := hc.fixedPoint_isFixedPt
    refine ⟨z, ?_⟩
    change H z = z
    exact (congrArg H hz).symm.trans (hinverse z)

namespace Analysis

theorem eq_of_eq_of_lipschitz {a b : ℝ × ℝ → ℝ} {La Lb : ℝ}
    (hLa : 0 ≤ La) (_hLb : 0 ≤ Lb) (hprod : La * Lb < 1)
    (ha : ∀ x x' t, |a (x, t) - a (x', t)| ≤ La * |x - x'|)
    (hb : ∀ y y' t, |b (y, t) - b (y', t)| ≤ Lb * |y - y'|)
    {x y x' y' t : ℝ} (hx : x = a (y, t)) (hy : y = b (x, t))
    (hx' : x' = a (y', t)) (hy' : y' = b (x', t)) : x = x' ∧ y = y' := by
  have hxle : |x - x'| ≤ La * |y - y'| := by
    rw [hx, hx']
    exact ha y y' t
  have hyle : |y - y'| ≤ Lb * |x - x'| := by
    rw [hy, hy']
    exact hb x x' t
  have hdx : |x - x'| = 0 := by
    by_contra hne
    have hpos : 0 < |x - x'| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have hle : |x - x'| ≤ La * (Lb * |x - x'|) :=
      hxle.trans (mul_le_mul_of_nonneg_left hyle hLa)
    have hlt : La * Lb * |x - x'| < 1 * |x - x'| :=
      mul_lt_mul_of_pos_right hprod hpos
    nlinarith
  have hxx : x = x' := sub_eq_zero.mp (abs_eq_zero.mp hdx)
  have hyy : y = y' := by
    have hdy : |y - y'| = 0 := by
      rw [hdx, mul_zero] at hyle
      exact le_antisymm hyle (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hdy)
  exact ⟨hxx, hyy⟩

end Analysis

end DifferentialGeometry

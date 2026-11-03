module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

open Metric Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem abs_ratio_sub_ratio_bound {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    |a / b - c / d| ≤ |a - c| / b + |c| * |d - b| / (b * d) := by
  have heq : a / b - c / d = (a - c) / b + c * (d - b) / (b * d) := by
    field_simp
    ring
  rw [heq]
  apply (abs_add_le _ _).trans_eq
  rw [abs_div, abs_of_pos hb, abs_div, abs_mul, abs_mul,
    abs_of_pos hb, abs_of_pos hd]

namespace Convex

theorem lipschitzWith_gaugeRescale {g : E → ℝ} {c L : ℝ≥0} (h0 : ∀ x, 0 ≤ g x)
    (hle : ∀ x, g x ≤ c * ‖x‖) (hlip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) :
    LipschitzWith (2 * c + L) (fun x : E => (g x / ‖x‖) • x) := by
  let f : E → E := fun x => (g x / ‖x‖) • x
  change LipschitzWith (2 * c + L) f
  have hg0 : g 0 = 0 := le_antisymm (by simpa using hle 0) (h0 0)
  have hnorm (x : E) : ‖f x‖ = g x := by
    by_cases hx : x = 0
    · subst x
      simp [f, hg0]
    · simp only [f]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (h0 x) (norm_nonneg x))]
      field_simp
  have hc : (c : ℝ) ≤ 2 * (c : ℝ) + (L : ℝ) := by
    nlinarith [c.coe_nonneg, L.coe_nonneg]
  have hordered (x y : E) (hxy : ‖y‖ ≤ ‖x‖) :
      ‖f x - f y‖ ≤ (2 * (c : ℝ) + (L : ℝ)) * ‖x - y‖ := by
    by_cases hy : y = 0
    · subst y
      rw [show f 0 = 0 by simp [f], sub_zero, hnorm x, sub_zero]
      exact (hle x).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg x))
    by_cases hx : x = 0
    · subst x
      rw [show f 0 = 0 by simp [f], zero_sub, norm_neg, hnorm y]
      simp only [zero_sub, norm_neg]
      exact (hle y).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg y))
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hdec : f x - f y =
        (g x / ‖x‖) • (x - y) + (g x / ‖x‖ - g y / ‖y‖) • y := by
      simp only [f, smul_sub, sub_smul]
      abel
    have h1 : ‖(g x / ‖x‖) • (x - y)‖ ≤ (c : ℝ) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (h0 x) (norm_nonneg x))]
      have hcx : g x / ‖x‖ ≤ (c : ℝ) := by
        rw [div_le_iff₀ hxpos]
        exact hle x
      exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _)
    have h2 : ‖(g x / ‖x‖ - g y / ‖y‖) • y‖ ≤ ((c : ℝ) + (L : ℝ)) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hratio := abs_ratio_sub_ratio_bound (a := g x) (c := g y) hxpos hypos
      rw [abs_of_nonneg (h0 y)] at hratio
      have hnorm' : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
        simpa only [abs_sub_comm] using abs_norm_sub_norm_le x y
      have hcoef : |g x / ‖x‖ - g y / ‖y‖| * ‖y‖ ≤
          ((c : ℝ) + (L : ℝ)) * ‖x - y‖ := by
        calc
          _ ≤ (|g x - g y| / ‖x‖ +
              g y * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖)) * ‖y‖ :=
            mul_le_mul_of_nonneg_right hratio hypos.le
          _ = (‖y‖ / ‖x‖) * |g x - g y| + (g y / ‖x‖) * |‖y‖ - ‖x‖| := by
            field_simp
          _ ≤ 1 * ((L : ℝ) * ‖x - y‖) + (c : ℝ) * ‖x - y‖ := by
            apply add_le_add
            · exact mul_le_mul ((div_le_one hxpos).mpr hxy) (hlip x y) (abs_nonneg _) zero_le_one
            · have hgy : g y / ‖x‖ ≤ (c : ℝ) := by
                rw [div_le_iff₀ hxpos]
                exact (hle y).trans (mul_le_mul_of_nonneg_left hxy c.coe_nonneg)
              exact mul_le_mul hgy hnorm' (abs_nonneg _) c.coe_nonneg
          _ = ((c : ℝ) + (L : ℝ)) * ‖x - y‖ := by ring
      exact hcoef
    rw [hdec]
    calc
      _ ≤ ‖(g x / ‖x‖) • (x - y)‖ + ‖(g x / ‖x‖ - g y / ‖y‖) • y‖ := norm_add_le _ _
      _ ≤ (c : ℝ) * ‖x - y‖ + ((c : ℝ) + (L : ℝ)) * ‖x - y‖ := add_le_add h1 h2
      _ = (2 * (c : ℝ) + (L : ℝ)) * ‖x - y‖ := by ring
  have hmain (x y : E) : ‖f x - f y‖ ≤ (2 * (c : ℝ) + (L : ℝ)) * ‖x - y‖ := by
    rcases le_total ‖y‖ ‖x‖ with hxy | hxy
    · exact hordered x y hxy
    · simpa only [norm_sub_rev] using hordered y x hxy
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] using hmain x y

end Convex

theorem lipschitzWith_gaugeRescale_from_unitBall
    {s : Set E} {r R : ℝ≥0} (hc : Convex ℝ s) (hr : 0 < r) (hR : 0 < R)
    (hin : ball (0 : E) r ⊆ s) (hout : s ⊆ closedBall (0 : E) R) :
    LipschitzWith (2 * R + R ^ 2 / r) (gaugeRescale (ball (0 : E) 1) s) := by
  have hga : Absorbent ℝ s := (absorbent_ball_zero hr).mono hin
  have hg := hc.lipschitzWith_gauge hr hin
  have hlow (x : E) : ‖x‖ / (R : ℝ) ≤ gauge s x :=
    le_gauge_of_subset_closedBall hga R.coe_nonneg hout
  have hratio (x : E) (hx : x ≠ 0) : ‖x‖ / gauge s x ≤ R := by
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hgpos : 0 < gauge s x := (div_pos hxpos hR).trans_le (hlow x)
    apply (div_le_iff₀ hgpos).mpr
    have h := (div_le_iff₀ (show 0 < (R : ℝ) from hR)).mp (hlow x)
    simpa only [mul_comm] using h
  have hordered (x y : E) (hxy : ‖y‖ ≤ ‖x‖) :
      dist (gaugeRescale (ball (0 : E) 1) s x) (gaugeRescale (ball (0 : E) 1) s y) ≤
        (2 * (R : ℝ) + (R : ℝ) ^ 2 / r) * dist x y := by
    by_cases hy : y = 0
    · subst y
      by_cases hx : x = 0
      · subst x
        simp
      have hb := hratio x hx
      have hc0 : (R : ℝ) ≤ 2 * R + (R : ℝ) ^ 2 / r := by
        nlinarith [R.coe_nonneg, div_nonneg (sq_nonneg (R : ℝ)) r.coe_nonneg]
      rw [gaugeRescale_zero, dist_zero_right, gaugeRescale, gauge_unit_ball, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (gauge_nonneg _))]
      simpa only [dist_zero_right] using (mul_le_mul_of_nonneg_right hb (norm_nonneg x)).trans
        (mul_le_mul_of_nonneg_right hc0 (norm_nonneg x))
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hxpos : 0 < ‖x‖ := hypos.trans_le hxy
    have hgx : 0 < gauge s x := (div_pos hxpos hR).trans_le (hlow x)
    have hgy : 0 < gauge s y := (div_pos hypos hR).trans_le (hlow y)
    have hRx := hratio x (norm_pos_iff.mp hxpos)
    have hRy := hratio y hy
    have hRy' : ‖y‖ / gauge s x ≤ R :=
      (div_le_div_of_nonneg_right hxy hgx.le).trans hRx
    have hnorm : |‖x‖ - ‖y‖| ≤ dist x y := by
      simpa only [dist_eq_norm] using abs_norm_sub_norm_le x y
    have hgdiff : |gauge s y - gauge s x| ≤ (r : ℝ)⁻¹ * dist x y := by
      simpa only [Real.dist_eq, NNReal.coe_inv, abs_sub_comm] using hg.dist_le_mul x y
    have hcoef : |‖x‖ / gauge s x - ‖y‖ / gauge s y| * ‖y‖ ≤
        ((R : ℝ) + (R : ℝ) ^ 2 / r) * dist x y := by
      calc
        _ ≤ (|‖x‖ - ‖y‖| / gauge s x +
            ‖y‖ * |gauge s y - gauge s x| / (gauge s x * gauge s y)) * ‖y‖ := by
          have h := abs_ratio_sub_ratio_bound (a := ‖x‖) (c := ‖y‖) hgx hgy
          rw [abs_of_pos hypos] at h
          exact mul_le_mul_of_nonneg_right h hypos.le
        _ = (‖y‖ / gauge s x) * |‖x‖ - ‖y‖| +
            (‖y‖ / gauge s x) * (‖y‖ / gauge s y) * |gauge s y - gauge s x| := by ring
        _ ≤ (R : ℝ) * dist x y + (R : ℝ) * R * ((r : ℝ)⁻¹ * dist x y) := by
          apply add_le_add
          · exact mul_le_mul hRy' hnorm (abs_nonneg _) R.coe_nonneg
          · apply mul_le_mul _ hgdiff (abs_nonneg _) (mul_nonneg R.coe_nonneg R.coe_nonneg)
            exact mul_le_mul hRy' hRy (div_nonneg hypos.le hgy.le) R.coe_nonneg
        _ = _ := by ring
    have heq : gaugeRescale (ball (0 : E) 1) s x - gaugeRescale (ball (0 : E) 1) s y =
        (‖x‖ / gauge s x) • (x - y) +
          (‖x‖ / gauge s x - ‖y‖ / gauge s y) • y := by
      simp only [gaugeRescale, gauge_unit_ball]
      module
    rw [dist_eq_norm, heq]
    calc
      _ ≤ ‖(‖x‖ / gauge s x) • (x - y)‖ +
          ‖(‖x‖ / gauge s x - ‖y‖ / gauge s y) • y‖ := norm_add_le _ _
      _ = (‖x‖ / gauge s x) * dist x y +
          |‖x‖ / gauge s x - ‖y‖ / gauge s y| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hxpos.le hgx.le), dist_eq_norm]
      _ ≤ (R : ℝ) * dist x y + ((R : ℝ) + (R : ℝ) ^ 2 / r) * dist x y :=
        add_le_add (mul_le_mul_of_nonneg_right hRx dist_nonneg) hcoef
      _ = _ := by ring
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h : dist (gaugeRescale (ball (0 : E) 1) s x) (gaugeRescale (ball (0 : E) 1) s y) ≤
      (2 * (R : ℝ) + (R : ℝ) ^ 2 / r) * dist x y := by
    by_cases hxy : ‖y‖ ≤ ‖x‖
    · exact hordered x y hxy
    · simpa only [dist_comm] using hordered y x (le_of_not_ge hxy)
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow,
    NNReal.coe_div] using h

theorem lipschitzWith_gaugeRescale_to_unitBall
    {s : Set E} {r : ℝ≥0} (hc : Convex ℝ s) (hr : 0 < r)
    (hin : ball (0 : E) r ⊆ s) :
    LipschitzWith (3 / r) (gaugeRescale s (ball (0 : E) 1)) := by
  have hg := hc.lipschitzWith_gauge hr hin
  have hle (x : E) : gauge s x ≤ (r : ℝ≥0)⁻¹ * ‖x‖ := by
    have h := hg.dist_le_mul x 0
    simpa only [gauge_zero, dist_zero_right, Real.norm_eq_abs, Real.dist_eq, sub_zero,
      abs_of_nonneg (gauge_nonneg _), NNReal.coe_inv] using h
  have hlip (x y : E) : |gauge s x - gauge s y| ≤ (r : ℝ≥0)⁻¹ * ‖x - y‖ := by
    have h := hg.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h
    simpa only [NNReal.coe_inv] using h
  have h := Convex.lipschitzWith_gaugeRescale (g := gauge s) (c := r⁻¹) (L := r⁻¹)
    (fun x => gauge_nonneg x) hle hlip
  have hconst : 2 * r⁻¹ + r⁻¹ = (3 / r : ℝ≥0) := by
    rw [div_eq_mul_inv]
    ring
  rw [hconst] at h
  have hfun : gaugeRescale s (ball (0 : E) 1) = fun x : E => (gauge s x / ‖x‖) • x := by
    funext x
    rw [gaugeRescale, gauge_unit_ball]
  rw [hfun]
  exact h

end DifferentialGeometry.Analysis

end

module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoEMetricSpace Q]

theorem lipschitzOnWith_piecewise_of_eqOn_levelSet
    {f g : V → Q} {S : Set V} {a : V → ℝ} {r : ℝ} {K L : ℝ≥0}
    [∀ z : V, Decidable (z ∈ ({z | a z ≤ r} : Set V))]
    (hS : Convex ℝ S) (ha : Continuous a)
    (hin : LipschitzOnWith K f (S ∩ {z | a z ≤ r}))
    (hout : LipschitzOnWith L g (S ∩ {z | r ≤ a z}))
    (heq : EqOn f g (S ∩ {z | a z = r})) :
    LipschitzOnWith (max K L) (({z | a z ≤ r}).piecewise f g) S := by
  have hcross (x y : V) (hxS : x ∈ S) (hyS : y ∈ S)
      (hx : a x ≤ r) (hy : r < a y) :
      edist (({z | a z ≤ r}).piecewise f g x) (({z | a z ≤ r}).piecewise f g y) ≤
        ((max K L : ℝ≥0) : ℝ≥0∞) * edist x y := by
    rw [piecewise_eq_of_mem ({z | a z ≤ r} : Set V) f g hx, piecewise_eq_of_notMem ({z | a z ≤ r} : Set V) f g (not_le.mpr hy)]
    let b : ℝ → ℝ := fun t => a (AffineMap.lineMap x y t)
    have hb : Continuous b := ha.comp AffineMap.lineMap_continuous
    have hr : r ∈ Icc (b 0) (b 1) := by
      simpa [b] using And.intro hx hy.le
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hb.continuousOn hr
    let z := AffineMap.lineMap x y t
    have hz : z ∈ segment ℝ x y := lineMap_mem_segment ℝ x y ht
    have hzr : a z = r := htr
    have hzS := hS.segment_subset hxS hyS hz
    calc
      _ ≤ edist (f x) (f z) + edist (f z) (g y) := edist_triangle _ _ _
      _ = edist (f x) (f z) + edist (g z) (g y) := by rw [heq ⟨hzS, hzr⟩]
      _ ≤ (K : ℝ≥0∞) * edist x z + (L : ℝ≥0∞) * edist z y := add_le_add
        (hin ⟨hxS, hx⟩ ⟨hzS, hzr.le⟩)
        (hout ⟨hzS, hzr.ge⟩ ⟨hyS, hy.le⟩)
      _ ≤ ((max K L : ℝ≥0) : ℝ≥0∞) * edist x z + ((max K L : ℝ≥0) : ℝ≥0∞) * edist z y := by
        apply add_le_add
        · exact mul_le_mul' (by exact_mod_cast le_max_left K L) le_rfl
        · exact mul_le_mul' (by exact_mod_cast le_max_right K L) le_rfl
      _ = _ := by
        have hzsplit : edist x z + edist z y = edist x y := by
          rw [edist_dist, edist_dist, edist_dist,
            ← ENNReal.ofReal_add (dist_nonneg) (dist_nonneg), dist_add_dist_of_mem_segment hz]
        rw [← mul_add, hzsplit]
  have hout_piece : LipschitzOnWith L (({z | a z ≤ r}).piecewise f g) (S ∩ {z | r ≤ a z}) := by
    intro x hx y hy
    have hxg : (({z | a z ≤ r}).piecewise f g) x = g x := by
      by_cases hxr : a x = r
      · rw [piecewise_eq_of_mem ({z | a z ≤ r} : Set V) f g hxr.le, heq ⟨hx.1, hxr⟩]
      · rw [piecewise_eq_of_notMem ({z | a z ≤ r} : Set V) f g (by
          exact not_le.mpr (lt_of_le_of_ne hx.2 (Ne.symm hxr)))]
    have hyg : (({z | a z ≤ r}).piecewise f g) y = g y := by
      by_cases hyr : a y = r
      · rw [piecewise_eq_of_mem ({z | a z ≤ r} : Set V) f g hyr.le, heq ⟨hy.1, hyr⟩]
      · rw [piecewise_eq_of_notMem ({z | a z ≤ r} : Set V) f g (by
          exact not_le.mpr (lt_of_le_of_ne hy.2 (Ne.symm hyr)))]
    rw [hxg, hyg]
    exact hout hx hy
  intro x hxS y hyS
  by_cases hx : a x ≤ r
  · by_cases hy : a y ≤ r
    · rw [piecewise_eq_of_mem ({z | a z ≤ r} : Set V) f g hx, piecewise_eq_of_mem ({z | a z ≤ r} : Set V) f g hy]
      exact (hin ⟨hxS, hx⟩ ⟨hyS, hy⟩).trans
        (mul_le_mul' (show (K : ℝ≥0∞) ≤ ((max K L : ℝ≥0) : ℝ≥0∞) by exact_mod_cast le_max_left K L) le_rfl)
    · exact hcross x y hxS hyS hx (not_le.mp hy)
  · by_cases hy : a y ≤ r
    · simpa only [edist_comm] using hcross y x hyS hxS hy (not_le.mp hx)
    · exact (hout_piece ⟨hxS, (not_le.mp hx).le⟩ ⟨hyS, (not_le.mp hy).le⟩).trans
        (mul_le_mul' (show (L : ℝ≥0∞) ≤ ((max K L : ℝ≥0) : ℝ≥0∞) by exact_mod_cast le_max_right K L) le_rfl)

end DifferentialGeometry.Analysis

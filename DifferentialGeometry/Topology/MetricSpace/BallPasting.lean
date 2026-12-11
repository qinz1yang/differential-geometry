module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import DifferentialGeometry.Analysis.Calculus.Interpolation.LevelLipschitzPasting

public section

section

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped NNReal ENNReal

namespace DifferentialGeometry.Topology.MetricSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoEMetricSpace X]

private theorem exists_sphere_point_between {p x y : E} {r : ℝ}
    (hx : x ∈ closedBall p r) (hy : r ≤ dist y p) :
    ∃ z : E, dist z p = r ∧ dist x z ≤ dist x y ∧ dist z y ≤ dist x y := by
  let c : ℝ → E := AffineMap.lineMap x y
  have hc : Continuous (fun t => dist (c t) p) :=
    (AffineMap.lineMap_continuous (p := x) (q := y)).dist continuous_const
  have hends : r ∈ Icc (dist (c 0) p) (dist (c 1) p) := by
    simpa only [c, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
      mem_closedBall, mem_Icc] using
      And.intro hx hy
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hends
  have hzseg : c t ∈ segment ℝ x y := lineMap_mem_segment ℝ x y ht
  have hd := dist_add_dist_of_mem_segment hzseg
  exact ⟨c t, htr, by linarith [dist_nonneg (x := c t) (y := y)],
    by linarith [dist_nonneg (x := x) (y := c t)]⟩

theorem lipschitzWith_piecewise_closedBall_of_eqOn_sphere
    {p : E} {r : ℝ} {f g : E → X} {K L : ℝ≥0}
    (hf : LipschitzOnWith K f (closedBall p r))
    (hg : LipschitzOnWith L g {x | r ≤ dist x p})
    (heq : EqOn f g (sphere p r)) :
    letI : DecidablePred (· ∈ closedBall p r) := Classical.decPred _
    LipschitzWith (K + L) ((closedBall p r).piecewise f g) := by
  classical
  let h : E → X := (closedBall p r).piecewise f g
  have hmain : LipschitzOnWith (max K L) h univ := by
    apply Analysis.lipschitzOnWith_piecewise_of_eqOn_levelSet (f := f) (g := g) (S := univ)
      (a := fun z : E => dist z p) (r := r) (K := K) (L := L) convex_univ
    · exact continuous_id.dist continuous_const
    · intro x hx y hy
      exact hf hx.2 hy.2
    · intro x hx y hy
      exact hg hx.2 hy.2
    · intro x hx
      exact heq (mem_sphere.mpr hx.2)
  have hweak : LipschitzOnWith (K + L) h univ := fun x hx y hy =>
    (hmain hx hy).trans (by
      apply mul_le_mul'
      · exact_mod_cast max_le (le_add_of_nonneg_right L.coe_nonneg)
          (le_add_of_nonneg_left K.coe_nonneg)
      · exact le_rfl)
  simpa [LipschitzWith, h] using hweak

end DifferentialGeometry.Topology.MetricSpace

end

end

section

noncomputable section

open Set Metric
open scoped NNReal ENNReal

namespace DifferentialGeometry.Topology.MetricSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoEMetricSpace X]

theorem lipschitzOnWith_piecewise_closedBall_of_eqOn_sphere
    {S : Set E} (hS : Convex ℝ S) {p : E} {r : ℝ} {f g : E → X} {K L : ℝ≥0}
    (hf : LipschitzOnWith K f (S ∩ closedBall p r))
    (hg : LipschitzOnWith L g (S ∩ {x | r ≤ dist x p}))
    (heq : EqOn f g (S ∩ sphere p r)) :
    letI : DecidablePred (· ∈ closedBall p r) := Classical.decPred _
    LipschitzOnWith (K + L) ((closedBall p r).piecewise f g) S := by
  classical
  let h : E → X := (closedBall p r).piecewise f g
  have hmain : LipschitzOnWith (max K L) h S := by
    apply Analysis.lipschitzOnWith_piecewise_of_eqOn_levelSet (f := f) (g := g) (S := S)
      (a := fun z : E => dist z p) (r := r) (K := K) (L := L) hS
    · exact continuous_id.dist continuous_const
    · intro x hx y hy
      exact hf ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩
    · intro x hx y hy
      exact hg ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩
    · intro x hx
      exact heq ⟨hx.1, mem_sphere.mpr hx.2⟩
  have hweak : LipschitzOnWith (K + L) h S := fun x hx y hy =>
    (hmain hx hy).trans (by
      apply mul_le_mul'
      · exact_mod_cast max_le (le_add_of_nonneg_right L.coe_nonneg)
          (le_add_of_nonneg_left K.coe_nonneg)
      · exact le_rfl)
  simpa [h] using hweak

end DifferentialGeometry.Topology.MetricSpace

end

end

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Module
public import DifferentialGeometry.Geometry.Metric.Rank.PlanarCone

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Rank

theorem pos_or_of_nonneg_ne_zero {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : 0 < a ∨ 0 < b ∨ 0 < c := by
  by_contra hcon
  rw [not_or, not_or, not_lt, not_lt, not_lt] at hcon
  exact hne ⟨le_antisymm hcon.1 ha, le_antisymm hcon.2.1 hb, le_antisymm hcon.2.2 hc⟩

theorem no_relation_acute_four {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : Fin 4 → V)
    (hP : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → 0 < inner ℝ (P j - P i) (P k - P i))
    {a b c : ℝ} (hrel : a • (P 0 - P 3) + b • (P 1 - P 3) + c • (P 2 - P 3) = 0)
    (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : False := by
  have hneg : ∀ x y z : V, (-a) • x + (-b) • y + (-c) • z = -(a • x + b • y + c • z) :=
    fun x y z => by module
  have hrel' : (-a) • (P 0 - P 3) + (-b) • (P 1 - P 3) + (-c) • (P 2 - P 3) = 0 := by
    rw [hneg, hrel, neg_zero]
  have hne' : ¬ (-a = 0 ∧ -b = 0 ∧ -c = 0) := fun h =>
    hne ⟨neg_eq_zero.1 h.1, neg_eq_zero.1 h.2.1, neg_eq_zero.1 h.2.2⟩
  have hrel1 : b • (P 1 - P 3) + c • (P 2 - P 3) + a • (P 0 - P 3) = 0 := by
    rw [← hrel]; abel
  have hrel1' : (-b) • (P 1 - P 3) + (-c) • (P 2 - P 3) + (-a) • (P 0 - P 3) = 0 := by
    rw [← hrel']; abel
  have hrel2 : c • (P 2 - P 3) + a • (P 0 - P 3) + b • (P 1 - P 3) = 0 := by
    rw [← hrel]; abel
  have hrel2' : (-c) • (P 2 - P 3) + (-a) • (P 0 - P 3) + (-b) • (P 1 - P 3) = 0 := by
    rw [← hrel']; abel
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    rcases lt_trichotomy c 0 with hc | hc | hc <;>
    first
      | exact DifferentialGeometry.Geometry.Metric.Rank.all_same_sign P hP h01 h02 h03 h12 h13 h23 (by linarith) (by linarith)
          (by linarith) (DifferentialGeometry.Geometry.Metric.Rank.pos_or_of_nonneg_ne_zero (by linarith) (by linarith) (by linarith) hne)
          hrel
      | exact DifferentialGeometry.Geometry.Metric.Rank.all_same_sign P hP h01 h02 h03 h12 h13 h23 (α := -a) (β := -b) (γ := -c)
          (by linarith) (by linarith) (by linarith)
          (DifferentialGeometry.Geometry.Metric.Rank.pos_or_of_nonneg_ne_zero (by linarith) (by linarith) (by linarith) hne') hrel'
      | exact DifferentialGeometry.Geometry.Metric.Rank.cone_of_relation P hP (i := 0) (j := 1) (k := 2) (l := 3) h01 h02 h03 h12 h13
          h23 (by linarith) (by linarith) (by linarith) hrel
      | exact DifferentialGeometry.Geometry.Metric.Rank.cone_of_relation P hP (i := 0) (j := 1) (k := 2) (l := 3) h01 h02 h03 h12 h13
          h23 (α := -a) (β := -b) (γ := -c) (by linarith) (by linarith) (by linarith) hrel'
      | exact DifferentialGeometry.Geometry.Metric.Rank.cone_of_relation P hP (i := 1) (j := 2) (k := 0) (l := 3) h12 h01.symm h13
          h02.symm h23 h03 (α := b) (β := c) (γ := a) (by linarith) (by linarith)
          (by linarith) hrel1
      | exact DifferentialGeometry.Geometry.Metric.Rank.cone_of_relation P hP (i := 1) (j := 2) (k := 0) (l := 3) h12 h01.symm h13
          h02.symm h23 h03 (α := -b) (β := -c) (γ := -a) (by linarith) (by linarith)
          (by linarith) hrel1'
      | exact DifferentialGeometry.Geometry.Metric.Rank.cone_of_relation P hP (i := 2) (j := 0) (k := 1) (l := 3) h02.symm h12.symm h23
          h01 h03 h13 (α := c) (β := a) (γ := b) (by linarith) (by linarith) (by linarith)
          hrel2
      | exact DifferentialGeometry.Geometry.Metric.Rank.cone_of_relation P hP (i := 2) (j := 0) (k := 1) (l := 3) h02.symm h12.symm h23
          h01 h03 h13 (α := -c) (β := -a) (γ := -b) (by linarith) (by linarith)
          (by linarith) hrel2'

theorem inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem two_nsmul_innerSL_apply_fin_two (v w : EuclideanSpace ℝ (Fin 2)) :
    ((2 : ℕ) • innerSL ℝ v) w = 2 * (v 0 * w 0 + v 1 * w 1) := by
  rw [two_nsmul, add_apply, innerSL_apply_apply, inner_fin_two]
  ring

theorem rel_fin_two (u v w : EuclideanSpace ℝ (Fin 2)) :
    (v 0 * w 1 - v 1 * w 0) • u + (w 0 * u 1 - w 1 * u 0) • v + (u 0 * v 1 - u 1 * v 0) • w =
      0 := by
  ext k
  fin_cases k <;> simp <;> ring

theorem rel_deg (u w v : EuclideanSpace ℝ (Fin 2)) (hb : w 0 * u 1 - w 1 * u 0 = 0) :
    (u 0 * w 0 + u 1 * w 1) • u + (0 : ℝ) • v + (-(u 0 ^ 2 + u 1 ^ 2)) • w = 0 := by
  ext k
  fin_cases k
  · simp
    linear_combination (-(u 1)) * hb
  · simp
    linear_combination (u 0) * hb

theorem not_acute_four_points_plane (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hP : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → 0 < inner ℝ (P j - P i) (P k - P i)) :
    False := by
  by_cases hdeg : (P 1 - P 3) 0 * (P 2 - P 3) 1 - (P 1 - P 3) 1 * (P 2 - P 3) 0 = 0 ∧
      (P 2 - P 3) 0 * (P 0 - P 3) 1 - (P 2 - P 3) 1 * (P 0 - P 3) 0 = 0 ∧
      (P 0 - P 3) 0 * (P 1 - P 3) 1 - (P 0 - P 3) 1 * (P 1 - P 3) 0 = 0
  · have huw : 0 < (P 0 - P 3) 0 * (P 2 - P 3) 0 + (P 0 - P 3) 1 * (P 2 - P 3) 1 := by
      have := hP 3 0 2 (by decide) (by decide) (by decide)
      rwa [DifferentialGeometry.Geometry.Metric.Rank.inner_fin_two] at this
    have hu : 0 < (P 0 - P 3) 0 ^ 2 + (P 0 - P 3) 1 ^ 2 := by
      by_contra hcon
      rw [not_lt] at hcon
      have h0 : (P 0 - P 3) 0 ^ 2 = 0 := by
        nlinarith [sq_nonneg ((P 0 - P 3) 0), sq_nonneg ((P 0 - P 3) 1)]
      have h1 : (P 0 - P 3) 1 ^ 2 = 0 := by
        nlinarith [sq_nonneg ((P 0 - P 3) 0), sq_nonneg ((P 0 - P 3) 1)]
      have e0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
      have e1 := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      rw [e0, e1] at huw
      simp at huw
    exact DifferentialGeometry.Geometry.Metric.Rank.cone_of_relation P hP (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) huw.le le_rfl (by linarith)
      (DifferentialGeometry.Geometry.Metric.Rank.rel_deg (P 0 - P 3) (P 2 - P 3) (P 1 - P 3) hdeg.2.1)
  · exact DifferentialGeometry.Geometry.Metric.Rank.no_relation_acute_four P hP
      (DifferentialGeometry.Geometry.Metric.Rank.rel_fin_two (P 0 - P 3) (P 1 - P 3) (P 2 - P 3)) hdeg

end DifferentialGeometry.Geometry.Metric.Rank

module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.Busemann
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Geodesic

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def busemannRay (ξ : Metric.sphere (0 : E) 1) : ℝ → Hyperboloid E :=
  geodesicLine origin (0, (ξ : E))
    (by
      rw [DifferentialGeometry.lorentzForm_apply]
      simp)
    (by
      rw [DifferentialGeometry.lorentzForm_apply]
      simp)

@[simp] theorem busemannRay_time (ξ : Metric.sphere (0 : E) 1) (t : ℝ) :
    (busemannRay ξ t).time = Real.cosh t := by
  simp [busemannRay]

@[simp] theorem busemannRay_space (ξ : Metric.sphere (0 : E) 1) (t : ℝ) :
    (busemannRay ξ t).space = Real.sinh t • (ξ : E) := by
  simp [busemannRay]

theorem isometry_busemannRay (ξ : Metric.sphere (0 : E) 1) :
    Isometry (busemannRay ξ) :=
  isometry_geodesicLine _ _ _ _

private theorem inner_le_norm_space (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    inner ℝ x.space (ξ : E) ≤ ‖x.space‖ := by
  have h : ‖(ξ : E)‖ = 1 := norm_eq_of_mem_sphere ξ
  simpa only [h, mul_one] using real_inner_le_norm x.space (ξ : E)

private theorem sq_inner_le_sq_norm (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    inner ℝ x.space (ξ : E) ^ 2 ≤ ‖x.space‖ ^ 2 := by
  have h := abs_real_inner_le_norm x.space (ξ : E)
  have hξ : ‖(ξ : E)‖ = 1 := norm_eq_of_mem_sphere ξ
  rw [hξ, mul_one] at h
  nlinarith [abs_nonneg (inner ℝ x.space (ξ : E)), sq_abs (inner ℝ x.space (ξ : E))]

theorem pos_time_sub_inner (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    0 < x.time - inner ℝ x.space (ξ : E) := by
  have hi := inner_le_norm_space ξ x
  have ht : ‖x.space‖ < x.time := by
    nlinarith [x.time_sq, x.time_pos, norm_nonneg x.space]
  exact sub_pos.mpr (hi.trans_lt ht)

private theorem one_le_mul_time_add_inner (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    1 ≤ (x.time - inner ℝ x.space (ξ : E)) *
      (x.time + inner ℝ x.space (ξ : E)) := by
  have hs := sq_inner_le_sq_norm ξ x
  have ht : x.time ^ 2 - ‖x.space‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact x.time_sq_sub_inner_self
  nlinarith

private theorem cosh_dist_busemannRay (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E)
    (t : ℝ) :
    Real.cosh (dist x (busemannRay ξ t)) =
      (Real.exp t * (x.time - inner ℝ x.space (ξ : E)) +
        Real.exp (-t) * (x.time + inner ℝ x.space (ξ : E))) / 2 := by
  rw [Hyperboloid.cosh_dist]
  simp only [busemannRay_time, busemannRay_space, real_inner_smul_right]
  rw [Real.cosh_eq, Real.sinh_eq]
  rw [Real.exp_neg]
  field_simp
  ring

private theorem cosh_add_log (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) (t r : ℝ) :
    Real.cosh (t + Real.log (x.time - inner ℝ x.space (ξ : E)) + r) =
      (Real.exp t * (x.time - inner ℝ x.space (ξ : E)) * Real.exp r +
        Real.exp (-t) * (Real.exp r * (x.time - inner ℝ x.space (ξ : E)))⁻¹) / 2 := by
  have hpos := pos_time_sub_inner ξ x
  rw [Real.cosh_eq]
  have h1 : Real.exp (t + Real.log (x.time - inner ℝ x.space (ξ : E)) + r) =
      Real.exp t * (x.time - inner ℝ x.space (ξ : E)) * Real.exp r := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hpos]
  have h2 : Real.exp (-(t + Real.log (x.time - inner ℝ x.space (ξ : E)) + r)) =
      Real.exp (-t) * (Real.exp r * (x.time - inner ℝ x.space (ξ : E)))⁻¹ := by
    rw [show -(t + Real.log (x.time - inner ℝ x.space (ξ : E)) + r) =
      -t + -(Real.log (x.time - inner ℝ x.space (ξ : E))) + -r by ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hpos]
    rw [Real.exp_neg]
    field_simp
  rw [h1, h2]

private theorem le_dist_sub_busemannRay (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E)
    (t : ℝ) :
    Real.log (x.time - inner ℝ x.space (ξ : E)) ≤ dist x (busemannRay ξ t) - t := by
  have hpos := pos_time_sub_inner ξ x
  by_cases ht : t + Real.log (x.time - inner ℝ x.space (ξ : E)) ≤ 0
  · linarith [dist_nonneg (x := x) (y := busemannRay ξ t)]
  · have ht' : 0 < t + Real.log (x.time - inner ℝ x.space (ξ : E)) := lt_of_not_ge ht
    have h1 : Real.cosh (t + Real.log (x.time - inner ℝ x.space (ξ : E))) ≤
        Real.cosh (dist x (busemannRay ξ t)) := by
      rw [show t + Real.log (x.time - inner ℝ x.space (ξ : E)) =
        t + Real.log (x.time - inner ℝ x.space (ξ : E)) + 0 by ring]
      rw [cosh_add_log ξ x t 0, cosh_dist_busemannRay]
      norm_num only [Real.exp_zero, mul_one, inv_one, one_mul]
      have hle1 : (x.time - inner ℝ x.space (ξ : E))⁻¹ ≤
          x.time + inner ℝ x.space (ξ : E) := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        simpa [mul_comm] using one_le_mul_time_add_inner ξ x
      have he : 0 < Real.exp (-t) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_left hle1 he.le
      linarith
    have h2 := (Real.cosh_le_cosh.mp h1)
    rw [abs_of_nonneg (le_of_lt ht'), abs_of_nonneg dist_nonneg] at h2
    linarith

private theorem eventually_le_dist_sub_busemannRay (ξ : Metric.sphere (0 : E) 1)
    (x : Hyperboloid E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in Filter.atTop,
      dist x (busemannRay ξ t) - t ≤ Real.log (x.time - inner ℝ x.space (ξ : E)) + ε := by
  have hpos := pos_time_sub_inner ξ x
  let C : ℝ := (x.time + inner ℝ x.space (ξ : E)) -
    (Real.exp ε * (x.time - inner ℝ x.space (ξ : E)))⁻¹
  have hC : ∀ᶠ t : ℝ in Filter.atTop,
      |C| + 1 ≤ Real.exp t * ((x.time - inner ℝ x.space (ξ : E)) * (Real.exp ε - 1)) := by
    have hpos' : 0 < (x.time - inner ℝ x.space (ξ : E)) * (Real.exp ε - 1) := by
      have h1 : 1 < Real.exp ε := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr hε
      positivity
    have h := (Real.tendsto_exp_atTop.const_mul_atTop hpos').eventually
      (eventually_ge_atTop (|C| + 1))
    filter_upwards [h] with t ht
    simpa only [mul_comm] using ht
  have ht0 : ∀ᶠ t : ℝ in Filter.atTop,
      0 ≤ t + Real.log (x.time - inner ℝ x.space (ξ : E)) + ε := by
    have h : Tendsto (fun t : ℝ => t + Real.log (x.time - inner ℝ x.space (ξ : E)) + ε)
        Filter.atTop Filter.atTop := by
      simpa only [id_eq, add_assoc] using
        (tendsto_id (α := ℝ)).atTop_add (tendsto_const_nhds :
          Tendsto (fun _ : ℝ => Real.log (x.time - inner ℝ x.space (ξ : E)) + ε)
            Filter.atTop (nhds (Real.log (x.time - inner ℝ x.space (ξ : E)) + ε)))
    exact h.eventually (eventually_ge_atTop 0)
  have htpos : ∀ᶠ t : ℝ in Filter.atTop, 0 ≤ t := eventually_ge_atTop 0
  filter_upwards [hC, ht0, htpos] with t hCt ht0 htpos
  have hcoshle : Real.cosh (dist x (busemannRay ξ t)) ≤
      Real.cosh (t + Real.log (x.time - inner ℝ x.space (ξ : E)) + ε) := by
    rw [cosh_dist_busemannRay, cosh_add_log ξ x t ε]
    have he : 0 < Real.exp (-t) := Real.exp_pos _
    have he1 : Real.exp (-t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hCineq : Real.exp (-t) * C ≤ |C| := by
      calc
        Real.exp (-t) * C ≤ Real.exp (-t) * |C| :=
          mul_le_mul_of_nonneg_left (le_abs_self C) he.le
        _ ≤ 1 * |C| := mul_le_mul_of_nonneg_right he1 (abs_nonneg C)
        _ = |C| := one_mul _
    have hmul : |C| + 1 ≤ Real.exp t *
        ((x.time - inner ℝ x.space (ξ : E)) * (Real.exp ε - 1)) := hCt
    dsimp only [C] at hCineq
    rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hCineq, hmul]
  have h2 := (Real.cosh_le_cosh.mp hcoshle)
  rw [abs_of_nonneg ht0, abs_of_nonneg dist_nonneg] at h2
  linarith

theorem busemannFunction_busemannRay (ξ : Metric.sphere (0 : E) 1) (x : Hyperboloid E) :
    Geometry.Metric.busemannFunction (busemannRay ξ) x =
      Real.log (x.time - inner ℝ x.space (ξ : E)) := by
  have hlim : Tendsto (fun t : ℝ => dist x (busemannRay ξ t) - t) Filter.atTop
      (nhds (Real.log (x.time - inner ℝ x.space (ξ : E)))) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards with t
      exact lt_of_lt_of_le ha (le_dist_sub_busemannRay ξ x t)
    · intro a ha
      have hε : 0 < (a - Real.log (x.time - inner ℝ x.space (ξ : E))) / 2 := by linarith
      filter_upwards [eventually_le_dist_sub_busemannRay ξ x hε] with t ht
      linarith
  exact tendsto_nhds_unique
    (Geometry.Metric.busemannFunction_tendsto (isometry_busemannRay ξ) x) hlim

end DifferentialGeometry.Hyperboloid

module

public import DifferentialGeometry.Analysis.Calculus.PeriodicDistance
public import DifferentialGeometry.Geometry.Collapse.Klein.Examples
public import DifferentialGeometry.Topology.Surface.Recognition.SolidTorusSphereFacePartition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] kleinMetricSpace

theorem kSign_one : Klein.kSign 1 = -1 := by simp [Klein.kSign]

theorem kSign_two_mul (j : ℤ) : Klein.kSign (2 * j) = 1 := by
  simp [Klein.kSign, Int.negOnePow_two_mul]

theorem kSign_cases (k : ℤ) : (Klein.kSign k : ℝ) = 1 ∨ (Klein.kSign k : ℝ) = -1 := by
  rcases Int.isUnit_iff.mp (Int.negOnePow k).isUnit with h | h
  · left
    rw [Klein.kSign, h]
    norm_num
  · right
    rw [Klein.kSign, h]
    norm_num

theorem collapsed_le_norm_sub_smul (P : Klein.KleinPeriods) (u v : E3) (g : Klein.KleinGroup P) :
    Real.sqrt (Real.periodicDist P.a (u 0 - v 0) ^ 2 +
      (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2) ≤ ‖u - g • v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (u - g • v)), Topology.Surface.norm_sq_three]
  apply Real.sqrt_le_sqrt
  simp only [PiLp.sub_apply, Klein.kleinSmul_zero, Klein.kleinSmul_one, Klein.kleinSmul_two]
  have h0 : Real.periodicDist P.a (u 0 - v 0) ≤ |u 0 - (v 0 + (g.m : ℝ) * P.a)| := by
    have := Real.periodicDist_le P.a_pos (u 0 - v 0) g.m
    rwa [show u 0 - v 0 - (g.m : ℝ) * P.a = u 0 - (v 0 + (g.m : ℝ) * P.a) by ring] at this
  have hY : Real.periodicDist P.b ((Klein.kSign g.k : ℝ) * v 1 + (g.n : ℝ) * P.b) =
      Real.periodicDist P.b (v 1) :=
    Real.periodicDist_shift P.b_pos (v 1) _ (Klein.kSign_real_mul_self g.k) (kSign_cases g.k) g.n
  have h1 := Real.periodicDist_lipschitz P.b_pos (u 1)
    ((Klein.kSign g.k : ℝ) * v 1 + (g.n : ℝ) * P.b)
  rw [hY] at h1
  have hp0 := Real.periodicDist_nonneg P.a (u 0 - v 0)
  have s0 : Real.periodicDist P.a (u 0 - v 0) ^ 2 ≤ (u 0 - (v 0 + (g.m : ℝ) * P.a)) ^ 2 := by
    rw [← sq_abs (u 0 - (v 0 + (g.m : ℝ) * P.a))]
    exact pow_le_pow_left₀ hp0 h0 2
  have s1 : (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2 ≤
      (u 1 - ((Klein.kSign g.k : ℝ) * v 1 + (g.n : ℝ) * P.b)) ^ 2 := by
    rw [← sq_abs (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)),
      ← sq_abs (u 1 - ((Klein.kSign g.k : ℝ) * v 1 + (g.n : ℝ) * P.b))]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hC : (0 : ℝ) ≤ (u 2 - (v 2 + (g.k : ℝ) * (P.L / 2))) ^ 2 := sq_nonneg _
  linarith only [s0, s1, hC]

theorem le_dist_kleinPi_collapsed (P : Klein.KleinPeriods) (u v : E3) :
    Real.sqrt (Real.periodicDist P.a (u 0 - v 0) ^ 2 +
      (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2) ≤
      dist (Klein.kleinPi P u) (Klein.kleinPi P v) :=
  le_dist_kleinPi P u v _ (collapsed_le_norm_sub_smul P u v)

theorem exists_strip_match (c u v : ℝ) :
    ∃ k₀ : ℤ, (k₀ = 0 ∨ k₀ = 1) ∧ ∃ n : ℤ,
      |u - ((Klein.kSign k₀ : ℝ) * v + (n : ℝ) * c)| = |Real.periodicDist c u - Real.periodicDist c v| := by
  set ru := round (u / c)
  set rv := round (v / c)
  have h0 : (Klein.kSign 0 : ℝ) = 1 := by rw [Klein.kSign_zero]; norm_num
  have h1 : (Klein.kSign 1 : ℝ) = -1 := by rw [kSign_one]; norm_num
  unfold Real.periodicDist
  rcases le_or_gt 0 (u - c * ru) with hu | hu <;> rcases le_or_gt 0 (v - c * rv) with hv | hv
  · refine ⟨0, Or.inl rfl, ru - rv, ?_⟩
    rw [h0, abs_of_nonneg hu, abs_of_nonneg hv]
    push_cast
    ring_nf
  · refine ⟨1, Or.inr rfl, ru + rv, ?_⟩
    rw [h1, abs_of_nonneg hu, abs_of_neg hv]
    push_cast
    ring_nf
  · refine ⟨1, Or.inr rfl, ru + rv, ?_⟩
    rw [h1, abs_of_neg hu, abs_of_nonneg hv]
    push_cast
    rw [show u - (-1 * v + ((ru : ℝ) + rv) * c) = -(-(u - c * ru) - (v - c * rv)) by ring,
      abs_neg]
  · refine ⟨0, Or.inl rfl, ru - rv, ?_⟩
    rw [h0, abs_of_neg hu, abs_of_neg hv]
    push_cast
    rw [show u - (1 * v + ((ru : ℝ) - rv) * c) = -(-(u - c * ru) - -(v - c * rv)) by ring,
      abs_neg]

theorem exists_smul_norm_le_collapsed (P : Klein.KleinPeriods) (u v : E3) :
    ∃ g : Klein.KleinGroup P, ‖u - g • v‖ ≤ Real.sqrt (Real.periodicDist P.a (u 0 - v 0) ^ 2 +
      (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2 + (P.L / 2) ^ 2) := by
  obtain ⟨k₀, hk₀, n, hn⟩ := exists_strip_match P.b (u 1) (v 1)
  have hL := P.L_pos
  set j : ℤ := round ((u 2 - v 2 - (k₀ : ℝ) * (P.L / 2)) / P.L)
  have hj : |u 2 - (v 2 + ((k₀ + 2 * j : ℤ) : ℝ) * (P.L / 2))| ≤ P.L / 2 := by
    have h := abs_sub_round ((u 2 - v 2 - (k₀ : ℝ) * (P.L / 2)) / P.L)
    have e : u 2 - (v 2 + ((k₀ + 2 * j : ℤ) : ℝ) * (P.L / 2)) =
        P.L * ((u 2 - v 2 - (k₀ : ℝ) * (P.L / 2)) / P.L - (j : ℝ)) := by
      push_cast
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hL]
    have hmul := mul_le_mul_of_nonneg_left h hL.le
    linarith only [hmul]
  set m : ℤ := round ((u 0 - v 0) / P.a)
  refine ⟨⟨m, n, k₀ + 2 * j⟩, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), Topology.Surface.norm_sq_three]
  apply Real.sqrt_le_sqrt
  simp only [PiLp.sub_apply, Klein.kleinSmul_zero, Klein.kleinSmul_one, Klein.kleinSmul_two]
  have hks : Klein.kSign (k₀ + 2 * j) = Klein.kSign k₀ := by
    rw [Klein.kSign_add, kSign_two_mul, mul_one]
  have e0 : u 0 - (v 0 + (m : ℝ) * P.a) = (u 0 - v 0) - P.a * (round ((u 0 - v 0) / P.a) : ℝ) := by
    ring
  rw [e0, hks]
  have s0 : ((u 0 - v 0) - P.a * (round ((u 0 - v 0) / P.a) : ℝ)) ^ 2 =
      Real.periodicDist P.a (u 0 - v 0) ^ 2 := by
    rw [Real.periodicDist, sq_abs]
  have s1 : (u 1 - ((Klein.kSign k₀ : ℝ) * v 1 + (n : ℝ) * P.b)) ^ 2 =
      (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2 := by
    rw [← sq_abs, hn, sq_abs]
  have s2 : (u 2 - (v 2 + ((k₀ + 2 * j : ℤ) : ℝ) * (P.L / 2))) ^ 2 ≤ (P.L / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hj 2
  linarith only [s0, s1, s2]

theorem dist_kleinPi_le_collapsed (P : Klein.KleinPeriods) (u v : E3) :
    dist (Klein.kleinPi P u) (Klein.kleinPi P v) ≤ Real.sqrt (Real.periodicDist P.a (u 0 - v 0) ^ 2 +
      (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2 + (P.L / 2) ^ 2) := by
  obtain ⟨g, hg⟩ := exists_smul_norm_le_collapsed P u v
  exact (dist_kleinPi_le_smul P u v g).trans hg

theorem abs_dist_kleinPi_sub_collapsed_le (P : Klein.KleinPeriods) (u v : E3) :
    |dist (Klein.kleinPi P u) (Klein.kleinPi P v) - Real.sqrt (Real.periodicDist P.a (u 0 - v 0) ^ 2 +
      (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2)| ≤ P.L / 2 := by
  have hlo := le_dist_kleinPi_collapsed P u v
  have hup := dist_kleinPi_le_collapsed P u v
  have hL := half_pos P.L_pos
  set A := Real.periodicDist P.a (u 0 - v 0) ^ 2 + (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2
  have hA : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsq : Real.sqrt (A + (P.L / 2) ^ 2) ≤ Real.sqrt A + P.L / 2 := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) hL.le)]
    have hsqr : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hprod : (0 : ℝ) ≤ Real.sqrt A * (P.L / 2) := mul_nonneg (Real.sqrt_nonneg A) hL.le
    nlinarith only [hsqr, hprod]
  rw [abs_le]
  constructor <;> linarith

theorem abs_perDist_sub_le_dist (P : Klein.KleinPeriods) (u v : E3) :
    |Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)| ≤ dist (Klein.kleinPi P u) (Klein.kleinPi P v) := by
  refine le_trans ?_ (le_dist_kleinPi_collapsed P u v)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hp : (0 : ℝ) ≤ Real.periodicDist P.a (u 0 - v 0) ^ 2 := sq_nonneg _
  linarith only [hp]

theorem kleinUnit_strip_dist :
    1 / 4 ≤ dist (Klein.kleinPi kleinUnit (WithLp.toLp 2 ![0, 0, 0]))
        (Klein.kleinPi kleinUnit (WithLp.toLp 2 ![0, 1 / 4, 0])) ∧
      dist (Klein.kleinPi kleinUnit (WithLp.toLp 2 ![0, 0, 0]))
        (Klein.kleinPi kleinUnit (WithLp.toLp 2 ![0, 1 / 4, 0])) ≤
        Real.sqrt (1 / 16 + 1 / 4) := by
  have hr : round ((1 / 4 : ℝ) / 1) = 0 := by
    rw [round_eq_zero_iff]
    norm_num
  have hY0 : Real.periodicDist 1 0 = 0 := by simp [Real.periodicDist]
  have hY1 : Real.periodicDist 1 (1 / 4) = 1 / 4 := by
    rw [Real.periodicDist, hr]
    norm_num
  have hx : Real.periodicDist 1 (0 - 0) = 0 := by simp [Real.periodicDist]
  have hlo := le_dist_kleinPi_collapsed kleinUnit (WithLp.toLp 2 ![0, 0, 0])
    (WithLp.toLp 2 ![0, 1 / 4, 0])
  have hup := dist_kleinPi_le_collapsed kleinUnit (WithLp.toLp 2 ![0, 0, 0])
    (WithLp.toLp 2 ![0, 1 / 4, 0])
  simp only [kleinUnit, Matrix.cons_val_zero, Matrix.cons_val_one] at hlo hup
  rw [hx, hY0, hY1] at hlo hup
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hlo
    rw [show (0 : ℝ) ^ 2 + (0 - 1 / 4) ^ 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · refine hup.trans (le_of_eq ?_)
    norm_num

end DifferentialGeometry.Geometry.Collapse

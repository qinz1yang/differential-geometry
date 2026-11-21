module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.FinitePacking
public import DifferentialGeometry.Geometry.Metric.SupportScalePacking

@[expose] public section

set_option autoImplicit false

open Set Metric MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.MetricGeometry

variable {X : Type*} [PseudoMetricSpace X]

theorem support_meeting_sharp_bounds {ρ : X → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ)
    {p z : X} (hp : 0 < ρ p) (hz : 0 < ρ z) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (haΛ : 250 * (Λ * a) ≤ 1) (hcΛ : 250 * (Λ * c) ≤ 1)
    (hmeet : (closedBall z (c * ρ z) ∩ ball p (a * ρ p)).Nonempty) :
    99 / 100 < ρ z / ρ p ∧ ρ z / ρ p < 101 / 100 ∧ dist p z < (a + 101 / 100 * c) * ρ p ∧
      ∀ b : ℝ, 0 ≤ b → ball p (b * ρ p) ⊆ ball z ((100 / 99 * (a + b) + c) * ρ z) := by
  obtain ⟨q, hqz, hqp⟩ := hmeet
  change dist q z ≤ c * ρ z at hqz
  change dist q p < a * ρ p at hqp
  have hd : dist p z < a * ρ p + c * ρ z := by
    have ht := dist_triangle p q z
    rw [dist_comm p q] at ht
    linarith
  have hlip := hρ.dist_le_mul p z
  rw [Real.dist_eq] at hlip
  have hΛd : (Λ : ℝ) * dist p z ≤ (Λ * a) * ρ p + (Λ * c) * ρ z := by
    have h := mul_le_mul_of_nonneg_left hd.le (NNReal.coe_nonneg Λ)
    linarith
  have hx : (Λ * a) * ρ p ≤ ρ p / 250 := by nlinarith
  have hy : (Λ * c) * ρ z ≤ ρ z / 250 := by nlinarith
  have hup : ρ z * 249 < ρ p * 251 + ρ p / 100 := by
    nlinarith [(abs_le.mp (hlip.trans hΛd)).1]
  have hlo : ρ p * 249 ≤ ρ z * 251 := by
    nlinarith [(abs_le.mp (hlip.trans hΛd)).2]
  have hr1 : 99 / 100 < ρ z / ρ p := by
    rw [lt_div_iff₀ hp]; nlinarith
  have hr2 : ρ z / ρ p < 101 / 100 := by
    rw [div_lt_iff₀ hp]; nlinarith
  have hzp : ρ z < 101 / 100 * ρ p := by
    have h := (div_lt_iff₀ hp).mp hr2; linarith
  have hpz : ρ p < 100 / 99 * ρ z := by
    have h := (lt_div_iff₀ hp).mp hr1; linarith
  refine ⟨hr1, hr2, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hzp.le hc]
  · intro b hb x hx
    change dist x p < b * ρ p at hx
    change dist x z < (100 / 99 * (a + b) + c) * ρ z
    have ht := dist_triangle x p z
    have hab : 0 ≤ a + b := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hpz.le hab]

theorem edge_comparison_list_edge_bounds {ρ : X → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ)
    {p z : X} (hp : 0 < ρ p) (hz : 0 < ρ z) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hmeet : (closedBall z (15 * Δ * ρ z) ∩ ball p (20 * Δ * ρ p)).Nonempty) :
    99 / 100 < ρ z / ρ p ∧ ρ z / ρ p < 101 / 100 ∧ dist p z < 36 * Δ * ρ p ∧
      ball p (20 * Δ * ρ p) ⊆ ball z (57 * Δ * ρ z) := by
  have hΛ0 := NNReal.coe_nonneg Λ
  obtain ⟨h1, h2, h3, h4⟩ := support_meeting_sharp_bounds hρ hp hz (a := 20 * Δ) (c := 15 * Δ)
    (by positivity) (by positivity) (by nlinarith) (by nlinarith) hmeet
  refine ⟨h1, h2, h3.trans_le (by nlinarith), ?_⟩
  exact (h4 (20 * Δ) (by positivity)).trans (ball_subset_ball (by nlinarith))

theorem edge_comparison_list_slim_bounds {ρ : X → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ)
    {p z : X} (hp : 0 < ρ p) (hz : 0 < ρ z) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hmeet : (closedBall z (901002 * Δ * ρ z) ∩ ball p (20 * Δ * ρ p)).Nonempty) :
    99 / 100 < ρ z / ρ p ∧ ρ z / ρ p < 101 / 100 ∧
      dist p z < 92 / 100 * (1000000 * Δ) * ρ p ∧
      ball p (20 * Δ * ρ p) ⊆ ball z (91 / 100 * (1000000 * Δ) * ρ z) := by
  have hΛ0 := NNReal.coe_nonneg Λ
  obtain ⟨h1, h2, h3, h4⟩ := support_meeting_sharp_bounds hρ hp hz (a := 20 * Δ)
    (c := 901002 * Δ) (by positivity) (by positivity) (by nlinarith) (by nlinarith) hmeet
  refine ⟨h1, h2, h3.trans_le (by nlinarith), ?_⟩
  exact (h4 (20 * Δ) (by positivity)).trans (ball_subset_ball (by nlinarith))

theorem two_stratum_list_circle_bounds {ρ : X → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ)
    {p z : X} (hp : 0 < ρ p) (hz : 0 < ρ z) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hmeet : (closedBall z (10 * ρ z) ∩ ball p (10 * ρ p)).Nonempty) :
    99 / 100 < ρ z / ρ p ∧ ρ z / ρ p < 101 / 100 ∧ dist p z < 21 * ρ p ∧
      ball p (10 * ρ p) ⊆ ball z (32 * ρ z) := by
  have hΛ0 := NNReal.coe_nonneg Λ
  obtain ⟨h1, h2, h3, h4⟩ := support_meeting_sharp_bounds hρ hp hz (a := 10) (c := 10)
    (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) hmeet
  refine ⟨h1, h2, h3.trans_le (by nlinarith), ?_⟩
  exact (h4 10 (by norm_num)).trans (ball_subset_ball (by nlinarith))

theorem two_stratum_list_edge_bounds {ρ : X → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ)
    {p z : X} (hp : 0 < ρ p) (hz : 0 < ρ z) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hmeet : (closedBall z (15 * Δ * ρ z) ∩ ball p (10 * ρ p)).Nonempty) :
    99 / 100 < ρ z / ρ p ∧ ρ z / ρ p < 101 / 100 ∧
      ball p (10 * ρ p) ⊆ ball z (36 * Δ * ρ z) := by
  have hΛ0 := NNReal.coe_nonneg Λ
  obtain ⟨h1, h2, -, h4⟩ := support_meeting_sharp_bounds hρ hp hz (a := 10) (c := 15 * Δ)
    (by norm_num) (by positivity) (by nlinarith) (by nlinarith) hmeet
  exact ⟨h1, h2, (h4 10 (by norm_num)).trans (ball_subset_ball (by nlinarith))⟩

theorem two_stratum_list_slim_bounds {ρ : X → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ)
    {p z : X} (hp : 0 < ρ p) (hz : 0 < ρ z) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hmeet : (closedBall z (901002 * Δ * ρ z) ∩ ball p (10 * ρ p)).Nonempty) :
    99 / 100 < ρ z / ρ p ∧ ρ z / ρ p < 101 / 100 ∧
      ball p (10 * ρ p) ⊆ ball z (91 / 100 * (1000000 * Δ) * ρ z) := by
  have hΛ0 := NNReal.coe_nonneg Λ
  obtain ⟨h1, h2, -, h4⟩ := support_meeting_sharp_bounds hρ hp hz (a := 10)
    (c := 901002 * Δ) (by norm_num) (by positivity) (by nlinarith) (by nlinarith) hmeet
  exact ⟨h1, h2, (h4 10 (by norm_num)).trans (ball_subset_ball (by nlinarith))⟩

theorem card_supports_meeting_ball_le {ι : Type*} [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (I : Finset ι) (c : ι → X) (S : ι → Set X) {ρ : X → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {R C a b : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbudget : Λ * max R C ≤ 1 / 4)
    (hS : ∀ j ∈ I, S j ⊆ closedBall (c j) (C * ρ (c j)))
    (hdisj : (I : Set ι).PairwiseDisjoint fun j => ball (c j) (a * ρ (c j))) (p : X)
    (hpos : ∀ j ∈ I, (S j ∩ ball p (R * ρ p)).Nonempty →
      0 < μ.real (ball (c j) (a * ρ (c j))))
    (hfin : ∀ j ∈ I, (S j ∩ ball p (R * ρ p)).Nonempty →
      μ (ball (c j) (4 * (R + 2 * C + a) * ρ (c j))) ≠ ∞)
    (hcomp : ∀ j ∈ I, (S j ∩ ball p (R * ρ p)).Nonempty →
      μ.real (ball (c j) (4 * (R + 2 * C + a) * ρ (c j))) ≤
        b * μ.real (ball (c j) (a * ρ (c j)))) :
    ({j | j ∈ I ∧ (S j ∩ ball p (R * ρ p)).Nonempty}.ncard : ℝ) ≤ b := by
  classical
  let J := I.filter fun j => (S j ∩ ball p (R * ρ p)).Nonempty
  have hset : {j | j ∈ I ∧ (S j ∩ ball p (R * ρ p)).Nonempty} = (J : Set ι) := by
    ext j
    simp only [mem_ofPred_eq, Finset.coe_filter, J]
  rw [hset, Set.ncard_coe_finset]
  have hJ (j : ι) (hj : j ∈ J) : j ∈ I ∧ (S j ∩ ball p (R * ρ p)).Nonempty :=
    Finset.mem_filter.mp hj
  have hmeet (j : ι) (hj : j ∈ J) :
      (closedBall (c j) (C * ρ (c j)) ∩ ball p (R * ρ p)).Nonempty := by
    obtain ⟨y, hyS, hyp⟩ := (hJ j hj).2
    exact ⟨y, hS j (hJ j hj).1 hyS, hyp⟩
  apply card_le_of_disjoint_measure_comparison μ J (fun j => ball (c j) (a * ρ (c j)))
    (fun j => ball (c j) (4 * (R + 2 * C + a) * ρ (c j))) hb
  · exact hdisj.subset (fun j hj => (hJ j hj).1)
  · intro j _
    exact isOpen_ball.measurableSet
  · intro j hj
    exact hpos j (hJ j hj).1 (hJ j hj).2
  · intro j hj
    exact hfin j (hJ j hj).1 (hJ j hj).2
  · intro i hi j hj
    have h := enlarged_core_ball_subset_of_supports_meeting hρ (hρpos p) (hρpos (c j))
      (hρpos (c i)) hR hC ha hbudget (hmeet j hj) (hmeet i hi)
    simpa only [mul_assoc] using h
  · intro j hj
    exact hcomp j (hJ j hj).1 (hJ j hj).2

theorem real_line_edge_list_example :
    dist (0 : ℝ) 30 < 36 * 1 * 1 ∧ ball (0 : ℝ) (20 * 1 * 1) ⊆ ball (30 : ℝ) (57 * 1 * 1) := by
  have h := edge_comparison_list_edge_bounds (X := ℝ) (ρ := fun _ => (1 : ℝ)) (Λ := 0)
    (LipschitzWith.const 1) (p := 0) (z := 30) one_pos one_pos le_rfl (by norm_num)
    ⟨16, by rw [mem_closedBall, Real.dist_eq]; norm_num [abs_of_neg],
      by rw [mem_ball, Real.dist_eq]; norm_num⟩
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem real_line_two_stratum_list_example :
    ball (0 : ℝ) (10 * 1) ⊆ ball (15 : ℝ) (32 * 1) :=
  (two_stratum_list_circle_bounds (X := ℝ) (ρ := fun _ => (1 : ℝ)) (Λ := 0)
    (LipschitzWith.const 1) (p := 0) (z := 15) one_pos one_pos le_rfl (by norm_num)
    ⟨6, by rw [mem_closedBall, Real.dist_eq]; norm_num [abs_of_neg],
      by rw [mem_ball, Real.dist_eq]; norm_num⟩).2.2.2

end DifferentialGeometry.MetricGeometry

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ballRadialFunction (p : E) (R : ℝ) (u : E) : ℝ :=
  -⟪p, u⟫_ℝ + Real.sqrt (⟪p, u⟫_ℝ ^ 2 + (R ^ 2 - ‖p‖ ^ 2))

private theorem positive_quadratic_root {a b : ℝ} (hb : 0 < b) :
    0 < -a + Real.sqrt (a ^ 2 + b) ∧
      0 < a + Real.sqrt (a ^ 2 + b) ∧
      (-a + Real.sqrt (a ^ 2 + b)) ^ 2 +
        2 * a * (-a + Real.sqrt (a ^ 2 + b)) = b := by
  have harg : 0 ≤ a ^ 2 + b := by positivity
  have habs : |a| < Real.sqrt (a ^ 2 + b) := by
    rw [← Real.sqrt_sq_eq_abs a]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  refine ⟨by linarith [le_abs_self a], by linarith [neg_le_abs a], ?_⟩
  nlinarith [Real.sq_sqrt harg]

private theorem quadratic_le_iff_le_root {a b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    t ^ 2 + 2 * a * t ≤ b ↔ t ≤ -a + Real.sqrt (a ^ 2 + b) := by
  obtain ⟨_, hplus, heq⟩ := positive_quadratic_root (a := a) hb
  have hfactor : 0 < t + a + Real.sqrt (a ^ 2 + b) := by linarith
  have hid : t ^ 2 + 2 * a * t - b =
      (t - (-a + Real.sqrt (a ^ 2 + b))) * (t + a + Real.sqrt (a ^ 2 + b)) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ a ^ 2 + b by positivity)]
  rw [← sub_nonpos, hid, mul_nonpos_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact False.elim (hfactor.not_ge h)
    · exact sub_nonpos.mp h
  · intro h
    exact Or.inr ⟨sub_nonpos.mpr h, hfactor.le⟩

theorem ballRadialFunction_pos {p : E} {R : ℝ} (hp : ‖p‖ < R) (u : E) :
    0 < ballRadialFunction p R u := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg p) hp
  exact (positive_quadratic_root (a := ⟪p, u⟫_ℝ)
    (show 0 < R ^ 2 - ‖p‖ ^ 2 by nlinarith [norm_nonneg p])).1

theorem contDiff_ballRadialFunction {p : E} {R : ℝ} (hp : ‖p‖ < R) :
    ContDiff ℝ ∞ (ballRadialFunction p R) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg p) hp
  have hb : 0 < R ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hi : ContDiff ℝ ∞ (fun u : E ↦ ⟪p, u⟫_ℝ) := contDiff_const.inner ℝ contDiff_id
  exact hi.neg.add (((hi.pow 2).add contDiff_const).sqrt
    (fun u ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hb)))

theorem smul_add_mem_closedBall_iff {p u : E} {R t : ℝ}
    (hp : ‖p‖ < R) (hu : ‖u‖ = 1) (ht : 0 ≤ t) :
    t • u + p ∈ closedBall 0 R ↔ t ≤ ballRadialFunction p R u := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg p) hp
  have hb : 0 < R ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have heq : ‖t • u + p‖ ^ 2 = t ^ 2 + 2 * ⟪p, u⟫_ℝ * t + ‖p‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one,
      real_inner_smul_left, real_inner_comm u p]
    ring
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hR.le, heq]
  change t ^ 2 + 2 * ⟪p, u⟫_ℝ * t + ‖p‖ ^ 2 ≤ R ^ 2 ↔ _
  rw [← le_sub_iff_add_le]
  exact quadratic_le_iff_le_root hb ht

theorem smul_add_mem_ball_iff {p u : E} {R t : ℝ}
    (hp : ‖p‖ < R) (hu : ‖u‖ = 1) (ht : 0 ≤ t) :
    t • u + p ∈ ball 0 R ↔ t < ballRadialFunction p R u := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg p) hp
  have hb : 0 < R ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  let r := ballRadialFunction p R u
  have hr : 0 < r := ballRadialFunction_pos hp u
  have hnorm : ∀ s : ℝ, ‖s • u + p‖ ^ 2 = s ^ 2 + 2 * ⟪p, u⟫_ℝ * s + ‖p‖ ^ 2 := by
    intro s
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
      real_inner_smul_left, real_inner_comm u p]
    ring
  have hrnorm : ‖r • u + p‖ = R := by
    have hroot := (positive_quadratic_root (a := ⟪p, u⟫_ℝ) hb).2.2
    have hsq : ‖r • u + p‖ ^ 2 = R ^ 2 := by
      rw [hnorm r]
      dsimp only [r, ballRadialFunction] at hroot ⊢
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hsq
  have hclosed : t • u + p ∈ closedBall 0 R ↔ t ≤ r :=
    smul_add_mem_closedBall_iff hp hu ht
  constructor
  · intro hmem
    have hle : t ≤ r := hclosed.mp (ball_subset_closedBall hmem)
    refine lt_of_le_of_ne hle ?_
    intro htr
    have hlt : ‖t • u + p‖ < R := by
      rw [mem_ball_zero_iff] at hmem
      exact hmem
    have htr' : t = r := htr
    rw [htr', hrnorm] at hlt
    exact lt_irrefl R hlt
  · intro hlt
    rw [mem_ball_zero_iff]
    have hconv : t • u + p = (1 - t / r) • p + (t / r) • (r • u + p) := by
      rw [smul_add, smul_smul]
      have htr : (t / r) * r = t := by field_simp
      rw [htr]
      rw [show (1 - t / r) • p + (t • u + (t / r) • p) =
        t • u + ((1 - t / r) • p + (t / r) • p) by abel]
      rw [← add_smul, show (1 - t / r) + t / r = 1 by ring, one_smul]
    have hcoef : 0 ≤ t / r := div_nonneg ht hr.le
    have hcoef' : t / r < 1 := (div_lt_one hr).mpr hlt
    have h1 : ‖t • u + p‖ ≤ (1 - t / r) * ‖p‖ + (t / r) * ‖r • u + p‖ := by
      rw [hconv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1 - t / r), abs_of_nonneg hcoef]
    have h2 : (1 - t / r) * ‖p‖ + (t / r) * ‖r • u + p‖ < R := by
      rw [hrnorm]
      nlinarith [hp, hcoef, hcoef']
    exact lt_of_le_of_lt h1 h2

end DifferentialGeometry.Analysis

module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Analysis

private theorem quadraticSeminorm_nonneg
    {A : Type*} [AddCommGroup A] [Module ℝ A]
    (N : A → ℝ)
    (hadd : ∀ x y, N (x + y) ≤ 2 * N x + 2 * N y)
    (hsmul : ∀ (a : ℝ) x, N (a • x) = a ^ 2 * N x) (x : A) :
    0 ≤ N x := by
  have h0 : N (0 : A) = 0 := by
    have h := hsmul 0 (0 : A)
    simpa using h
  have hneg : N (-x) = N x := by
    rw [show -x = (-1 : ℝ) • x by simp, hsmul]
    norm_num
  have h := hadd x (-x)
  rw [add_neg_cancel, h0, hneg] at h
  norm_num at h
  linarith

theorem quadraticSeminorm_polarization_le
    {A : Type*} [AddCommGroup A] [Module ℝ A]
    (N : A → ℝ) (P : Fin 4 → A) {B : ℝ}
    (hadd : ∀ x y, N (x + y) ≤ 2 * N x + 2 * N y)
    (hsub : ∀ x y, N (x - y) ≤ 2 * N x + 2 * N y)
    (hsmul : ∀ (a : ℝ) x, N (a • x) = a ^ 2 * N x)
    (hP : ∀ i, N (P i) ≤ B) :
    N ((1 / 2 : ℝ) • (P 0 + P 1 - P 2 - P 3)) ≤ 4 * B := by
  have hnonneg : ∀ x : A, 0 ≤ N x := by
    intro x
    have h0 : N (x - x) = 0 := by
      have h := hsmul 0 (x - x)
      simpa using h
    have h := hsub x x
    rw [h0] at h
    linarith
  have h01 : N (P 0 + P 1) ≤ 4 * B := by
    calc
      N (P 0 + P 1) ≤ 2 * N (P 0) + 2 * N (P 1) := hadd _ _
      _ ≤ 2 * B + 2 * B := by linarith [hP 0, hP 1]
      _ = 4 * B := by ring
  have h23 : N (P 2 + P 3) ≤ 4 * B := by
    calc
      N (P 2 + P 3) ≤ 2 * N (P 2) + 2 * N (P 3) := hadd _ _
      _ ≤ 2 * B + 2 * B := by linarith [hP 2, hP 3]
      _ = 4 * B := by ring
  have hdecomp :
      (1 / 2 : ℝ) • (P 0 + P 1 - P 2 - P 3) =
        (1 / 2 : ℝ) • (P 0 + P 1) + (-(1 / 2 : ℝ)) • (P 2 + P 3) := by
    module
  rw [hdecomp]
  calc
    N ((1 / 2 : ℝ) • (P 0 + P 1) + (-(1 / 2 : ℝ)) • (P 2 + P 3)) ≤
        2 * N ((1 / 2 : ℝ) • (P 0 + P 1)) +
          2 * N ((-(1 / 2 : ℝ)) • (P 2 + P 3)) := hadd _ _
    _ = 2 * ((1 / 4 : ℝ) * N (P 0 + P 1)) +
          2 * ((1 / 4 : ℝ) * N (P 2 + P 3)) := by
        rw [hsmul, hsmul]
        norm_num
    _ ≤ 2 * ((1 / 4 : ℝ) * (4 * B)) + 2 * ((1 / 4 : ℝ) * (4 * B)) := by
        linarith [h01, h23]
    _ = 4 * B := by ring

theorem quadraticSeminorm_scaled_half_sum_le
    {A : Type*} [AddCommGroup A] [Module ℝ A]
    (N : A → ℝ) (x y : A) {B s : ℝ}
    (hadd : ∀ u v, N (u + v) ≤ 2 * N u + 2 * N v)
    (hsmul : ∀ (a : ℝ) u, N (a • u) = a ^ 2 * N u)
    (hx : N x ≤ B) (hy : N y ≤ B) (hs : s ^ 2 ≤ 1) :
    N (s • ((1 / 2 : ℝ) • (x + y))) ≤ B := by
  have hhalf : N ((1 / 2 : ℝ) • (x + y)) ≤ B := by
    calc
      N ((1 / 2 : ℝ) • (x + y)) = (1 / 4 : ℝ) * N (x + y) := by
        rw [hsmul]
        norm_num
      _ ≤ (1 / 4 : ℝ) * (2 * N x + 2 * N y) := by
        exact mul_le_mul_of_nonneg_left (hadd x y) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (2 * B + 2 * B) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ = B := by ring
  have hhalf_nonneg : 0 ≤ N ((1 / 2 : ℝ) • (x + y)) :=
    quadraticSeminorm_nonneg N hadd hsmul _
  calc
    N (s • ((1 / 2 : ℝ) • (x + y))) =
        s ^ 2 * N ((1 / 2 : ℝ) • (x + y)) := hsmul _ _
    _ ≤ 1 * B :=
      mul_le_mul hs hhalf hhalf_nonneg (by norm_num)
    _ = B := one_mul B

theorem quadraticSeminorm_scaled_three_term_le
    {A : Type*} [AddCommGroup A] [Module ℝ A]
    (N : A → ℝ) (x y z : A) {B s : ℝ}
    (hadd : ∀ u v, N (u + v) ≤ 2 * N u + 2 * N v)
    (hsmul : ∀ (a : ℝ) u, N (a • u) = a ^ 2 * N u)
    (hx : N x ≤ B) (hy : N y ≤ B) (hz : N z ≤ B) (hs : s ^ 2 ≤ 1) :
    N (s • (x + y + z)) ≤ 10 * B := by
  have hxy : N (x + y) ≤ 4 * B := by
    calc
      N (x + y) ≤ 2 * N x + 2 * N y := hadd _ _
      _ ≤ 2 * B + 2 * B := by linarith
      _ = 4 * B := by ring
  have hxyz : N (x + y + z) ≤ 10 * B := by
    calc
      N (x + y + z) ≤ 2 * N (x + y) + 2 * N z := hadd _ _
      _ ≤ 2 * (4 * B) + 2 * B := by linarith
      _ = 10 * B := by ring
  have hxyz_nonneg : 0 ≤ N (x + y + z) :=
    quadraticSeminorm_nonneg N hadd hsmul _
  calc
    N (s • (x + y + z)) = s ^ 2 * N (x + y + z) := hsmul _ _
    _ ≤ 1 * (10 * B) :=
      mul_le_mul hs hxyz hxyz_nonneg (by norm_num)
    _ = 10 * B := one_mul _

theorem symmetric_bilinear_polarization {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) (v w : V) :
    B v w = (B (v + w) (v + w) - B v v - B w w) / 2 := by
  simp only [map_add, add_apply, hB w v]
  ring

end Analysis
end DifferentialGeometry

end

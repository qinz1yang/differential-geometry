module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem exists_coeff_of_near_orthonormal_basis {z₁ z₂ : ℝ²} {δ : ℝ} (hδ : δ ≤ 1 / 5)
    (h₁ : ‖z₁ - EuclideanSpace.single 0 1‖ ≤ δ) (h₂ : ‖z₂ - EuclideanSpace.single 1 1‖ ≤ δ)
    (z : ℝ²) : ∃ a b : ℝ, a • z₁ + b • z₂ = z ∧ |a| + |b| ≤ 2 * ‖z‖ := by
  have hlow : ∀ a b : ℝ, |a| + |b| ≤ 2 * ‖a • z₁ + b • z₂‖ := by
    intro a b
    have hab : ‖a • (EuclideanSpace.single 0 1 : ℝ²) + b • EuclideanSpace.single 1 1‖ =
        Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    have hsq : 7 / 10 * (|a| + |b|) ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|), abs_nonneg a, abs_nonneg b]
    have herr : ‖a • (z₁ - EuclideanSpace.single 0 1) + b • (z₂ - EuclideanSpace.single 1 1)‖ ≤
        δ * (|a| + |b|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg a, abs_nonneg b, norm_nonneg (z₁ - EuclideanSpace.single 0 1),
        norm_nonneg (z₂ - EuclideanSpace.single 1 1)]
    have hsplit : a • z₁ + b • z₂ =
        (a • (EuclideanSpace.single 0 1 : ℝ²) + b • EuclideanSpace.single 1 1) +
          (a • (z₁ - EuclideanSpace.single 0 1) + b • (z₂ - EuclideanSpace.single 1 1)) := by
      simp only [smul_sub]
      abel
    have htri := norm_sub_norm_le
      (a • (EuclideanSpace.single 0 1 : ℝ²) + b • EuclideanSpace.single 1 1)
      (-(a • (z₁ - EuclideanSpace.single 0 1) + b • (z₂ - EuclideanSpace.single 1 1)))
    rw [sub_neg_eq_add, ← hsplit, norm_neg, hab] at htri
    have hs0 : 0 ≤ |a| + |b| := by positivity
    nlinarith
  let Lm : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun c => c 0 • z₁ + c 1 • z₂
      map_add' := fun c d => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun r c => by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  have hLm : ∀ c, Lm c = c 0 • z₁ + c 1 • z₂ := fun c => rfl
  have hinj : Function.Injective Lm := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h := hlow (c 0) (c 1)
    rw [← hLm, hc, norm_zero, mul_zero] at h
    have h0 : c 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (c 1)])
      (abs_nonneg _))
    have h1 : c 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (c 0)])
      (abs_nonneg _))
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) z
  refine ⟨c 0, c 1, by rw [← hLm, hc], ?_⟩
  have h := hlow (c 0) (c 1)
  rwa [← hLm, hc] at h

end DifferentialGeometry.Analysis

module

public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Spectral.MetricRealization
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
theorem exists_linear_bound_of_ball_bound
    {V : Type*} [Zero V] [MulActionWithZero ℝ V]
    (ν : V → ℝ) (hν_nonneg : ∀ T : V, 0 ≤ ν T)
    (hν_pos : ∀ T : V, T ≠ 0 → 0 < ν T)
    (hν_smul : ∀ (c : ℝ) (T : V), ν (c • T) = |c| * ν T)
    (g : SmoothRiemannianMetric I M)
    (B : V → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : ∀ (c : ℝ) (T : V) (x : M) (v w : TangentSpace I x),
      B (c • T) x v w = c * B T x v w)
    {P δ : ℝ} (hP : 0 < P) (hδ : δ ≤ 1)
    (hball : ∀ T : V, ν T ≤ P → gFibreOpBound (I := I) (M := M) g (B T) δ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ T : V, gFibreOpBound (I := I) (M := M) g (B T) (C * ν T)) ∧
      P / 4 ≤ 1 / (2 * C) := by
  let C : ℝ := 1 / P
  have hCpos : 0 < C := one_div_pos.mpr hP
  refine ⟨C, hCpos, ?_, ?_⟩
  · intro T
    by_cases hT : T = 0
    · subst T
      intro x v w
      have hB0 : B (0 : V) x v w = 0 := by
        have h := hB 0 (0 : V) x v w
        rw [zero_smul, zero_mul] at h
        simpa using h
      rw [hB0]
      simp only [abs_zero]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg hCpos.le (hν_nonneg 0)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    · have hnpos : 0 < ν T := hν_pos T hT
      let n : ℝ := ν T
      let T₀ : V := (P / n) • T
      have hT₀ : ν T₀ = P := by
        dsimp [T₀, n]
        rw [hν_smul, abs_of_pos (div_pos hP hnpos)]
        field_simp [hnpos.ne']
      have hb := hball T₀ (le_of_eq hT₀)
      have hback : (n / P) • T₀ = T := by
        dsimp [T₀]
        rw [smul_smul]
        have hscalar : n / P * (P / n) = 1 := by
          dsimp [n]
          field_simp [hP.ne', hnpos.ne']
        rw [hscalar, one_smul]
      have hcoeff : (n / P) * δ ≤ C * n := by
        have hnP : 0 ≤ n / P := (div_pos hnpos hP).le
        calc
          (n / P) * δ ≤ (n / P) * 1 :=
            mul_le_mul_of_nonneg_left hδ hnP
          _ = C * n := by
            dsimp [C, n]
            ring
      intro x v w
      have hsm : B T x v w = (n / P) * B T₀ x v w := by
        have h := hB (n / P) T₀ x v w
        rw [hback] at h
        exact h
      rw [hsm]
      have hb' := hb x v w
      have hc : 0 ≤ Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc
        |(n / P) * B T₀ x v w| = (n / P) * |B T₀ x v w| := by
          rw [abs_mul, abs_of_pos (div_pos hnpos hP)]
        _ ≤ (n / P) * (δ * Real.sqrt (g.inner x v v) *
              Real.sqrt (g.inner x w w)) :=
          mul_le_mul_of_nonneg_left hb' (div_pos hnpos hP).le
        _ = ((n / P) * δ) * Real.sqrt (g.inner x v v) *
              Real.sqrt (g.inner x w w) := by ring
        _ ≤ (C * n) * Real.sqrt (g.inner x v v) *
              Real.sqrt (g.inner x w w) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
          · exact Real.sqrt_nonneg _
  · dsimp [C]
    field_simp [hP.ne']
    linarith

end DifferentialGeometry.Analysis

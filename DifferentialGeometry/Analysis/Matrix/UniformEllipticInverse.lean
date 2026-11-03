module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

open Matrix WithLp
open scoped RealInnerProductSpace

theorem posDef_of_uniformlyElliptic {κ ι E : Type*} [Fintype ι] [DecidableEq ι]
    {A : κ → E → Matrix ι ι ℝ} {lambdaMin : ℝ} (hMin : 0 < lambdaMin)
    (hHerm : ∀ k x, (A k x).IsHermitian)
    (hEll : ∀ k x (v : EuclideanSpace ℝ ι),
      lambdaMin * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (A k x) v)) :
    ∀ k x, (A k x).PosDef := by
  intro k x
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hHerm k x) ?_
  intro ξ hξ
  let v : EuclideanSpace ℝ ι := toLp 2 ξ
  have hvne : v ≠ 0 := by
    intro hv
    apply hξ
    have := congrArg ofLp hv
    simpa [v] using this
  have hnormpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hle := hEll k x v
  have hinner : 0 < inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (A k x) v) := by
    nlinarith [hMin, sq_pos_of_pos hnormpos]
  simpa [v, Matrix.inner_toEuclideanCLM, PiLp.inner_apply, dotProduct, star_trivial, mul_comm] using hinner

theorem abs_entry_inv_le_of_uniformlyElliptic {κ ι E : Type*} [Fintype ι] [DecidableEq ι]
    {A : κ → E → Matrix ι ι ℝ} {lambdaMin lambdaMax : ℝ} (hMin : 0 < lambdaMin)
    (hEll : ∀ k x (v : EuclideanSpace ℝ ι),
      lambdaMin * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (A k x) v) ∧
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (A k x) v) ≤ lambdaMax * ‖v‖ ^ 2) :
    ∀ k x i j, |(A k x)⁻¹ i j| ≤ 1 / lambdaMin := by
  intro k x i j
  let M := A k x
  have hinj : Function.Injective M.mulVec := by
    intro u v huv
    have hzero : M.mulVec (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have h := (hEll k x (toLp 2 (u - v))).1
    have hinner0 : inner ℝ (toLp 2 (u - v))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) M (toLp 2 (u - v))) = 0 := by
      rw [Matrix.inner_toEuclideanCLM]
      simp [hzero]
    rw [hinner0] at h
    have hnorm : ‖toLp 2 (u - v)‖ = 0 := by
      rcases eq_or_lt_of_le (norm_nonneg (toLp 2 (u - v))) with hzero | hpos
      · exact hzero.symm
      · have hposprod : 0 < lambdaMin * ‖toLp 2 (u - v)‖ ^ 2 :=
          mul_pos hMin (sq_pos_of_pos hpos)
        nlinarith
    have hvec : toLp 2 (u - v) = 0 := norm_eq_zero.mp hnorm
    have hsub : u - v = 0 := by
      have := congrArg ofLp hvec
      simpa using this
    exact sub_eq_zero.mp hsub
  have hunit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hinj
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  let b : ι → ℝ := M⁻¹.mulVec (ofLp e)
  have hMb : M.mulVec b = ofLp e := by
    dsimp [b]
    have hmult : M * M⁻¹ = 1 := by
      rw [← hunit.unit_spec, ← Matrix.coe_units_inv]
      exact Units.mul_inv _
    rw [Matrix.mulVec_mulVec, hmult, Matrix.one_mulVec]
  have hbE : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) M (toLp 2 b) = e := by
    rw [Matrix.toEuclideanCLM_toLp, hMb]
  have hle := (hEll k x (toLp 2 b)).1
  rw [hbE] at hle
  have hupper : inner ℝ (toLp 2 b) e ≤ ‖toLp 2 b‖ := by
    have h := real_inner_le_norm (toLp 2 b) e
    simpa [e] using h
  have hnorm_le : ‖toLp 2 b‖ ≤ 1 / lambdaMin := by
    have hsq : lambdaMin * ‖toLp 2 b‖ ^ 2 ≤ ‖toLp 2 b‖ := hle.trans hupper
    have hnnon : 0 ≤ ‖toLp 2 b‖ := norm_nonneg _
    rcases eq_or_lt_of_le hnnon with hzero | hpos
    · rw [← hzero]
      positivity
    · have hdiv : lambdaMin * ‖toLp 2 b‖ ≤ 1 := by
        apply le_of_mul_le_mul_right _ hpos
        calc
          lambdaMin * ‖toLp 2 b‖ * ‖toLp 2 b‖ =
              lambdaMin * ‖toLp 2 b‖ ^ 2 := by ring
          _ ≤ ‖toLp 2 b‖ := hsq
          _ = 1 * ‖toLp 2 b‖ := by ring
      exact (le_div_iff₀ hMin).mpr (by simpa [mul_comm] using hdiv)
  have hb_i : b i = M⁻¹ i j := by
    simp [b, e, EuclideanSpace.single]
  have hentry' : M⁻¹ i j = inner ℝ (toLp 2 b) (toLp 2 (Pi.single i 1)) := by
    rw [← hb_i, PiLp.inner_apply]
    simp [b, e, EuclideanSpace.single, Pi.single_apply]
  have hentry : M⁻¹ i j = inner ℝ (toLp 2 b) (EuclideanSpace.single i 1) := by
    simpa [EuclideanSpace.single] using hentry'
  have habs : |M⁻¹ i j| ≤ ‖toLp 2 b‖ := by
    rw [hentry]
    have h := abs_real_inner_le_norm (toLp 2 b) (EuclideanSpace.single i 1)
    simpa [EuclideanSpace.single] using h
  exact habs.trans hnorm_le

theorem exists_entry_norm_inv_le_of_uniformlyElliptic {κ ι E : Type*} [Fintype ι] [DecidableEq ι]
    {A : κ → E → Matrix ι ι ℝ} {lambdaMin lambdaMax : ℝ} (hMin : 0 < lambdaMin)
    (hEll : ∀ k x (v : EuclideanSpace ℝ ι),
      lambdaMin * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (A k x) v) ∧
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (A k x) v) ≤ lambdaMax * ‖v‖ ^ 2) :
    ∃ M, 0 ≤ M ∧ ∀ k x i j, |(A k x)⁻¹ i j| ≤ M := by
  refine ⟨1 / lambdaMin, ?_, ?_⟩
  · positivity
  · exact abs_entry_inv_le_of_uniformlyElliptic hMin hEll

end DifferentialGeometry.Analysis

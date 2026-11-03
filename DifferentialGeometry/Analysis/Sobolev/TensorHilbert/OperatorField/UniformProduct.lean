module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem operatorFieldApply_tame
    (g : SmoothRiemannianMetric I M) (b c n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g b c) (A : ℝ),
        0 ≤ A →
        (∀ i, i ≤ n → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
            ((iteratedCovGrad (I := I) g b c i Φ).toSection x) ≤ A ^ 2) →
        ∀ W : SmoothCcTensor g 0 b,
          ‖ccTensorToHs (I := I) (M := M) g c (n : ℝ)
              (operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ≤
            C * A * ‖ccTensorToHs (I := I) (M := M) g b (n : ℝ) W‖ := by
  classical
  obtain ⟨C0, hC0, hC0bound⟩ :=
    DifferentialGeometry.Analysis.Spectral.app_hs_const
      (I := I) (M := M) g b c n
  let C : ℝ := C0 * Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hC : 0 ≤ C :=
    mul_nonneg hC0 (Real.sqrt_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro Φ A hA hPhi W
  let B : ℕ → ℝ := fun _ => A ^ 2
  have hB_nn : ∀ i, i ≤ n → 0 ≤ B i := fun _ _ => sq_nonneg A
  have hB : ∀ i, i ≤ n → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
        ((iteratedCovGrad (I := I) g b c i Φ).toSection x) ≤ B i := by
    intro i hi x
    exact hPhi i hi x
  have hbound := hC0bound Φ B hB_nn hB W
  have hsum :
      (∑ i ∈ Finset.range (n + 1), B i) =
        ((n + 1 : ℕ) : ℝ) * A ^ 2 := by
    simp only [B, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsqrt :
      Real.sqrt (((n + 1 : ℕ) : ℝ) * A ^ 2) =
        Real.sqrt ((n + 1 : ℕ) : ℝ) * A := by
    rw [Real.sqrt_mul (Nat.cast_nonneg (n + 1)), Real.sqrt_sq hA]
  calc
    ‖ccTensorToHs (I := I) (M := M) g c (n : ℝ)
        (operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ≤
        C0 * Real.sqrt (∑ i ∈ Finset.range (n + 1), B i) *
          ‖ccTensorToHs (I := I) (M := M) g b (n : ℝ) W‖ := hbound
    _ = C * A * ‖ccTensorToHs (I := I) (M := M) g b (n : ℝ) W‖ := by
      rw [hsum, hsqrt]
      dsimp only [C]
      ring

end DifferentialGeometry.Analysis.Sobolev

end

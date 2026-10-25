import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge
import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
import DifferentialGeometry.Geometry.Metric.Trace
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.CurvatureDerivativeBounds

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance curvatureJetShiC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
private local instance curvatureJetShiC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem exists_movingShiBoundOn_constant_of_curvature_derivative_bounds
    (N : ℕ) (C : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (gSeq : ℕ → ℝ → SmoothRiemannianMetric I M)
      (U : Set M) (a b : ℝ),
      (∀ r ≤ N, ∀ i, ∀ t ∈ Icc a b, ∀ x ∈ U,
        curvDerivNorm (I := I) r (gSeq i t) x ≤ C r) →
      MovingShiBoundOn (I := I) U a b gSeq N K := by
  let A : ℕ → ℝ := fun r => Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + r) + 2)) *
    max (C r) 0
  have hA (r : ℕ) : 0 ≤ A r := mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
  refine ⟨∑ r ∈ Finset.range (N + 1), A r, Finset.sum_nonneg (fun r _ => hA r), ?_⟩
  intro gSeq U a b hcurv r hr i t ht x hx
  have hbase := sqrt_normSq0S_ricCovTower_le_curvDerivNorm (I := I) (gSeq i t) r x
  have hbound : curvDerivNorm (I := I) r (gSeq i t) x ≤ C r := hcurv r hr i t ht x hx
  calc
    Real.sqrt (Tensor0SBundle.normSq0S (I := I) (gSeq i t) x (2 + r)
        (ricCovTower (I := I) (gSeq i t) (gSeq i t) r x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + r) + 2)) *
        curvDerivNorm (I := I) r (gSeq i t) x := hbase
    _ ≤ A r := mul_le_mul_of_nonneg_left
      (hbound.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (N + 1), A j := Finset.single_le_sum (fun j _ => hA j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

end DifferentialGeometry.RicciFlow

end

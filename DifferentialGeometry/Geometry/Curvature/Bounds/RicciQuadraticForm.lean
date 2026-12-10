module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Metric.TensorInner.BilinearFormBounds

public section

set_option autoImplicit false

noncomputable section

open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped BigOperators _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

private theorem sqrt_normSq0S_metricRicciAt_le
    (g : SmoothRiemannianMetric I M) (x : M) :
    Real.sqrt (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  let n := Module.finrank ℝ (TangentSpace I x)
  let B := Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x))
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hcomp : ∀ i j : Fin n,
      |metricRicciAt (I := I) g x (vec2 (I := I) (basis i) (basis j))| ≤
        (n : ℝ) * B := by
    intro i j
    simpa only [n, B, Fintype.card_fin] using
      metricRicciComp_le (I := I) g basis hON i j
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h i j
  have hnorm : normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) =
      ∑ i : Fin n, ∑ j : Fin n,
        (metricRicciAt (I := I) g x (vec2 (I := I) (basis i) (basis j))) ^ 2 := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x 2 basis hinv]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.sum_fin_two_fun]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (TensorField.Coordinates.component0S (I := I) basis (metricRicciAt (I := I) g x)
      (slots2 i j)) ^ 2 =
        (metricRicciAt (I := I) g x (vec2 (I := I) (basis i) (basis j))) ^ 2
    have h := ricciCompAt_apply (I := I) basis
      (metricRicciAt (I := I) g x) i j
    simpa only [ricciCompAt] using congrArg (fun z : ℝ => z ^ 2) h
  have hsum := DifferentialGeometry.Geometry.Metric.TensorInner.sum_sq_le_card_mul_sq
    (ι := Fin n × Fin n)
    (f := fun p : Fin n × Fin n =>
      metricRicciAt (I := I) g x (vec2 (I := I) (basis p.1) (basis p.2)))
    (δ := (n : ℝ) * B) (mul_nonneg (Nat.cast_nonneg n) hB0)
    (fun p => hcomp p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at hsum
  have hnorm_le : normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) ≤
      ((n : ℝ) ^ 2 * B) ^ 2 := by
    rw [hnorm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          (metricRicciAt (I := I) g x
            (vec2 (I := I) (basis i) (basis j))) ^ 2)
          ≤ ((n : ℝ) * (n : ℝ)) * ((n : ℝ) * B) ^ 2 := by
            simpa only [Nat.cast_mul] using hsum
      _ = ((n : ℝ) ^ 2 * B) ^ 2 := by ring
  calc
    Real.sqrt (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x))
        ≤ Real.sqrt (((n : ℝ) ^ 2 * B) ^ 2) := Real.sqrt_le_sqrt hnorm_le
    _ = (n : ℝ) ^ 2 * B :=
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) hB0)
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) := by
      rfl

theorem abs_ricciTensor_le_finrank_sq_mul_sqrt_normSq
    (g : SmoothRiemannianMetric I M) {x : M} (v w : TangentSpace I x) :
    |metricRicciAt (I := I) g x (vec2 (I := I) v w)| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) *
          Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
  have hnorm := sqrt_normSq0S_metricRicciAt_le (I := I) g x
  have heval := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq_mul_prod (I := I) g x 2
    (metricRicciAt (I := I) g x) (vec2 (I := I) v w)
  have hprod : (∏ a : Fin 2,
      Real.sqrt (g.inner x ((vec2 (I := I) v w) a) ((vec2 (I := I) v w) a))) =
      Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
    rw [Fin.prod_univ_two]
    simp [vec2]
  rw [hprod] at heval
  calc
    |metricRicciAt (I := I) g x (vec2 (I := I) v w)|
        ≤ Real.sqrt (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x)) *
            (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := heval
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x))) *
            (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
          exact mul_le_mul_of_nonneg_right hnorm
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) *
            Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by ring

end DifferentialGeometry.Geometry.Curvature

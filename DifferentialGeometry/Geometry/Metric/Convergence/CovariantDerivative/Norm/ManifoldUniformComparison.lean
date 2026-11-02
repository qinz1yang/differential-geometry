import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.GoodFrame
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.IntrinsicComparison
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Recurrence
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Recurrence
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison

set_option autoImplicit false

noncomputable section
open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.CheegerGromovCompactness

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem exists_manifold_uniform_iterated_covariant_derivative_norm_comparison
    (q₂ p : ℕ) {C B : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] (u : Set M), IsOpen u →
      ∀ (g gRef : SmoothRiemannianMetric I M),
      (∀ x ∈ u, ∀ v : TangentSpace I x,
        C⁻¹ * gRef.inner x v v ≤ g.inner x v v ∧
          g.inner x v v ≤ C * gRef.inner x v v) →
      (∀ x ∈ u, ∀ j : ℕ, 1 ≤ j → j ≤ p →
        Real.sqrt (normSq0S g x (2 + j)
          (iterCov gRef 2 (metricTensorField g) j x)) ≤ B) →
      ∀ T : Tensor0SField (I := I) (M := M) ∞ q₂,
      ∀ x ∈ u, ∀ r : ℕ, 0 < r → r ≤ p →
        Real.sqrt (normSq0S g x (q₂ + r) (iterCov g q₂ T r x)) ≤
          Real.sqrt (C ^ (q₂ + r)) *
            (Real.sqrt (normSq0S gRef x (q₂ + r) (iterCov gRef q₂ T r x)) +
              Cc * ∑ k ∈ Finset.range r,
                Real.sqrt (normSq0S gRef x (q₂ + k) (iterCov gRef q₂ T k x))) := by
  obtain ⟨Cc, hCc, h⟩ :=
    exists_uniform_iterated_covariant_derivative_norm_comparison_of_metric_bound
      (I := I) q₂ p hC hB
  refine ⟨Cc, hCc, ?_⟩
  intro M _ _ _ _ u hu g gRef hequiv hgK T x hx r hr0 hrp
  have hdummy : ∀ j : ℕ, j ≤ p → 2 + j ≤ 2 + p := by
    intro j hjp
    omega
  exact h (M := M) u hu g gRef hequiv hgK T x hx r hr0 hrp

theorem metricDerivNorm_eq_sqrt_normSq_iterCov {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (A B R : SmoothRiemannianMetric I M) (q : ℕ) (x : M) :
    metricDerivNorm q A B R x =
      Real.sqrt (normSq0S R x (2 + q)
        (iterCov R 2 (metricTensorField A - metricTensorField B) q x)) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis R x
  exact metricDerivNorm_eq_iterCov A B R q b
    (metricInverseInBasis_identity_of_orthonormal R b hb)

theorem exists_manifold_uniform_metric_deriv_norm_reference_bound
    (p : ℕ) {C B : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] (u : Set M), IsOpen u →
      ∀ (gRef g : SmoothRiemannianMetric I M),
      (∀ x ∈ u, ∀ v : TangentSpace I x,
        C⁻¹ * gRef.inner x v v ≤ g.inner x v v ∧
          g.inner x v v ≤ C * gRef.inner x v v) →
      (∀ x ∈ u, ∀ j : ℕ, 1 ≤ j → j ≤ p →
        Real.sqrt (normSq0S g x (2 + j)
          (iterCov gRef 2 (metricTensorField g) j x)) ≤ B) →
      ∀ (A B : SmoothRiemannianMetric I M), ∀ r : ℕ, r ≤ p → ∀ x ∈ u,
        metricDerivNorm r A B g x ≤
          D * ∑ k ∈ Finset.range (p + 1), metricDerivNorm k A B gRef x := by
  classical
  obtain ⟨Cc, hCc, hcomp⟩ :=
    exists_manifold_uniform_iterated_covariant_derivative_norm_comparison.{u} (I := I)
      2 p hC hB
  let F := Real.sqrt (C ^ (2 + p))
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  refine ⟨F * (1 + Cc), mul_nonneg hF (by positivity), ?_⟩
  intro M _ _ _ _ u hu gRef g heq hb A B r hr x hx
  let S := ∑ k ∈ Finset.range (p + 1), metricDerivNorm k A B gRef x
  have hn (k : ℕ) : 0 ≤ metricDerivNorm k A B gRef x := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => hn k
  have hsingle : metricDerivNorm r A B gRef x ≤ S :=
    Finset.single_le_sum (fun k _ => hn k) (Finset.mem_range.mpr (by omega))
  have hsum : (∑ k ∈ Finset.range r, metricDerivNorm k A B gRef x) ≤ S := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro k _ _
      exact hn k
  have hfac : Real.sqrt (C ^ (2 + r)) ≤ F :=
    Real.sqrt_le_sqrt (pow_le_pow_right₀ hC (by omega))
  by_cases hr0 : r = 0
  · subst r
    have hzero := diffNorm_zero_change A B g gRef x hC (heq x hx)
    calc
      metricDerivNorm 0 A B g x ≤
          Real.sqrt (C ^ 2) * metricDerivNorm 0 A B gRef x := hzero
      _ ≤ F * S := mul_le_mul hfac hsingle (hn 0) hF
      _ ≤ (F * (1 + Cc)) * S := by nlinarith [mul_nonneg hF (mul_nonneg hCc hS)]
  · have hc := hcomp u hu g gRef heq hb (metricTensorField A - metricTensorField B)
      x hx r (Nat.pos_of_ne_zero hr0) hr
    simp_rw [← metricDerivNorm_eq_sqrt_normSq_iterCov] at hc
    calc
      metricDerivNorm r A B g x ≤ Real.sqrt (C ^ (2 + r)) *
          (metricDerivNorm r A B gRef x + Cc *
            ∑ k ∈ Finset.range r, metricDerivNorm k A B gRef x) := hc
      _ ≤ F * (S + Cc * S) := by
        exact mul_le_mul hfac
          (add_le_add hsingle (mul_le_mul_of_nonneg_left hsum hCc))
          (add_nonneg (hn r) (mul_nonneg hCc
            (Finset.sum_nonneg fun k _ => hn k))) hF
      _ = (F * (1 + Cc)) * S := by ring

end DifferentialGeometry.CheegerGromovCompactness

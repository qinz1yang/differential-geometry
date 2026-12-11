module

public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

private theorem ricciTensor_eq_sum_riemannOp_of_orthonormal
    (g k : SmoothRiemannianMetric I M) (x : M)
    (B : Fin (Module.finrank ℝ (TangentSpace I x)) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (v : TangentSpace I x) :
    ricciTensor k x v v =
      ∑ i, g.inner x (riemannOp (cov := leviCivitaConnection k) x (B i) v v) (B i) := by
  rw [ricciTensor_apply]
  rw [trace_eq_ortho_sum (I := I) g x (ricciEndo (I := I) k x v v) B hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ricciEndo_apply]

private theorem ricci_difference_le_two_jets
    (g h : SmoothRiemannianMetric I M) (x : M) {delta : ℝ}
    (heq : MetricUniformEquivalentOn (I := I) {x} g h 2)
    (hjet : ∀ a : ℕ, a ≤ 2 → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a h g g x ≤ delta)
    (v : TangentSpace I x) :
    |ricciTensor (I := I) h x v v - ricciTensor (I := I) g x v v| ≤
      (Module.finrank ℝ E : ℝ) * (48 * delta + 384 * delta ^ 2) * g.inner x v v := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis (I := I) g x
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have h1 : metricCovDerivNorm (I := I) 1 h g x ≤ delta := by
    rw [← DifferentialGeometry.Geometry.Metric.Convergence.Curvature.metricDerivNorm_succ_eq_metricCovDerivNorm g h x 0]
    exact hjet 1 (by norm_num)
  have h2 : metricCovDerivNorm (I := I) 2 h g x ≤ delta := by
    rw [← DifferentialGeometry.Geometry.Metric.Convergence.Curvature.metricDerivNorm_succ_eq_metricCovDerivNorm g h x 1]
    exact hjet 2 (by norm_num)
  have hv : 0 ≤ g.inner x v v :=
    DifferentialGeometry.metric_inner_self_nonneg g x v
  have hsplit : ricciTensor (I := I) h x v v - ricciTensor (I := I) g x v v =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        g.inner x
          (riemannOp (cov := leviCivitaConnection (I := I) h) x (b i) v v -
            riemannOp (cov := leviCivitaConnection (I := I) g) x (b i) v v) (b i) := by
    rw [ricciTensor_eq_sum_riemannOp_of_orthonormal g h x b hb v,
      ricciTensor_eq_sum_riemannOp_of_orthonormal g g x b hb v,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, sub_apply]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      |g.inner x
        (riemannOp (cov := leviCivitaConnection (I := I) h) x (b i) v v -
          riemannOp (cov := leviCivitaConnection (I := I) g) x (b i) v v) (b i)| ≤
        (48 * delta + 384 * delta ^ 2) * g.inner x v v := by
    have hbi : g.inner x (b i) (b i) = 1 := by simpa only [ite_true] using hb i i
    have hr := DifferentialGeometry.Geometry.Curvature.riemannOp_difference_le_metric_jets heq h1 h2 (b i) v v
    simp only [hbi, Real.sqrt_one, mul_one] at hr
    have hc := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt g x
      (riemannOp (cov := leviCivitaConnection (I := I) h) x (b i) v v -
        riemannOp (cov := leviCivitaConnection (I := I) g) x (b i) v v) (b i)
    rw [hbi, Real.sqrt_one, mul_one] at hc
    apply hc.trans
    calc
      _ ≤ (48 * delta + 384 * delta ^ 2) * Real.sqrt (g.inner x v v) *
          Real.sqrt (g.inner x v v) := hr
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hv]
  rw [hsplit]
  calc
    _ ≤ ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        |g.inner x
          (riemannOp (cov := leviCivitaConnection (I := I) h) x (b i) v v -
            riemannOp (cov := leviCivitaConnection (I := I) g) x (b i) v v)
          (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        (48 * delta + 384 * delta ^ 2) * g.inner x v v :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hdim, mul_assoc]

theorem abs_ricciTensor_sub_le_of_metric_jets
    (g h : SmoothRiemannianMetric I M) (x : M) {delta : ℝ}
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (hsmall : (Module.finrank ℝ E : ℝ) * delta ≤ 1 / 2)
    (hjet : ∀ a : ℕ, a ≤ 2 → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a h g g x ≤ delta)
    (v : TangentSpace I x) :
    |ricciTensor (I := I) h x v v - ricciTensor (I := I) g x v v| ≤
      (Module.finrank ℝ E : ℝ) * (432 * delta) * g.inner x v v := by
  have heq := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.metricUniformEquivalentOn_singleton_two_of_metricDerivNorm_le g h x hsmall (hjet 0 (by norm_num))
  have hb := ricci_difference_le_two_jets g h x heq hjet v
  have hd : delta ^ 2 ≤ delta := by nlinarith
  have hc : 48 * delta + 384 * delta ^ 2 ≤ 432 * delta := by linarith
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    (DifferentialGeometry.metric_inner_self_nonneg g x v))

end DifferentialGeometry.Geometry.Curvature

end

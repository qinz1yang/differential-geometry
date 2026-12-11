module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem bilinear_apply_bounds_of_tensor0SFiberNorm_sub_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {ε : ℝ}
    (herror : FiberMetric.tensor0SFiberNorm g x 2
      (((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap.comp
        (B - g.inner x)).uncurryLeft) ≤ ε)
    (v : TangentSpace I x) :
    (1 - ε) * g.inner x v v ≤ B v v ∧ B v v ≤ (1 + ε) * g.inner x v v := by
  let T : TensorField.Tensor0SSpace 2 I x :=
    ((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap.comp
      (B - g.inner x)).uncurryLeft
  have heval := Coordinates.abs_apply_le_sqrt_normSq_mul_prod g x 2 T (fun _ => v)
  have hnn := metric_inner_self_nonneg g x v
  have hprod : (∏ _a : Fin 2, Real.sqrt (g.inner x v v)) = g.inner x v v := by
    rw [Fin.prod_univ_two, Real.mul_self_sqrt hnn]
  change |B v v - g.inner x v v| ≤
    FiberMetric.tensor0SFiberNorm g x 2 T * ∏ _a : Fin 2, Real.sqrt (g.inner x v v) at heval
  rw [hprod] at heval
  have habs : |B v v - g.inner x v v| ≤ ε * g.inner x v v :=
    heval.trans (mul_le_mul_of_nonneg_right herror hnn)
  constructor <;> nlinarith [(abs_le.mp habs).1, (abs_le.mp habs).2]

theorem neg_two_mul_inner0S_le (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A B : TensorField.Tensor0SSpace s I x) {ε : Real} (hε : 0 < ε) :
    -(2 * FiberMetric.inner0S (I := I) g x s A B) ≤
      ε * FiberMetric.normSq0S (I := I) g x s A + ε⁻¹ * FiberMetric.normSq0S (I := I) g x s B := by
  set p := Real.sqrt (FiberMetric.normSq0S (I := I) g x s A) with hp
  set q := Real.sqrt (FiberMetric.normSq0S (I := I) g x s B) with hq
  have hpnn : 0 ≤ p := Real.sqrt_nonneg _
  have hqnn : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = FiberMetric.normSq0S (I := I) g x s A :=
    Real.sq_sqrt (FiberMetric.normSq0S_nonneg (I := I) g x s A)
  have hq2 : q ^ 2 = FiberMetric.normSq0S (I := I) g x s B :=
    Real.sq_sqrt (FiberMetric.normSq0S_nonneg (I := I) g x s B)
  have hcs : -FiberMetric.inner0S (I := I) g x s A B ≤ p * q :=
    le_trans (neg_le_abs _) (FiberMetric.abs_inner0S_le (I := I) g x s A B)
  have hkey : 0 ≤ ε⁻¹ * (ε * p - q) ^ 2 := by positivity
  have hexp : ε * p ^ 2 + ε⁻¹ * q ^ 2 - 2 * (p * q) = ε⁻¹ * (ε * p - q) ^ 2 := by
    field_simp
    ring
  rw [← hp2, ← hq2]
  linarith [hcs, hkey, hexp]


theorem two_mul_inner0S_le (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A B : TensorField.Tensor0SSpace s I x) {ε : Real} (hε : 0 < ε) :
    2 * FiberMetric.inner0S (I := I) g x s A B ≤
      ε * FiberMetric.normSq0S (I := I) g x s A + ε⁻¹ * FiberMetric.normSq0S (I := I) g x s B := by
  set p := Real.sqrt (FiberMetric.normSq0S (I := I) g x s A) with hp
  set q := Real.sqrt (FiberMetric.normSq0S (I := I) g x s B) with hq
  have hpnn : 0 ≤ p := Real.sqrt_nonneg _
  have hqnn : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = FiberMetric.normSq0S (I := I) g x s A :=
    Real.sq_sqrt (FiberMetric.normSq0S_nonneg (I := I) g x s A)
  have hq2 : q ^ 2 = FiberMetric.normSq0S (I := I) g x s B :=
    Real.sq_sqrt (FiberMetric.normSq0S_nonneg (I := I) g x s B)
  have hcs : FiberMetric.inner0S (I := I) g x s A B ≤ p * q :=
    le_trans (le_abs_self _) (FiberMetric.abs_inner0S_le (I := I) g x s A B)
  have hkey : 0 ≤ ε⁻¹ * (ε * p - q) ^ 2 := by positivity
  have hexp : ε * p ^ 2 + ε⁻¹ * q ^ 2 - 2 * (p * q) = ε⁻¹ * (ε * p - q) ^ 2 := by
    field_simp
    ring
  rw [← hp2, ← hq2]
  linarith [hcs, hkey, hexp]


end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S

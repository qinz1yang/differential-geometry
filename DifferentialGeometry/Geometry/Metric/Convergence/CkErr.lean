module

public import DifferentialGeometry.Geometry.Metric.Pullback.Local.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

theorem abs_pullback_inner_sub_le_tensor0SFiberNorm_mul
    {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N]
    (h : SmoothRiemannianMetric I M) (g' : SmoothRiemannianMetric I' N) (c : ℝ) (f : M → N)
    (p : M) (V : TangentSpace I p) :
    |c * g'.inner (f p) (mfderiv I I' f p V) (mfderiv I I' f p V) - h.inner p V V| ≤
      tensor0SFiberNorm h p 2
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace I p) ℝ).symm.toContinuousLinearMap.comp
          (c • localPullInner g' f p - h.inner p)).uncurryLeft * h.inner p V V := by
  classical
  obtain ⟨basis, hON⟩ := TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) h p
  let T : TensorField.Tensor0SSpace 2 I p :=
    ((continuousMultilinearCurryFin1 ℝ (TangentSpace I p) ℝ).symm.toContinuousLinearMap.comp
      (c • localPullInner g' f p - h.inner p)).uncurryLeft
  have hb := TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S (I := I) (g := h) (x := p) (s := 2)
    basis hON T (fun _ : Fin 2 => V)
  have hval : T (fun _ : Fin 2 => V) =
      c * g'.inner (f p) (mfderiv I I' f p V) (mfderiv I I' f p V) - h.inner p V V := by
    refine (ContinuousLinearMap.uncurryLeft_apply _ _).trans ?_
    simp [localPullInner_apply, continuousMultilinearCurryFin1_symm_apply, Fin.tail]
  have hprod : ∏ a : Fin 2,
      Real.sqrt (h.inner p ((fun _ : Fin 2 => V) a) ((fun _ : Fin 2 => V) a)) =
      h.inner p V V := by
    rw [Fin.prod_univ_two]
    simp [Real.mul_self_sqrt (metric_inner_self_nonneg h p V)]
  rw [hval, hprod] at hb
  simpa [tensor0SFiberNorm, T] using hb

end DifferentialGeometry.Geometry.Metric

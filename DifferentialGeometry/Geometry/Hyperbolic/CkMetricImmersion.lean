module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Metric.Convergence.IntegrableVelocity
public import DifferentialGeometry.Topology.Order.Interval

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.TensorField
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem ckErr0_no_degenerate (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (q : H.Carrier)
    (hq : Geometry.Hyperbolic.ckErr H g' c f 0 q < 1) (v : TangentSpace (𝓡 3) q) (hv : v ≠ 0)
    (hle : c * g'.inner (f q) (mfderiv (𝓡 3) (𝓡 3) f q v) (mfderiv (𝓡 3) (𝓡 3) f q v) ≤ 0) :
    False := by
  have hpos : 0 < H.metric.inner q v v := H.metric.pos q v hv
  unfold Geometry.Hyperbolic.ckErr at hq
  have hCS := abs_tensor02_apply_le_norm_mul (E := EuclideanSpace ℝ (Fin 3))
    (I := 𝓡 3) (M := H.Carrier) H.metric
    (iteratedMetricCovariantDerivative H.metric 2
      (fun q : H.Carrier =>
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
          (c • localPullInner g' f q - H.metric.inner q)).uncurryLeft) 0 q) v
  have hval : (iteratedMetricCovariantDerivative H.metric 2
      (fun q : H.Carrier =>
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
          (c • localPullInner g' f q - H.metric.inner q)).uncurryLeft) 0 q) ![v, v] =
      c * g'.inner (f q) (mfderiv (𝓡 3) (𝓡 3) f q v) (mfderiv (𝓡 3) (𝓡 3) f q v) -
        H.metric.inner q v v := by
    have h0 : ∀ (L : TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
          L).uncurryLeft : Tensor0SSpace 2 (𝓡 3) q) ![v, v] = L v v := fun L => by
      rfl
    refine (h0 (c • localPullInner g' f q - H.metric.inner q)).trans ?_
    simp [localPullInner_apply]
  rw [hval] at hCS
  unfold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm at hq
  have habs : H.metric.inner q v v ≤
      |c * g'.inner (f q) (mfderiv (𝓡 3) (𝓡 3) f q v) (mfderiv (𝓡 3) (𝓡 3) f q v) -
        H.metric.inner q v v| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  nlinarith [mul_lt_mul_of_pos_right hq hpos]

theorem ckErr0_immersion (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (q : H.Carrier)
    (hq : Geometry.Hyperbolic.ckErr H g' c f 0 q < 1) :
    0 < c ∧ Function.Injective (mfderiv (𝓡 3) (𝓡 3) f q) := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
    refine ckErr0_no_degenerate H g' c f q hq v hv ?_
    have : 0 ≤ g'.inner (f q) (mfderiv (𝓡 3) (𝓡 3) f q v) (mfderiv (𝓡 3) (𝓡 3) f q v) := by
      by_cases hz : mfderiv (𝓡 3) (𝓡 3) f q v = 0
      · simp [hz]
      · exact (g'.pos _ _ hz).le
    nlinarith [not_lt.mp hc]
  · intro v w hvw
    by_contra hne
    refine ckErr0_no_degenerate H g' c f q hq (v - w) (sub_ne_zero.mpr hne) ?_
    rw [map_sub, hvw, sub_self]
    simp

end DifferentialGeometry.Geometry.Hyperbolic

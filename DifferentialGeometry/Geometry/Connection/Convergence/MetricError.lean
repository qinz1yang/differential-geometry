module

public import DifferentialGeometry.Geometry.Connection.Convergence.DifferenceDerivativeBound
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.FiniteJetCongruence
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricCovariantDerivative_eq_covStep [T2Space M] (h : SmoothRiemannianMetric I M)
    (s : ℕ)
    (A : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) :
    metricCovariantDerivative h s (fun y => A y) x = covStep h s A x := by
  classical
  apply tensor0SSpace_ext (I := I) (s + 1) x
  intro slots
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (slots 0)
  choose V hV using fun a : Fin s => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (slots a.succ)
  have hslots : slots = Fin.cons (X x) (fun a : Fin s => V a x) := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact hX.symm
    · exact (hV b).symm
  rw [hslots]
  have hA : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) 1
      (fun y => (⟨y, A y⟩ : TotalSpace (Tensor0SModel s ℝ E)
        (fun z => Tensor0SSpace s I z))) x :=
    (A.contMDiff x).of_le (by simp)
  have hVs : ∀ a, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x :=
    fun a => ((V a).contMDiff x).of_le (by simp)
  rw [metricCovariantDerivative_apply_of_contMDiffAt h s (fun y => A y) X (fun a => V a) x hA hVs,
    covStep_eval_smooth_slots h s A X V x]

omit [CompleteSpace E] in
theorem metricErrorTensor_eq (h ĝ : SmoothRiemannianMetric I M) :
    (fun p : M => ((continuousMultilinearCurryFin1 ℝ (TangentSpace I p) ℝ).symm
      |>.toContinuousLinearMap.comp (ĝ.inner p - h.inner p)).uncurryLeft) =
      fun p : M => (MetricCompatibility.Tensor.metricTensorField ĝ - MetricCompatibility.Tensor.metricTensorField h) p := by
  funext p
  apply tensor0SSpace_ext (I := I) 2 p
  intro v
  change (ĝ.inner p - h.inner p) (v 0) (v 1) = _
  rw [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply, MetricCompatibility.Tensor.metricTensorField_apply,
    MetricCompatibility.Tensor.metricTensorField_apply]
  rfl

theorem metricCovariantDerivative_metricError_eq [T2Space M]
    (h ĝ : SmoothRiemannianMetric I M) (x : M) :
    metricCovariantDerivative h 2 (fun p : M =>
      ((continuousMultilinearCurryFin1 ℝ (TangentSpace I p) ℝ).symm.toContinuousLinearMap
        |>.comp (ĝ.inner p - h.inner p)).uncurryLeft) x = metricCovDeriv ĝ h 1 x := by
  rw [DifferentialGeometry.Geometry.Connection.metricErrorTensor_eq,
    DifferentialGeometry.Geometry.Connection.metricCovariantDerivative_eq_covStep, covStep_sub]
  have hz : covStep h 2 (MetricCompatibility.Tensor.metricTensorField h) = 0 := iterCov_metric_zero h 0
  rw [hz, sub_zero]
  rfl

theorem connection_difference_le_of_metric_error [T2Space M]
    (h ĝ : SmoothRiemannianMetric I M) (x : M) {acc : ℝ} (hacc : acc ≤ 1 / 2)
    (h0 : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm h x (2 + 0) (iteratedMetricCovariantDerivative h 2 (fun p : M =>
      ((continuousMultilinearCurryFin1 ℝ (TangentSpace I p) ℝ).symm.toContinuousLinearMap
        |>.comp (ĝ.inner p - h.inner p)).uncurryLeft) 0 x) < acc)
    (h1 : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm h x (2 + 1) (iteratedMetricCovariantDerivative h 2 (fun p : M =>
      ((continuousMultilinearCurryFin1 ℝ (TangentSpace I p) ℝ).symm.toContinuousLinearMap
        |>.comp (ĝ.inner p - h.inner p)).uncurryLeft) 1 x) < acc)
    (u w : TangentSpace I x) :
    Real.sqrt (h.inner x (CovariantDerivative.difference (metricCov ĝ) (metricCov h) x u w)
        (CovariantDerivative.difference (metricCov ĝ) (metricCov h) x u w)) ≤
      3 / 2 * (1 + 2 * acc) ^ 3 * acc * Real.sqrt (h.inner x u u) *
        Real.sqrt (h.inner x w w) := by
  have hacc0 : 0 < acc := lt_of_le_of_lt (Real.sqrt_nonneg _) h0
  have hk0 : ∀ v : TangentSpace I x, |ĝ.inner x v v - h.inner x v v| ≤ acc * h.inner x v v := by
    intro v
    have hb := _root_.DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_of_tensor0SFiberNorm_lt
      h x (ĝ.inner x - h.inner x) acc h0 v v
    rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at hb
    exact hb
  have hEq : Bounds.MetricUniformEquivalentOn (I := I) {x} h ĝ (1 + 2 * acc) := by
    refine ⟨by linarith, fun y hy v => ?_⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have ha := metric_inner_self_nonneg h y v
    obtain ⟨hl, hr⟩ := abs_le.mp (hk0 v)
    have hpos : 0 < 1 + 2 * acc := by linarith
    refine ⟨?_, by nlinarith⟩
    rw [inv_mul_le_iff₀ hpos]
    nlinarith
  have hJ : Bounds.MetricCovDerivOrderBoundOn (I := I) {x} 1 ĝ h acc := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have h1' := h1
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm h y 3 (metricCovariantDerivative h 2 (fun p : M =>
      ((continuousMultilinearCurryFin1 ℝ (TangentSpace I p) ℝ).symm.toContinuousLinearMap
        |>.comp (ĝ.inner p - h.inner p)).uncurryLeft) y) < acc at h1'
    rw [DifferentialGeometry.Geometry.Connection.metricCovariantDerivative_metricError_eq] at h1'
    exact h1'.le
  refine (Convergence.connectionDifference_gJet_le hEq hJ (Set.mem_singleton x) w u).trans_eq ?_
  ring

end DifferentialGeometry.Geometry.Connection

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation


open scoped Manifold ContDiff _root_.Topology BigOperators ENNReal
open _root_.Bundle Manifold
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

section ReflData

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem tensor02CovDeriv_metric_eq_zero {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [T2Space M']
    (g : SmoothRiemannianMetric I M') (a : ℕ) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDeriv (I := I) (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g) g (a + 1) = 0 := by
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.covDerivOfField_eq_iterCov, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_metric_zero,
    Tensor0SField.domDomCongr_zero]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem partial_diffeomorph_metric_approximation_bounds_refl
    {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [T2Space M']
    (K : Set M') (g : SmoothRiemannianMetric I M') (p : ℕ) :
    Nonempty (PartialDiffeomorphMetricApproximationBounds (I := I) K 0 0 p
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) M') g g) := by
  classical
  have hcoe : ∀ x : M', (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) M' : M' → M') x = x := fun _ => rfl
  have hmfd : ∀ x : M', mfderiv I I (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) M' : M' → M') x
      = ContinuousLinearMap.id ℝ (TangentSpace I x) := fun x => mfderiv_id
  have hsymmcoe : ∀ x : M', ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) M').symm : M' → M') x = x :=
    fun _ => rfl
  have hsymmmfd : ∀ x : M', mfderiv I I ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) M').symm : M' → M') x
      = ContinuousLinearMap.id ℝ (TangentSpace I x) := fun x => mfderiv_id
  have hnz : ∀ (s : ℕ) (y : M'),
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s
        (0 : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M') s y)) =
          0 := by
    intro s y
    have hz : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s
        (0 : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M') s y) 0 =
          0 := by
      change (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g y s).flat 0 0 = 0
      rw [(DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g y s).flat.map_zero]
      exact LinearMap.zero_apply _
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner, hz, Real.sqrt_zero]
  have mkPre : ∀ (K' : Set M') (Φcoe : M' → M')
      (hΦ : ∀ x, Φcoe x = x) (hΦd : ∀ x, mfderiv I I Φcoe x
        = ContinuousLinearMap.id ℝ (TangentSpace I x))
      (hsm : ContMDiffOn I I (∞ : WithTop ℕ∞) Φcoe K'),
      MapMetricApproximationBoundsOn (I := I) K' 0 0 p Φcoe g g := by
    intro K' Φcoe hΦ hΦd hsm
    refine
      { c0_nonneg := le_rfl
        cov_nonneg := le_rfl
        smoothOn := hsm
        pullback := Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g
        pullback_apply := ?_
        c0_small := ?_
        cov_small := ?_ }
    · intro x _ v
      rw [Connection.MetricCompatibility.Tensor.metricTensorField_apply, hΦ x, hΦd x]
      simp only [ContinuousLinearMap.id_apply]
    · intro x _
      change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
        (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x
          - Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x)) ≤ 0
      have hs : (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x
          - Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x)
          = (0 : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M') 2 x) :=
        sub_self _
      rw [hs, hnz]
    · intro a ha1 _ x _
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (a' + 1 + 2)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDeriv (I := I) (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g) g (a' + 1) x))
        ≤ 0
      rw [tensor02CovDeriv_metric_eq_zero]
      change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (a' + 1 + 2)
        (0 : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M')
          (a' + 1 + 2) x)) ≤ 0
      rw [hnz]
  refine ⟨{
    source_sub := fun x _ => Set.mem_univ x
    forward := mkPre K (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) M' : M' → M') hcoe hmfd
      (contMDiffOn_id (I := I))
    reverse := mkPre ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) M' : M' → M') '' K)
      ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) M').symm : M' → M') hsymmcoe hsymmmfd
      (contMDiffOn_id (I := I)) }⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem partial_diffeomorph_metric_approximation_refl
    {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [T2Space M']
    (K : Set M') (g : SmoothRiemannianMetric I M') (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (p : ℕ) :
    Nonempty (PartialDiffeomorphMetricApproximation (I := I) K ε p
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := I) M') g g) := by
  obtain ⟨D⟩ := partial_diffeomorph_metric_approximation_bounds_refl (I := I) K g p
  exact ⟨D.toMetricApproximation hε hε1 hε.le hε.le⟩

end ReflData


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation

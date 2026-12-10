module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm


open scoped Manifold ContDiff _root_.Topology BigOperators
open DifferentialGeometry.Geometry.Metric.TensorInner.Estimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M]

def acEquiv : (m : ℕ) → Fin (2 + m) ≃ Fin (m + 2)
  | 0 => Equiv.refl _
  | (m + 1) => Connection.TensorNabla.Naturality.frontExtendEquiv (acEquiv m)

omit [Module.Finite ℝ E] [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem metricCovDerivStep_eq_covStep
    [FiniteDimensional Real E]
    (gRef : SmoothRiemannianMetric I M) (a : ℕ)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 2)) :
    Convergence.CovariantDerivative.metricCovDerivStep (I := I) gRef a A = Convergence.CovariantDerivative.covStep (I := I) gRef (a + 2) A := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [Convergence.CovariantDerivative.metricCovDerivStep_apply, Convergence.CovariantDerivative.covStep_apply]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem covDerivOfField_eq_iterCov
    [FiniteDimensional Real E]
    (gRef : SmoothRiemannianMetric I M)
    (A0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) (m : ℕ) :
    Convergence.CovariantDerivative.covDerivOfField (I := I) gRef A0 m =
      TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (acEquiv m)
        (Convergence.CovariantDerivative.iterCov (I := I) gRef 2 A0 m) := by
  induction m with
  | zero =>
      simp only [acEquiv]
      rfl
  | succ m ih =>
      rw [Convergence.CovariantDerivative.covDerivOfField_succ, ih, metricCovDerivStep_eq_covStep, covStep_domDomCongr,
        ← Convergence.CovariantDerivative.iterCov_succ]
      rfl

omit [Module.Finite ℝ E] [IsManifold I 1 M] in
omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem metricCovDerivNorm_eq_iterCov
    [FiniteDimensional Real E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (h gRef : SmoothRiemannianMetric I M) (N : ℕ) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) gRef x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))) :
    Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N h gRef x =
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
        (Convergence.CovariantDerivative.iterCov (I := I) gRef 2 (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) h) N x)) := by
  unfold Convergence.CovariantDerivative.Bounds.metricCovDerivNorm
  rw [Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField, covDerivOfField_eq_iterCov]
  rw [TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply]
  rw [normSq0S_domDomCongr (I := I) gRef x basis hinv (acEquiv N)
      (Convergence.CovariantDerivative.iterCov (I := I) gRef 2 (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) h) N x)]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem metricDerivNorm_eq_iterCov
    [FiniteDimensional Real E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (gk gInf gRef : SmoothRiemannianMetric I M) (N : ℕ) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) gRef x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))) :
    metricDerivNorm (I := I) N gk gInf gRef x =
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
        (Convergence.CovariantDerivative.iterCov (I := I) gRef 2
          (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) gk
            - Connection.MetricCompatibility.Tensor.metricTensorField (I := I) gInf) N x)) := by
  unfold metricDerivNorm metricDiffCovDerivAt
  have hsub : Convergence.CovariantDerivative.metricCovDeriv (I := I) gk gRef N x - Convergence.CovariantDerivative.metricCovDeriv (I := I) gInf gRef N x
      = Convergence.CovariantDerivative.covDerivOfField (I := I) gRef
          (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) gk
            - Connection.MetricCompatibility.Tensor.metricTensorField (I := I) gInf) N x := by
    rw [Convergence.CovariantDerivative.covDerivOfField_sub, Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField (I := I) gk gRef N,
      Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField (I := I) gInf gRef N]
    rfl
  rw [hsub, covDerivOfField_eq_iterCov]
  rw [TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply]
  rw [normSq0S_domDomCongr (I := I) gRef x basis hinv (acEquiv N)
      (Convergence.CovariantDerivative.iterCov (I := I) gRef 2
        (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) gk
          - Connection.MetricCompatibility.Tensor.metricTensorField (I := I) gInf) N x)]

omit [Module.Finite ℝ E] [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem diffNorm_zero_change
    [FiniteDimensional Real E]
    (A B gNorm gBase : SmoothRiemannianMetric I M) (x : M) {C : Real}
    (hC : 1 ≤ C)
    (hequiv : ∀ v : TangentSpace I x,
      C⁻¹ * gBase.inner x v v ≤ gNorm.inner x v v ∧
        gNorm.inner x v v ≤ C * gBase.inner x v v) :
    metricDerivNorm (I := I) 0 A B gNorm x ≤
      Real.sqrt (C ^ 2) * metricDerivNorm (I := I) 0 A B gBase x := by
  unfold metricDerivNorm metricDiffCovDerivAt
  change Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gNorm x 2
      (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) A x -
        Connection.MetricCompatibility.Tensor.metricTensorField (I := I) B x)) ≤
    Real.sqrt (C ^ 2) *
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gBase x 2
        (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) A x -
          Connection.MetricCompatibility.Tensor.metricTensorField (I := I) B x))
  exact TensorInner.Tensor0S.Coordinates.sqrt_normSq0S_le_of_metric_equiv
    (I := I) gBase gNorm x 2 hC hequiv _

omit [Module.Finite ℝ E] [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem metricDerivNorm_self
    [FiniteDimensional Real E]
    (a : Nat) (g gRef : SmoothRiemannianMetric I M) (x : M) :
    metricDerivNorm (I := I) a g g gRef x = 0 := by
  classical
  unfold metricDerivNorm
  have h0 : metricDiffCovDerivAt (I := I) a g g gRef x = 0 := sub_self _
  rw [h0]
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gRef x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) gRef x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i j
    simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' i j
  rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) gRef x (a + 2) basis hinv 0]
  simp

omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] in
theorem metricDerivNormSupOn_self
    (K : Set M) (p : ℕ) (g gRef : SmoothRiemannianMetric I M) :
    metricDerivNormSupOn (I := I) K p g g gRef = 0 := by
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le (fun r hr => ?_) le_rfl
    obtain ⟨a, _ha, x, _hx, rfl⟩ := hr
    exact le_of_eq (metricDerivNorm_self (I := I) a g gRef x)
  · exact Real.sSup_nonneg (fun r hr => by
      obtain ⟨a, _ha, x, _hx, rfl⟩ := hr
      rw [metricDerivNorm_self])

theorem covDerivOfField_apply_eq_iterCov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [IsManifold I 1 M]
    (gRef : SmoothRiemannianMetric I M)
    (A0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (m : ℕ) (x : M) (slots : Fin (m + 2) → TangentSpace I x) :
    Convergence.CovariantDerivative.covDerivOfField (I := I) gRef A0 m x slots
      = Convergence.CovariantDerivative.iterCov (I := I) gRef 2 A0 m x (slots ∘ ⇑(acEquiv m)) := by
  rw [covDerivOfField_eq_iterCov]
  rfl


end DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm

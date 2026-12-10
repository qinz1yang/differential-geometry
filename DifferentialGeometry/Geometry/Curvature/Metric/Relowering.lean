module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Pointwise
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Curvature.MetricPairing
public import DifferentialGeometry.Geometry.Connection.MetricTrace.Relowering
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Relowering
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.Relowering
public import DifferentialGeometry.Geometry.Operator.CovariantTensor

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra (reLower reLowerPair sharpFlat)
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannCurvature04At_eq_sum_metricRm04At
    (g₁ g₂ : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x)) (gInv : Idx → Idx → ℝ)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g₂ x basis gInv)
    (v : Fin 4 → TangentSpace I x) :
    CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂) x v =
      ∑ i, ∑ j, gInv i j * (metricRm04At (I := I) g₂ x
        (Function.update v (Fin.last 3) (basis i)) *
        g₁.inner x (basis j) (v (Fin.last 3))) := by
  classical
  let R := connectionRiemannCurvatureField (metricCov (I := I) g₂)
    (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (v 0)))
    (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (v 1)))
    (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (v 2))) x
  have hv : v = vec4 (I := I) (v 0) (v 1) (v 2) (v (Fin.last 3)) := by
    funext k
    fin_cases k <;> rfl
  have hleft : CovariantDerivative.riemannCurvature04At (I := I) g₁
      (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x v =
      g₁.inner x (v (Fin.last 3)) R := by
    conv_lhs => rw [hv]
    exact CovariantDerivative.riemannCurvature04At_apply_const g₁
      (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) _ _ _ _
  have hright (i : Idx) : metricRm04At (I := I) g₂ x
      (Function.update v (Fin.last 3) (basis i)) = g₂.inner x (basis i) R := by
    have hu : Function.update v (Fin.last 3) (basis i) =
        vec4 (I := I) (v 0) (v 1) (v 2) (basis i) := by
      funext k
      fin_cases k <;> simp [vec4, Function.update]
    rw [hu]
    exact CovariantDerivative.riemannCurvature04At_apply_const g₂
      (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) _ _ _ _
  rw [hleft]
  simp_rw [hright]
  calc
    g₁.inner x (v (Fin.last 3)) R = g₁.inner x R (v (Fin.last 3)) :=
      g₁.symm x _ _
    _ = g₁.inner x (∑ j, basis.repr R j • basis j) (v (Fin.last 3)) := by
      rw [basis.sum_repr]
    _ = ∑ j, basis.repr R j * g₁.inner x (basis j) (v (Fin.last 3)) := by
      rw [map_sum, sum_apply]
      simp only [map_smul, smul_apply, smul_eq_mul]
    _ = ∑ j, ∑ i, gInv j i * g₂.inner x R (basis i) *
        g₁.inner x (basis j) (v (Fin.last 3)) := by
      simp_rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.basis_repr_eq_sum_inv_inner (I := I) g₂ x basis gInv hinv R,
        Finset.sum_mul]
    _ = ∑ i, ∑ j, gInv i j * (g₂.inner x (basis i) R *
        g₁.inner x (basis j) (v (Fin.last 3))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis.symmetric (I := I) g₂ x basis gInv hinv j i,
        g₂.symm x R (basis i), mul_assoc]


section MovedLowering

variable [T2Space M] [I.Boundaryless]

theorem lowerTri_riemannOp_self_eq_metricRm04At (g : SmoothRiemannianMetric I M) (x : M) :
    TensorField.lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x)
        (riemannOp (metricCov (I := I) g) x) =
      metricRm04At (I := I) g x := by
  refine TensorField.tensor0SSpace_ext (𝕜 := Real) 4 x fun v => ?_
  change TensorField.Tensor0SSpace.eval
      (TensorField.lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x)
        (riemannOp (metricCov (I := I) g) x)) v =
    TensorField.Tensor0SSpace.eval (metricRm04At (I := I) g x) v
  have hv : vec4 (I := I) (v 0) (v 1) (v 2) (v 3) = v := by
    funext a
    fin_cases a <;> simp [vec4]
  have hleft :
      TensorField.Tensor0SSpace.eval
          (TensorField.lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x)
            (riemannOp (metricCov (I := I) g) x)) v =
        g.inner x ((((riemannOp (metricCov (I := I) g) x) (v 0)) (v 1)) (v 2)) (v 3) := by
    rw [TensorField.lowerTri_apply, MetricCompatibility.Tensor.metricTensorField_eval]
    simp
  calc
    TensorField.Tensor0SSpace.eval
        (TensorField.lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x)
          (riemannOp (metricCov (I := I) g) x)) v =
        g.inner x ((((riemannOp (metricCov (I := I) g) x) (v 0)) (v 1)) (v 2)) (v 3) := hleft
    _ = TensorField.Tensor0SSpace.eval (metricRm04At (I := I) g x)
        (vec4 (I := I) (v 0) (v 1) (v 2) (v 3)) :=
      (metricRm04At_inner (I := I) g x (v 0) (v 1) (v 2) (v 3)).symm
    _ = TensorField.Tensor0SSpace.eval (metricRm04At (I := I) g x) v :=
      congrArg (TensorField.Tensor0SSpace.eval (metricRm04At (I := I) g x)) hv

theorem lowerTri_riemannOp_eq_riemannCurvature04At
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    TensorField.lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x)
        (riemannOp (metricCov (I := I) g₂) x) =
      CovariantDerivative.riemannCurvature04At (I := I) g₁
        (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x := by
  refine ContinuousMultilinearMap.ext fun v => ?_
  have hv : v = vec4 (I := I) (v 0) (v 1) (v 2) (v 3) := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  calc
    TensorField.lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x)
        (riemannOp (metricCov (I := I) g₂) x)
        (vec4 (I := I) (v 0) (v 1) (v 2) (v 3)) =
      MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x
        (fun a : Fin 2 =>
          if a = 0 then
            riemannOp (metricCov (I := I) g₂) x (v 0) (v 1) (v 2)
          else v 3) :=
      TensorField.lowerTri_apply (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x)
        (riemannOp (metricCov (I := I) g₂) x)
        (vec4 (I := I) (v 0) (v 1) (v 2) (v 3))
    _ = g₁.inner x (riemannOp (metricCov (I := I) g₂) x (v 0) (v 1) (v 2))
        (v 3) := by
      rw [MetricCompatibility.Tensor.metricTensorField_apply]
      simp
    _ = CovariantDerivative.riemannCurvature04At (I := I) g₁
        (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x
          (vec4 (I := I) (v 0) (v 1) (v 2) (v 3)) := by
      rw [CovariantDerivative.riemannCurvature04At_apply_const
        (hcov := metricCov_smooth (I := I) g₂)]
      rw [DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
        (I := I) (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x
        (v 0) (v 1) (v 2)]
      exact (g₁.symm x (v 3) _).symm

end MovedLowering

variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [SigmaCompactSpace M] in
theorem riemannCurvature04At_eq_inner (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂) x (vec4 (I := I) X Y Z W) =
      g₁.inner x (riemannOp (metricCov (I := I) g₂) x X Y Z) W := by
  have h := CovariantDerivative.riemannCurvature04At_apply_const
    (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) X Y Z W
  rw [DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
    (I := I) (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x X Y Z] at h
  rw [h]
  exact g₁.symm x W _

section LapComm

variable {s : ℕ}

private def lapCommFlux (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1) :=
  metricNabla0S (I := I) g (L s T) - L (s + 1) (metricNabla0S (I := I) g T)

private def lapCommRem (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s :=
  covDiv0SField (I := I) g (L (s + 1) (metricNabla0S (I := I) g T)) -
    L s (covDiv0SField (I := I) g (metricNabla0S (I := I) g T))

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem lapComm_eq_div_flux (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    roughLap0SField (I := I) g (L s T) - L s (roughLap0SField (I := I) g T) =
      covDiv0SField (I := I) g (lapCommFlux (I := I) g L T) +
        lapCommRem (I := I) g L T := by
  rw [lapCommFlux, covDiv0SField_sub, lapCommRem, roughLap0SField, roughLap0SField]
  abel

private def reLowerOp (g₁ g₂ : SmoothRiemannianMetric I M) :
    ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k
  | 0 => id
  | (_ + 1) => fun T => reLower (I := I) g₁ g₂ T

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem reLowerOp_succ (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    reLowerOp (I := I) g₁ g₂ (k + 1) T = reLower (I := I) g₁ g₂ T := rfl

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem lapCommFlux_reLower (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    lapCommFlux (I := I) g₂ (reLowerOp (I := I) g₁ g₂) T =
      reLowerPair (I := I) g₂ T
        (metricNabla0S (I := I) g₂ (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)) := by
  rw [lapCommFlux, reLowerOp_succ, reLowerOp_succ, nabla_reLower]
  abel

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem lapComm_reLower (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    roughLap0SField (I := I) g₂ (reLower (I := I) g₁ g₂ T) -
        reLower (I := I) g₁ g₂ (roughLap0SField (I := I) g₂ T) =
      covDiv0SField (I := I) g₂
          (reLowerPair (I := I) g₂ T
            (metricNabla0S (I := I) g₂ (MetricCompatibility.Tensor.metricTensorField (I := I) g₁))) +
        lapCommRem (I := I) g₂ (reLowerOp (I := I) g₁ g₂) T := by
  have h := lapComm_eq_div_flux (I := I) g₂ (reLowerOp (I := I) g₁ g₂) T
  rw [lapCommFlux_reLower (I := I) g₁ g₂ T] at h
  simpa [reLowerOp_succ] using h

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem lapCommRem_reLower (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    lapCommRem (I := I) g₂ (reLowerOp (I := I) g₁ g₂) T =
      metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂
        (reLowerPair (I := I) g₂ (metricNabla0S (I := I) g₂ T)
          (metricNabla0S (I := I) g₂ (MetricCompatibility.Tensor.metricTensorField (I := I) g₁))) := by
  rw [lapCommRem, reLowerOp_succ, reLowerOp_succ, covDiv0SField, covDiv0SField,
    nabla_reLower, metricTraceFirstTwoField_add, trace_reLower]
  abel

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem lapComm_reLower_eq (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    roughLap0SField (I := I) g₂ (reLower (I := I) g₁ g₂ T) -
        reLower (I := I) g₁ g₂ (roughLap0SField (I := I) g₂ T) =
      covDiv0SField (I := I) g₂
          (reLowerPair (I := I) g₂ T
            (metricNabla0S (I := I) g₂ (MetricCompatibility.Tensor.metricTensorField (I := I) g₁))) +
        metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂
          (reLowerPair (I := I) g₂ (metricNabla0S (I := I) g₂ T)
            (metricNabla0S (I := I) g₂ (MetricCompatibility.Tensor.metricTensorField (I := I) g₁))) := by
  rw [lapComm_reLower (I := I) g₁ g₂ T, lapCommRem_reLower (I := I) g₁ g₂ T]

end LapComm


omit [SigmaCompactSpace M] in
theorem mixLow_eq_rm04 (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04At (I := I) g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z
          (sharpFlat (I := I) g₁ g₂ x W)) =
      g₁.inner x
        (DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x X Y Z)
        W := by
  set V : TangentSpace I x :=
    DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x X Y Z with hV
  set S : TangentSpace I x := sharpFlat (I := I) g₁ g₂ x W with hSdef
  have hflat : DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x S = DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₁ x W := by
    rw [hSdef]
    change DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x
      ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x).symm
        ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₁ x) W)) = _
    exact (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x).apply_symm_apply _
  calc metricRm04At (I := I) g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z S)
      = g₂.inner x V S := metricRm04At_inner (I := I) g₂ x X Y Z S
    _ = g₂.inner x S V := g₂.symm x V S
    _ = DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x S V :=
        (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv_apply (I := I) g₂ x S V).symm
    _ = DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₁ x W V := by rw [hflat]
    _ = g₁.inner x W V := DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv_apply (I := I) g₁ x W V
    _ = g₁.inner x V W := g₁.symm x W V

end DifferentialGeometry.Geometry.Curvature

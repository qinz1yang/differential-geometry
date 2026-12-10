module

public import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Realization
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ConnectionDifference.RicciPalatini
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Metric.VectorField.SmoothGlobalExtension
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
noncomputable def covDerivOfField
    (gRef : SmoothRiemannianMetric I M)
    (A0 :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) :
    (a : Nat) ->
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 2) :=
  Nat.rec
    (motive := fun a : Nat =>
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 2))
    A0
    (fun a A =>
      by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          metricCovDerivStep (I := I) gRef a A)

omit [SigmaCompactSpace M] in
theorem covDerivOfField_succ
    (gRef : SmoothRiemannianMetric I M)
    (A0 :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (a : Nat) :
    covDerivOfField (I := I) gRef A0 (a + 1)
      = metricCovDerivStep (I := I) gRef a (covDerivOfField (I := I) gRef A0 a) :=
  rfl

omit [SigmaCompactSpace M] in
theorem metricCovDeriv_succ
    (h gRef : SmoothRiemannianMetric I M) (a : Nat) :
    metricCovDeriv (I := I) h gRef (a + 1)
      = metricCovDerivStep (I := I) gRef a (metricCovDeriv (I := I) h gRef a) :=
  rfl

omit [SigmaCompactSpace M] in
theorem metricCovDeriv_eq_covDerivOfField
    (h gRef : SmoothRiemannianMetric I M) (a : Nat) :
    metricCovDeriv (I := I) h gRef a
      = covDerivOfField (I := I) gRef
          (MetricCompatibility.Tensor.metricTensorField (I := I) h) a :=
  rfl

omit [SigmaCompactSpace M] in
theorem metricCovDerivStep_apply
    (gRef : SmoothRiemannianMetric I M) (a : Nat)
    (A :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 2))
    (x : M) :
    metricCovDerivStep (I := I) gRef a A x
      = TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) (a + 2)
          (leviCivitaConnection (I := I) gRef) A x :=
  rfl

omit [SigmaCompactSpace M] in
theorem metricCovDeriv_succ_eval_smooth_slots
    (h gRef : SmoothRiemannianMetric I M) (a : Nat)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (V : Fin (a + 2) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    metricCovDeriv (I := I) h gRef (a + 1) x
        (Fin.cons (X x) (fun q : Fin (a + 2) => V q x)) =
      mvfderiv (I := I)
          (fun y : M => metricCovDeriv (I := I) h gRef a y
            (fun q : Fin (a + 2) => V q y)) x (X x) -
        ∑ p : Fin (a + 2),
          metricCovDeriv (I := I) h gRef a x
            (Function.update (fun q : Fin (a + 2) => V q x) p
              (((leviCivitaConnection (I := I) gRef)
                  (fun y : M => V p y) x) (X x))) := by
  rw [metricCovDeriv_succ, metricCovDerivStep_apply,
    TensorNabla.Iterated.totalNabla0SFun_apply_section]
  exact TensorNabla.Regularity.nabla0SFun_eval_smooth_slots
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (leviCivitaConnection (I := I) gRef) X V
    (metricCovDeriv (I := I) h gRef a) x

omit [SigmaCompactSpace M] in
theorem metricCovDerivStep_smul
    (gRef : SmoothRiemannianMetric I M) (c : Real) (a : Nat)
    (A :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 2)) :
    metricCovDerivStep (I := I) gRef a (c • A)
      = c • metricCovDerivStep (I := I) gRef a A := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [metricCovDerivStep_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
    metricCovDerivStep_apply, TensorNabla.Iterated.totalNabla0SFun_smul]

omit [SigmaCompactSpace M] in
theorem covDerivOfField_smul
    (gRef : SmoothRiemannianMetric I M) (c : Real)
    (A0 :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (a : Nat) :
    covDerivOfField (I := I) gRef (c • A0) a
      = c • covDerivOfField (I := I) gRef A0 a := by
  induction a with
  | zero => rfl
  | succ n ih =>
      rw [covDerivOfField_succ, covDerivOfField_succ, ih, metricCovDerivStep_smul]

omit [SigmaCompactSpace M] in
theorem metricCovDerivStep_add
    (gRef : SmoothRiemannianMetric I M) (a : Nat)
    (A B :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 2)) :
    metricCovDerivStep (I := I) gRef a (A + B)
      = metricCovDerivStep (I := I) gRef a A + metricCovDerivStep (I := I) gRef a B := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [metricCovDerivStep_apply, ContMDiffSection.coe_add, Pi.add_apply,
    metricCovDerivStep_apply, metricCovDerivStep_apply,
    TensorNabla.Iterated.totalNabla0SFun_add]

omit [SigmaCompactSpace M] in
theorem covDerivOfField_add
    (gRef : SmoothRiemannianMetric I M)
    (A0 B0 :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (a : Nat) :
    covDerivOfField (I := I) gRef (A0 + B0) a
      = covDerivOfField (I := I) gRef A0 a + covDerivOfField (I := I) gRef B0 a := by
  induction a with
  | zero => rfl
  | succ n ih =>
      rw [covDerivOfField_succ, covDerivOfField_succ, covDerivOfField_succ, ih,
        metricCovDerivStep_add]

omit [SigmaCompactSpace M] in
theorem covDerivOfField_sub
    (gRef : SmoothRiemannianMetric I M)
    (A0 B0 :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (a : Nat) :
    covDerivOfField (I := I) gRef (A0 - B0) a
      = covDerivOfField (I := I) gRef A0 a - covDerivOfField (I := I) gRef B0 a := by
  rw [sub_eq_add_neg, covDerivOfField_add, ← neg_one_smul Real B0,
    covDerivOfField_smul, neg_one_smul, ← sub_eq_add_neg]

omit [SigmaCompactSpace M] in
theorem covDerivOfField_zero_tensor
    (gRef : SmoothRiemannianMetric I M) (a : Nat) :
    covDerivOfField (I := I) gRef
        (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) a
      = 0 := by
  have h := covDerivOfField_sub (I := I) gRef 0 0 a
  simpa using h

omit [SigmaCompactSpace M] in
theorem metricDerivNorm_congr_difference
    (a : Nat) (g₁ g₂ h₁ h₂ gRef : SmoothRiemannianMetric I M) (x : M)
    (hdiff : MetricCompatibility.Tensor.metricTensorField (I := I) g₁
        - MetricCompatibility.Tensor.metricTensorField (I := I) g₂
      = MetricCompatibility.Tensor.metricTensorField (I := I) h₁
        - MetricCompatibility.Tensor.metricTensorField (I := I) h₂) :
    metricDerivNorm (I := I) a g₁ g₂ gRef x =
      metricDerivNorm (I := I) a h₁ h₂ gRef x := by
  have key : ∀ f₁ f₂ : SmoothRiemannianMetric I M,
      metricCovDeriv (I := I) f₁ gRef a x - metricCovDeriv (I := I) f₂ gRef a x
        = (covDerivOfField (I := I) gRef
            (MetricCompatibility.Tensor.metricTensorField (I := I) f₁
              - MetricCompatibility.Tensor.metricTensorField (I := I) f₂) a) x := by
    intro f₁ f₂
    rw [covDerivOfField_sub, metricCovDeriv_eq_covDerivOfField (I := I) f₁ gRef a,
      metricCovDeriv_eq_covDerivOfField (I := I) f₂ gRef a]
    rfl
  unfold metricDerivNorm metricDiffCovDerivAt
  rw [key g₁ g₂, key h₁ h₂, hdiff]

omit [SigmaCompactSpace M] in
theorem metricDerivNorm_triangle
    (a : Nat) (A B C gRef : SmoothRiemannianMetric I M) (x : M) :
    metricDerivNorm (I := I) a A C gRef x ≤
      metricDerivNorm (I := I) a A B gRef x + metricDerivNorm (I := I) a B C gRef x := by
  simp only [metricDerivNorm, metricDiffCovDerivAt]
  have htel : metricCovDeriv (I := I) A gRef a x - metricCovDeriv (I := I) C gRef a x
      = (metricCovDeriv (I := I) A gRef a x - metricCovDeriv (I := I) B gRef a x)
        + (metricCovDeriv (I := I) B gRef a x - metricCovDeriv (I := I) C gRef a x) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [htel]
  exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le (I := I) gRef x (a + 2) _ _

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
theorem metricDerivNorm_symm
    [Module.Finite ℝ E]
    (a : Nat) (A B gRef : SmoothRiemannianMetric I M) (x : M) :
    metricDerivNorm (I := I) a A B gRef x =
      metricDerivNorm (I := I) a B A gRef x := by
  have hneg :
      metricDiffCovDerivAt (I := I) a B A gRef x =
        -metricDiffCovDerivAt (I := I) a A B gRef x := by
    simp only [metricDiffCovDerivAt]
    abel
  rw [metricDerivNorm, metricDerivNorm, hneg, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_neg]

noncomputable def covStep
    (gRef : SmoothRiemannianMetric I M) (s : Nat)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1) := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  let cov :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef
  let hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M) cov (∞ : WithTop ℕ∞) := by
    simpa [cov] using
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) gRef
  let hreg :=
    TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H)
      (I := I) (M := M) s cov hcov A
  exact
    TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s cov A hreg

omit [SigmaCompactSpace M] in
@[simp] theorem covStep_apply
    (gRef : SmoothRiemannianMetric I M) (s : Nat)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    covStep (I := I) gRef s A x
      = TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) s
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
          A x :=
  rfl

omit [SigmaCompactSpace M] in
theorem covStep_add
    (gRef : SmoothRiemannianMetric I M) (s : Nat)
    (A B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep (I := I) gRef s (A + B)
      = covStep (I := I) gRef s A + covStep (I := I) gRef s B := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [covStep_apply, ContMDiffSection.coe_add, Pi.add_apply,
    covStep_apply, covStep_apply, TensorNabla.Iterated.totalNabla0SFun_add]

omit [SigmaCompactSpace M] in
theorem covStep_zero (gRef : SmoothRiemannianMetric I M) (s : Nat) :
    covStep (I := I) gRef s
        (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) = 0 := by
  have h := (covStep_add (I := I) gRef s 0 0).symm
  rw [add_zero] at h
  have h2 : covStep (I := I) gRef s 0 + covStep (I := I) gRef s 0 =
      covStep (I := I) gRef s 0 + 0 := by rw [add_zero]; exact h
  exact add_left_cancel h2

omit [SigmaCompactSpace M] in
theorem covStep_smul
    (gRef : SmoothRiemannianMetric I M) (c : Real) (s : Nat)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep (I := I) gRef s (c • A)
      = c • covStep (I := I) gRef s A := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [covStep_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
    covStep_apply, TensorNabla.Iterated.totalNabla0SFun_smul]

omit [SigmaCompactSpace M] in
theorem covStep_sub
    (gRef : SmoothRiemannianMetric I M) (s : Nat)
    (A B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep (I := I) gRef s (A - B)
      = covStep (I := I) gRef s A - covStep (I := I) gRef s B := by
  rw [sub_eq_add_neg, covStep_add, ← neg_one_smul Real B,
    covStep_smul, neg_one_smul, ← sub_eq_add_neg]

omit [SigmaCompactSpace M] in
theorem covStep_eval_smooth_slots
    (g₂ : SmoothRiemannianMetric I M) (r : Nat)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : Fin r -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    covStep (I := I) g₂ r A x (Fin.cons (X x) (fun q : Fin r => V q x))
      = mvfderiv (I := I)
          (fun y : M => A y (fun q : Fin r => V q y)) x (X x) -
        ∑ q : Fin r,
          A x (Function.update (fun b : Fin r => V b x) q
            (((leviCivitaConnection (I := I) g₂)
                (fun y : M => V q y) x) (X x))) := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  let _ : IsManifold I (1 + 1) M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)
  rw [covStep_apply, TensorNabla.Iterated.totalNabla0SFun_apply_section]
  exact TensorNabla.Regularity.nabla0SFun_eval_smooth_slots
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (leviCivitaConnection (I := I) g₂) X V A x

noncomputable def iterCov
    (gRef : SmoothRiemannianMetric I M) (r : Nat)
    (A0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) :
    (a : Nat) ->
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (r + a) :=
  Nat.rec A0 (fun a A => covStep (I := I) gRef (r + a) A)

omit [SigmaCompactSpace M] in
theorem iterCov_succ
    (gRef : SmoothRiemannianMetric I M) (r : Nat)
    (A0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (a : Nat) :
    iterCov (I := I) gRef r A0 (a + 1)
      = covStep (I := I) gRef (r + a) (iterCov (I := I) gRef r A0 a) :=
  rfl

omit [SigmaCompactSpace M] in
theorem iterCov_add
    (gRef : SmoothRiemannianMetric I M) (r : Nat)
    (A0 B0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (a : Nat) :
    iterCov (I := I) gRef r (A0 + B0) a
      = iterCov (I := I) gRef r A0 a + iterCov (I := I) gRef r B0 a := by
  induction a with
  | zero => rfl
  | succ n ih =>
      rw [iterCov_succ, iterCov_succ, iterCov_succ, ih, covStep_add]

omit [SigmaCompactSpace M] in
theorem iterCov_sub (gRef : SmoothRiemannianMetric I M) (r : Nat)
    (A0 B0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (a : Nat) :
    iterCov (I := I) gRef r (A0 - B0) a
      = iterCov (I := I) gRef r A0 a - iterCov (I := I) gRef r B0 a := by
  have h := iterCov_add (I := I) gRef r (A0 - B0) B0 a
  rw [sub_add_cancel] at h
  rw [h]
  abel

omit [SigmaCompactSpace M] in
private theorem iterCov_eq_iteratedCovariantDerivative
    (g : SmoothRiemannianMetric I M) (r : Nat)
    (A0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (N : Nat) :
    iterCov (I := I) g r A0 N =
      iteratedCovariantDerivative (I := I)
        (leviCivitaConnection (I := I) g)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g)
        r A0 N := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [iterCov_succ, iteratedCovariantDerivative_succ, ih]
      rfl

omit [SigmaCompactSpace M] in
theorem iterCov_metric_zero (g : SmoothRiemannianMetric I M) (a : Nat) :
    iterCov (I := I) g 2 (MetricCompatibility.Tensor.metricTensorField (I := I) g) (a + 1) = 0 := by
  rw [iterCov_eq_iteratedCovariantDerivative (I := I) g 2
    (MetricCompatibility.Tensor.metricTensorField (I := I) g) (a + 1)]
  exact iteratedCovariantDerivative_metricTensorField_succ_eq_zero (I := I)
    (leviCivitaConnection (I := I) g)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g)
    g (leviCivitaConnection_isMetricCompatible (I := I) g) a

noncomputable def diffStep
    (g₁ g₂ : SmoothRiemannianMetric I M) (s : Nat)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1) :=
  covStep (I := I) g₁ s S - covStep (I := I) g₂ s S

omit [SigmaCompactSpace M] in
theorem diffStep_apply
    (g₁ g₂ : SmoothRiemannianMetric I M) (s : Nat)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : Fin s -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    diffStep (I := I) g₁ g₂ s S x
        (Fin.cons (X x) (fun q : Fin s => V q x)) =
      -∑ a : Fin s,
        (S x)
          (Function.update (fun b : Fin s => V b x) a
            (((CovariantDerivative.difference
                (leviCivitaConnection (I := I) g₁)
                (leviCivitaConnection (I := I) g₂) x) (V a x)) (X x))) := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  let _ : IsManifold I (1 + 1) M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)
  have hsec : diffStep (I := I) g₁ g₂ s S x =
      covStep (I := I) g₁ s S x - covStep (I := I) g₂ s S x := by
    change (covStep (I := I) g₁ s S - covStep (I := I) g₂ s S) x = _
    rw [ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [hsec]
  change (covStep (I := I) g₁ s S x) (Fin.cons (X x) (fun q : Fin s => V q x))
      - (covStep (I := I) g₂ s S x) (Fin.cons (X x) (fun q : Fin s => V q x)) = _
  rw [covStep_apply, covStep_apply,
    TensorNabla.Iterated.totalNabla0SFun_apply_section,
    TensorNabla.Iterated.totalNabla0SFun_apply_section]
  exact TensorNabla.Iterated.nabla0SFun_sub_cov (I := I)
    (leviCivitaConnection (I := I) g₁)
    (leviCivitaConnection (I := I) g₂) X V S x

omit [SigmaCompactSpace M] in
theorem diffStep_eval
    (g₁ g₂ : SmoothRiemannianMetric I M) (s : Nat)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (v : TangentSpace I x) (slots : Fin s -> TangentSpace I x) :
    diffStep (I := I) g₁ g₂ s S x (Fin.cons v slots) =
      -∑ a : Fin s,
        (S x)
          (Function.update slots a
            (((CovariantDerivative.difference
                (leviCivitaConnection (I := I) g₁)
                (leviCivitaConnection (I := I) g₂) x) (slots a)) v)) := by
  classical
  obtain ⟨Xf, hXsm, hXv⟩ :=
    DifferentialGeometry.exists_contMDiff_tangentField_eq (I := I) x v
  choose Vf hVsm hVv using fun a : Fin s =>
    DifferentialGeometry.exists_contMDiff_tangentField_eq (I := I) x (slots a)
  have key := diffStep_apply (I := I) g₁ g₂ s S
    (ContMDiffSection.mk Xf hXsm)
    (fun a : Fin s => ContMDiffSection.mk (Vf a) (hVsm a)) x
  simp only [ContMDiffSection.coeFn_mk, hXv, hVv] at key
  exact key

noncomputable def telescAccum
    (g₁ g₂ : SmoothRiemannianMetric I M) (r : Nat)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) :
    (N : Nat) ->
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (r + N)
  | 0 => 0
  | (N + 1) =>
      covStep (I := I) g₁ (r + N) (telescAccum g₁ g₂ r T N)
        + diffStep (I := I) g₁ g₂ (r + N) (iterCov (I := I) g₂ r T N)

omit [SigmaCompactSpace M] in
private theorem telescAccum_eq_telescopingTerm
    (g₁ g₂ : SmoothRiemannianMetric I M) (r : Nat)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (N : Nat) :
    telescAccum (I := I) g₁ g₂ r T N =
      telescopingTerm (I := I)
        (leviCivitaConnection (I := I) g₁)
        (leviCivitaConnection (I := I) g₂)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₁)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₂)
        r T N := by
  induction N with
  | zero => rfl
  | succ N ih =>
      change covStep (I := I) g₁ (r + N) (telescAccum (I := I) g₁ g₂ r T N) +
          (covStep (I := I) g₁ (r + N) (iterCov (I := I) g₂ r T N) -
            covStep (I := I) g₂ (r + N) (iterCov (I := I) g₂ r T N)) =
        covariantDerivativeStep (I := I)
            (leviCivitaConnection (I := I) g₁)
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₁)
            (r + N) (telescopingTerm (I := I)
              (leviCivitaConnection (I := I) g₁)
              (leviCivitaConnection (I := I) g₂)
              (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₁)
              (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₂)
              r T N) +
          (covariantDerivativeStep (I := I)
              (leviCivitaConnection (I := I) g₁)
              (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₁)
              (r + N) (iteratedCovariantDerivative (I := I)
                (leviCivitaConnection (I := I) g₂)
                (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₂)
                r T N) -
            covariantDerivativeStep (I := I)
              (leviCivitaConnection (I := I) g₂)
              (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₂)
              (r + N) (iteratedCovariantDerivative (I := I)
                (leviCivitaConnection (I := I) g₂)
                (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₂)
                r T N))
      rw [ih, iterCov_eq_iteratedCovariantDerivative (I := I) g₂ r T N]
      rfl

omit [SigmaCompactSpace M] in
theorem iterCov_telescoping
    (g₁ g₂ : SmoothRiemannianMetric I M) (r : Nat)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (N : Nat) :
    iterCov (I := I) g₁ r T N
      = iterCov (I := I) g₂ r T N + telescAccum (I := I) g₁ g₂ r T N := by
  rw [iterCov_eq_iteratedCovariantDerivative (I := I) g₁ r T N,
    iterCov_eq_iteratedCovariantDerivative (I := I) g₂ r T N,
    telescAccum_eq_telescopingTerm (I := I) g₁ g₂ r T N]
  exact iteratedCovariantDerivative_eq_add_telescoping (I := I)
    (leviCivitaConnection (I := I) g₁)
    (leviCivitaConnection (I := I) g₂)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₁)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₂)
    r T N

omit [SigmaCompactSpace M] in
theorem diffStep_leibniz
    (g₁ g₂ : SmoothRiemannianMetric I M) (s : Nat)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S)
      = diffStep (I := I) g₁ g₂ (s + 1) (covStep (I := I) g₂ s S)
        + (covStep (I := I) g₂ (s + 1) (covStep (I := I) g₁ s S)
            - covStep (I := I) g₁ (s + 1) (covStep (I := I) g₂ s S)) := by
  simp only [diffStep]
  rw [covStep_sub]
  abel

omit [SigmaCompactSpace M] in
theorem iterCov_succ_diffStep
    (g₁ g₂ : SmoothRiemannianMetric I M) (r : Nat)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (N : Nat) :
    iterCov (I := I) g₁ r T (N + 1)
      = covStep (I := I) g₂ (r + N) (iterCov (I := I) g₁ r T N)
        + diffStep (I := I) g₁ g₂ (r + N) (iterCov (I := I) g₁ r T N) := by
  rw [iterCov_succ]
  simp only [diffStep]
  abel

omit [SigmaCompactSpace M] in
theorem diffStep_leibniz_eval
    (g₁ g₂ : SmoothRiemannianMetric I M) (s : Nat)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (W V : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (Vslots : Fin s -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    covStep (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S) x
        (Fin.cons (W x) (Fin.cons (V x) (fun a : Fin s => Vslots a x)))
      = (-∑ a : Fin s,
          (S x) (Function.update (fun b : Fin s => Vslots b x) a
            (covDerivConnectionDifference (I := I) g₂ g₁
              (fun y : M => W y) (fun y : M => V y) (fun y : M => Vslots a y) x)))
        - ∑ a : Fin s,
            covStep (I := I) g₂ s S x
              (Fin.cons (W x) (Function.update (fun b : Fin s => Vslots b x) a
                ((CovariantDerivative.difference
                    (leviCivitaConnection (I := I) g₁)
                    (leviCivitaConnection (I := I) g₂) x
                    (Vslots a x)) (V x)))) := by
  classical
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  let _ : IsManifold I (1 + 1) M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)
  let _ : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g₁)
        (∞ : WithTop ℕ∞) := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₁
  let _ : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g₂)
        (∞ : WithTop ℕ∞) := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₂
  set VV : Fin (s + 1) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := Fin.cons V Vslots with hVVdef
  have hVVpt : ∀ y : M, (fun q : Fin (s + 1) => VV q y)
      = Fin.cons (V y) (fun a : Fin s => Vslots a y) := by
    intro y
    funext q
    refine Fin.cases ?_ (fun i => ?_) q <;> simp [hVVdef]
  rw [show Fin.cons (V x) (fun a : Fin s => Vslots a x)
        = (fun q : Fin (s + 1) => VV q x) from (hVVpt x).symm,
    covStep_eval_smooth_slots (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S) W VV x]
  have hInt : (fun y : M => (diffStep (I := I) g₁ g₂ s S) y (fun q : Fin (s + 1) => VV q y))
      = (fun y : M => -∑ a : Fin s, (S y) (Function.update (fun b : Fin s => Vslots b y) a
          ((CovariantDerivative.difference
              (leviCivitaConnection (I := I) g₁)
              (leviCivitaConnection (I := I) g₂) y
              (Vslots a y)) (V y)))) := by
    funext y
    rw [hVVpt y]
    exact diffStep_apply (I := I) g₁ g₂ s S V Vslots y
  rw [hInt]
  set cov₁ := leviCivitaConnection (I := I) g₁ with hcdef₁
  set cov₂ := leviCivitaConnection (I := I) g₂ with hcdef₂
  set Dsec : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun a => ContMDiffSection.mk (diffSec cov₂ cov₁ (fun y : M => V y) (fun y : M => Vslots a y))
      (diffSec_contMDiff cov₂ cov₁ V.contMDiff (by simpa using (Vslots a).contMDiff)) with hDdef
  set τ : Fin s → Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun a => Function.update Vslots a (Dsec a) with hτdef
  have hDval : ∀ (a : Fin s) (y : M),
      (Dsec a) y = (CovariantDerivative.difference cov₁ cov₂ y (Vslots a y)) (V y) := by
    intro a y
    rw [hDdef]
    rfl
  have hτeval : ∀ (a : Fin s) (y : M),
      (fun b : Fin s => (τ a b) y)
        = Function.update (fun b : Fin s => Vslots b y) a
            ((CovariantDerivative.difference cov₁ cov₂ y (Vslots a y)) (V y)) := by
    intro a y
    funext b
    simp only [hτdef]
    rcases eq_or_ne b a with hb | hb
    · subst hb
      rw [Function.update_self, Function.update_self]
      exact hDval b y
    · rw [Function.update_of_ne hb, Function.update_of_ne hb]
  have hdiff : ∀ a : Fin s,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => (S y) (fun b : Fin s => (τ a b) y)) x := by
    intro a
    have hSAt : ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => (S y) (fun b : Fin s => (τ a b) y)) x := by
      have hS := (S.contMDiff x).of_le (le_refl (∞ : WithTop ℕ∞))
      have hEval := TensorField.Multilinear.Bundle.contMDiffAt_section_apply (I := I) (M := M) (n := s)
        (x₀ := x)
        (T := fun y : M => S y) hS (v := fun b : Fin s => fun y : M => (τ a b) y)
        (hv := fun b => ((τ a b).contMDiff.contMDiffAt))
      convert hEval using 1
      · rfl
    exact hSAt.mdifferentiableAt (by simp)
  simp only [← hτeval]
  have hDF : mvfderiv (I := I)
        (fun y : M => -∑ a : Fin s, (S y) (fun b : Fin s => (τ a b) y)) x (W x)
      = -∑ a : Fin s,
          mvfderiv (I := I) (fun y : M => (S y) (fun b : Fin s => (τ a b) y)) x (W x) := by
    have h1 : (fun y : M => -∑ a : Fin s, (S y) (fun b : Fin s => (τ a b) y))
        = (fun y : M => -(Finset.univ.sum
            (fun a : Fin s => fun y' : M => (S y') (fun b : Fin s => (τ a b) y'))) y) := by
      funext y; simp only [Finset.sum_apply]
    rw [h1, mvfderiv_neg_at (I := I) (W x)
          ,
        mvfderiv_finset_sum_at (I := I) Finset.univ
          (fun a : Fin s => fun y : M => (S y) (fun b : Fin s => (τ a b) y)) (W x)
          (fun a _ => hdiff a)]
  rw [hDF]
  have hEDF : ∀ a : Fin s,
      mvfderiv (I := I) (fun y : M => (S y) (fun b : Fin s => (τ a b) y)) x (W x)
      = (covStep (I := I) g₂ s S) x (Fin.cons (W x) (fun b : Fin s => (τ a b) x))
        + ∑ b : Fin s, (S x) (Function.update (fun b' : Fin s => (τ a b') x) b
            ((cov₂ (fun y : M => (τ a b) y) x) (W x))) := by
    intro a
    have hcs : (covStep (I := I) g₂ s S) x (Fin.cons (W x) (fun b : Fin s => (τ a b) x))
        = TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            s cov₂ W S x (fun b : Fin s => (τ a b) x) := by
      rw [covStep_apply, TensorNabla.Iterated.totalNabla0SFun_apply_section]
    rw [hcs, TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov₂ W (τ a) S x]
    ring
  simp only [hEDF]
  rw [Finset.sum_add_distrib]
  have hFib :
      (∑ a : Fin s, ∑ b : Fin s, (S x) (Function.update (fun b' : Fin s => (τ a b') x) b
          ((cov₂ (fun y : M => (τ a b) y) x) (W x))))
        + (∑ q : Fin (s + 1), ((diffStep (I := I) g₁ g₂ s S) x)
            (Function.update (fun b : Fin (s + 1) => (VV b) x) q
              ((cov₂ (fun y : M => (VV q) y) x) (W x))))
        = ∑ a : Fin s, (S x) (Function.update (fun b : Fin s => (Vslots b) x) a
            (covDerivConnectionDifference (I := I) g₂ g₁ (fun y : M => W y) (fun y : M => V y)
              (fun y : M => (Vslots a) y) x)) := by
    have hFact1 : ∀ a : Fin s,
        (cov₂ (fun y : M => (τ a a) y) x) (W x)
        = covDerivConnectionDifference (I := I) g₂ g₁ (fun y => W y) (fun y => V y) (fun y => (Vslots a) y) x
          + (CovariantDerivative.difference cov₁ cov₂ x (Vslots a x)) ((cov₂
            (fun y : M => V y) x) (W x))
          + (CovariantDerivative.difference cov₁ cov₂ x
              ((cov₂ (fun y : M => (Vslots a) y) x) (W x))) (V x) := by
      intro a
      have hτaa : (fun y : M => (τ a a) y) = (fun y : M => (Dsec a) y) := by
        simp only [hτdef, Function.update_self]
      rw [hτaa, covDerivConnectionDifference_eq]
      rw [show leviCivitaConnection (I := I) g₂ = cov₂ from hcdef₂.symm,
        show leviCivitaConnection (I := I) g₁ = cov₁ from hcdef₁.symm]
      simp only [covDerivDiff, covApply, hDdef, ContMDiffSection.coeFn_mk]
      abel
    have hD :
        (∑ a : Fin s, ∑ b : Fin s, (S x) (Function.update (fun b' : Fin s => (τ a b') x) b
            ((cov₂ (fun y : M => (τ a b) y) x) (W x))))
        = (∑ a : Fin s, (S x) (Function.update (fun b : Fin s => (Vslots b) x) a
              (covDerivConnectionDifference (I := I) g₂ g₁ (fun y => W y) (fun y => V y) (fun y =>
                (Vslots a) y) x)))
          + (∑ a : Fin s, (S x) (Function.update (fun b : Fin s => (Vslots b) x) a
              ((CovariantDerivative.difference cov₁ cov₂ x ((Vslots a) x)) ((cov₂
                (fun y => V y) x) (W x)))))
          + (∑ a : Fin s, (S x) (Function.update (fun b : Fin s => (Vslots b) x) a
              ((CovariantDerivative.difference cov₁ cov₂ x ((cov₂ (fun y => (Vslots a) y) x)
                (W x))) (V x))))
          + (∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, (S x)
              (Function.update (Function.update (fun c : Fin s => (Vslots c) x) a
                  ((CovariantDerivative.difference cov₁ cov₂ x ((Vslots a) x)) (V x))) b
                ((cov₂ (fun y => (Vslots b) y) x) (W x)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hτeval a x, Function.update_idem,
        hFact1 a, TensorField.Tensor0SSpace.map_update_add,
        TensorField.Tensor0SSpace.map_update_add]
      have herase : ∀ b ∈ Finset.univ.erase a,
          (S x) (Function.update (Function.update (fun c : Fin s => (Vslots c) x) a
              ((CovariantDerivative.difference cov₁ cov₂ x ((Vslots a) x)) (V x))) b
            ((cov₂ (fun y : M => (τ a b) y) x) (W x)))
          = (S x) (Function.update (Function.update (fun c : Fin s => (Vslots c) x) a
              ((CovariantDerivative.difference cov₁ cov₂ x ((Vslots a) x)) (V x))) b
            ((cov₂ (fun y : M => (Vslots b) y) x) (W x))) := by
        intro b hb
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        have : (fun y : M => (τ a b) y) = (fun y : M => (Vslots b) y) := by
          simp only [hτdef, Function.update_of_ne hba]
        rw [this]
      rw [Finset.sum_congr rfl herase]
    have hβ :
        (∑ q : Fin (s + 1), ((diffStep (I := I) g₁ g₂ s S) x)
            (Function.update (fun b : Fin (s + 1) => (VV b) x) q ((cov₂ (fun y : M =>
              (VV q) y) x) (W x))))
        = -(∑ a : Fin s, (S x) (Function.update (fun b : Fin s => (Vslots b) x) a
              ((CovariantDerivative.difference cov₁ cov₂ x ((Vslots a) x)) ((cov₂
                (fun y => V y) x) (W x)))))
          - (∑ a : Fin s, (S x) (Function.update (fun b : Fin s => (Vslots b) x) a
              ((CovariantDerivative.difference cov₁ cov₂ x ((cov₂ (fun y => (Vslots a) y) x)
                (W x))) (V x))))
          - (∑ j : Fin s, ∑ a ∈ Finset.univ.erase j, (S x)
              (Function.update (Function.update (fun c : Fin s => (Vslots c) x) j
                  ((cov₂ (fun y => (Vslots j) y) x) (W x))) a
                ((CovariantDerivative.difference cov₁ cov₂ x ((Vslots a) x)) (V x)))) := by
      rw [Fin.sum_univ_succ]
      simp only [hVVpt x, Fin.update_cons_zero, ← Fin.cons_update]
      simp only [hVVdef, Fin.cons_zero, Fin.cons_succ]
      simp only [diffStep_eval, ← hcdef₁, ← hcdef₂]
      have hj : ∀ j : Fin s,
          (∑ a : Fin s, (S x) (Function.update (Function.update (fun c : Fin s => (Vslots c) x) j
                ((cov₂ (fun y : M => (Vslots j) y) x) (W x))) a
              ((CovariantDerivative.difference cov₁ cov₂ x
                  ((Function.update (fun c : Fin s => (Vslots c) x) j
                    ((cov₂ (fun y : M => (Vslots j) y) x) (W x))) a)) (V x))))
          = (S x) (Function.update (fun b : Fin s => (Vslots b) x) j
                ((CovariantDerivative.difference cov₁ cov₂ x ((cov₂ (fun y => (Vslots j) y) x)
                  (W x))) (V x)))
            + ∑ a ∈ Finset.univ.erase j, (S x)
                (Function.update (Function.update (fun c : Fin s => (Vslots c) x) j
                    ((cov₂ (fun y => (Vslots j) y) x) (W x))) a
                  ((CovariantDerivative.difference cov₁ cov₂ x ((Vslots a) x)) (V x))) := by
        intro j
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
          Function.update_idem]
        refine congrArg _ (Finset.sum_congr rfl (fun a ha => ?_))
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
      simp only [hj, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      abel
    rw [hD, hβ]
    have hYY' :
        (∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, (S x)
            (Function.update (Function.update (fun c : Fin s => (Vslots c) x) a
                ((CovariantDerivative.difference cov₁ cov₂ x ((Vslots a) x)) (V x))) b
              ((cov₂ (fun y => (Vslots b) y) x) (W x))))
        = (∑ j : Fin s, ∑ a ∈ Finset.univ.erase j, (S x)
            (Function.update (Function.update (fun c : Fin s => (Vslots c) x) j
                ((cov₂ (fun y => (Vslots j) y) x) (W x))) a
              ((CovariantDerivative.difference cov₁ cov₂ x ((Vslots a) x)) (V x)))) := by
      rw [Finset.sum_comm' (s := Finset.univ) (t := fun a : Fin s => Finset.univ.erase a)
        (t' := Finset.univ) (s' := fun b : Fin s => Finset.univ.erase b)
        (h := fun a b => by
          simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
          exact ⟨Ne.symm, Ne.symm⟩)]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a ha => ?_))
      rw [Function.update_comm (Finset.ne_of_mem_erase ha)]
    rw [hYY']
    abel
  linarith [hFib]



end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

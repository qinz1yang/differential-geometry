module

public import DifferentialGeometry.Geometry.Connection.Laplacian.TensorConnLaplacian
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.CovariantCompatibility
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

set_option autoImplicit false

open Bundle Manifold CovariantDerivative DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]


omit [SigmaCompactSpace M] in
theorem tensorRSCovariantDerivative_eq_toRS0_tensor0SCovariantDerivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {s : ℕ}
    (A : Coordinates.Field.Tensor0SField ∞ s (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M))
    (x : M) (v : TangentSpace I x) :
    TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 s cov
        (A.toTensorRSField ∞) x v =
      Tensor0SSpace.toTensorRSSpace
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s cov A x v) := by
  classical
  let one0 : Coordinates.Field.Tensor0SField ∞ 0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    Coordinates.Field.Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞
  have hone_eval (y : M) :
      Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) y (one0 y) = 1 := by
    rw [Tensor0SSpace.evalScalar_apply]
    change Coordinates.Field.Tensor0SField.toScalarField ∞ one0 y = 1
    have h := Coordinates.Field.Tensor0SField.toScalarField_fromScalarField
      (I := I) (M := M) ∞ (fun _ : M => (1 : ℝ)) contMDiff_const
    exact congrFun h y
  have hone_scalar : Connection.Realization.Tensor0SBridge.scalarFn I M (fun y => one0 y) = fun _ => 1 := by
    funext y
    rw [Connection.Realization.scalarFn_eq_apply_zero]
    exact hone_eval y
  have hone_nabla :
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 cov one0 x v = 0 := by
    rw [TensorNabla.Tensor0S.tensor0SCovariantDerivative_apply_zero, hone_scalar]
    simp [mvfderiv]
  have hsection :
      (fun y : M =>
        (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from
          A.toTensorRSField ∞ y) (one0 y)) = fun y => A y := by
    funext y
    rw [Coordinates.Field.Tensor0SField.toRS0_apply, hone_eval, one_smul]
  have hunit :
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 s cov
          (A.toTensorRSField ∞) x v) (one0 x) =
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s cov A x v := by
    rw [TensorNabla.TensorRS.tensorRSCovariantDerivative_apply I M 0 s cov
      (A.toTensorRSField ∞) one0 x v]
    rw [hsection, hone_nabla, map_zero, sub_zero]
  apply ContinuousLinearMap.ext
  intro c
  have heval : Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x c =
      Connection.Realization.Tensor0SBridge.tensor0Iso I M x c := by
    rw [Tensor0SSpace.evalScalar_apply]
    let S : (y : M) → Tensor0SSpace 0 I y := fun y =>
      (Connection.Realization.Tensor0SBridge.tensor0Iso I M y).symm (Connection.Realization.Tensor0SBridge.tensor0Iso I M x c)
    have hSx : S x = c := by simp [S]
    have h := Connection.Realization.scalarFn_eq_apply_zero I M S x
    rw [Connection.Realization.scalarFn_apply, hSx] at h
    exact (congrArg c (Subsingleton.elim Fin.elim0 0)).trans h.symm
  have hone_iso : Connection.Realization.Tensor0SBridge.tensor0Iso I M x (one0 x) = 1 := by
    rw [← Connection.Realization.scalarFn_apply]
    rw [hone_scalar]
  have hc : Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x c • one0 x = c := by
    apply (Connection.Realization.Tensor0SBridge.tensor0Iso I M x).injective
    rw [map_smul, heval, hone_iso, smul_eq_mul, mul_one]
  calc
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 s cov
          (A.toTensorRSField ∞) x v) c =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 s cov
            (A.toTensorRSField ∞) x v)
          (Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x c • one0 x) := by rw [hc]
    _ = Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x c •
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 s cov
            (A.toTensorRSField ∞) x v) (one0 x) := by rw [map_smul]
    _ = Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x c •
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s cov A x v := by rw [hunit]
    _ = Tensor0SSpace.toTensorRSSpace
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s cov A x v) c := rfl

noncomputable def cov0SAlong
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {s : ℕ}
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (A : Coordinates.Field.Tensor0SField ∞ s (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)) :
    Coordinates.Field.Tensor0SField ∞ s (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) := by
  let cov0 := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s cov
  refine ⟨fun y => covApply cov0 X A y, ?_⟩
  have hA : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) (∞ + 1)
      (fun y : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun z : M => Tensor0SSpace s I z) y (A y)) := by
    simpa using A.contMDiff
  have hOn := covApply_contMDiffOn (cov := cov0) X.contMDiff hA
  rwa [contMDiffOn_univ] at hOn

omit [SigmaCompactSpace M] in
@[simp]
private theorem cov0SAlong_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {s : ℕ}
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (A : Coordinates.Field.Tensor0SField ∞ s (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M))
    (x : M) :
    cov0SAlong cov X A x =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s cov A x (X x) :=
  rfl

variable [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

private noncomputable def orthoFrameBasis
    (g : SmoothRiemannianMetric I M) (x : M) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun i : Fin (Module.finrank ℝ E) =>
      smoothOrthoFrame (I := I) g x i x)
    (linearIndependent_of_orthonormal (I := I) (M := M) g _
      (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g x i j))
    (by rw [Fintype.card_fin]; rfl)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp]
private theorem orthoBasis_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    orthoFrameBasis (I := I) (M := M) g x i =
      smoothOrthoFrame (I := I) g x i x := by
  unfold orthoFrameBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem rawTensorConnLap_eq_toRS0_sum_tensor0SCovariantDerivative
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Coordinates.Field.Tensor0SField ∞ s (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M))
    (x : M) :
    rawTensorConnLap (I := I) g 0 s (fun y => A.toTensorRSField ∞ y) x =
      Tensor0SSpace.toTensorRSSpace
        (∑ i : Fin (Module.finrank ℝ E), (
          TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
              (cov0SAlong (leviCivitaConnection (I := I) g)
                ⟨smoothOrthoFrame (I := I) g x i,
                  DifferentialGeometry.Geometry.Connection.smoothOrthoFrame_smooth (I := I) g x i⟩ A)
              x (smoothOrthoFrame (I := I) g x i x) -
            TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s
              (leviCivitaConnection (I := I) g) A x
              ((leviCivitaConnection (I := I) g).toFun
                (smoothOrthoFrame (I := I) g x i) x
                (smoothOrthoFrame (I := I) g x i x)))) := by
  classical
  let cov0 := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
  let covRS := TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 s (leviCivitaConnection (I := I) g)
  let B : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun i =>
    ⟨smoothOrthoFrame (I := I) g x i, DifferentialGeometry.Geometry.Connection.smoothOrthoFrame_smooth (I := I) g x i⟩
  let dA : Fin (Module.finrank ℝ E) →
      Coordinates.Field.Tensor0SField ∞ s (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    fun i => cov0SAlong (leviCivitaConnection (I := I) g) (B i) A
  let W : Fin (Module.finrank ℝ E) → TangentSpace I x := fun i =>
    (leviCivitaConnection (I := I) g).toFun (B i) x (B i x)
  have hfirst (i : Fin (Module.finrank ℝ E)) :
      covApply covRS (B i) (fun y => A.toTensorRSField ∞ y) =
        fun y => (dA i).toTensorRSField ∞ y := by
    funext y
    calc
      covApply covRS (B i) (fun z => A.toTensorRSField ∞ z) y =
          Tensor0SSpace.toTensorRSSpace (cov0 A y (B i y)) := by
            exact tensorRSCovariantDerivative_eq_toRS0_tensor0SCovariantDerivative (I := I) (M := M) (leviCivitaConnection (I := I) g) A y (B i y)
      _ = (dA i).toTensorRSField ∞ y := by
        rw [Coordinates.Field.Tensor0SField.toRS0_eq]
        rfl
  rw [rawTensorConnLap_def]
  apply ContinuousLinearMap.ext
  intro c
  rw [Tensor0SSpace.toRS0_apply, Finset.smul_sum,
    sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  change
    (covRS (covApply covRS (B i) (fun y => A.toTensorRSField ∞ y)) x (B i x) -
      covRS (fun y => A.toTensorRSField ∞ y) x (W i)) c = _
  rw [hfirst i]
  rw [show covRS (fun y => (dA i).toTensorRSField ∞ y) x (B i x) =
      Tensor0SSpace.toTensorRSSpace (cov0 (dA i) x (B i x)) by
        exact tensorRSCovariantDerivative_eq_toRS0_tensor0SCovariantDerivative (I := I) (M := M) (leviCivitaConnection (I := I) g)
          (dA i) x (B i x)]
  rw [show covRS (fun y => A.toTensorRSField ∞ y) x (W i) =
        Tensor0SSpace.toTensorRSSpace
          (cov0 A x (W i)) by
        exact tensorRSCovariantDerivative_eq_toRS0_tensor0SCovariantDerivative (I := I) (M := M) (leviCivitaConnection (I := I) g) A x
          (W i)]
  simp only [smul_sub]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private theorem cov0_diag_hess
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection (I := I) g) ∞)
    {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (B : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    Connection.Realization.Tensor0SBridge.tensor0Iso I M x
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0
              (leviCivitaConnection (I := I) g)
              (cov0SAlong (leviCivitaConnection (I := I) g) B
                (Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf))
              x (B x) -
          TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0
              (leviCivitaConnection (I := I) g)
              (Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf) x
              ((leviCivitaConnection (I := I) g).toFun B x (B x))) =
      hessianSec (I := I) (leviCivitaConnection (I := I) g) hcov f hf x
        (vec2 (I := I) (B x) (B x)) := by
  let A : Coordinates.Field.Tensor0SField ∞ 0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf
  have hscalarA : Connection.Realization.Tensor0SBridge.scalarFn I M (fun y : M => A y) = f := by
    funext y
    rw [Connection.Realization.scalarFn_eq_apply_zero]
    change Coordinates.Field.Tensor0SField.toScalarField ∞ A y = f y
    exact congrFun (Coordinates.Field.Tensor0SField.toScalarField_fromScalarField ∞ f hf) y
  have hscalarDA :
      Connection.Realization.Tensor0SBridge.scalarFn I M
          (fun y : M => cov0SAlong (leviCivitaConnection (I := I) g) B A y) =
        fun y : M => mvfderiv (I := I) f y (B y) := by
    funext y
    rw [Connection.Realization.scalarFn_apply, cov0SAlong_apply,
      TensorNabla.Tensor0S.tensor0SCovariantDerivative_apply_zero,
      ContinuousLinearEquiv.apply_symm_apply, hscalarA]
  change Connection.Realization.Tensor0SBridge.tensor0Iso I M x
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0
            (leviCivitaConnection (I := I) g)
            (cov0SAlong (leviCivitaConnection (I := I) g) B A) x (B x) -
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0
            (leviCivitaConnection (I := I) g) A x
            ((leviCivitaConnection (I := I) g).toFun B x (B x))) = _
  rw [map_sub, TensorNabla.Tensor0S.tensor0SCovariantDerivative_apply_zero,
    TensorNabla.Tensor0S.tensor0SCovariantDerivative_apply_zero,
    ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, hscalarDA, hscalarA]
  rw [(hessianSec_realizesAt (I := I) (leviCivitaConnection (I := I) g)
    hcov f hf x) B (B x)]
  change mvfderiv (I := I) (fun y : M => mvfderiv (I := I) f y (B y))
      x (B x) -
    mvfderiv (I := I) f x ((leviCivitaConnection (I := I) g).toFun B x (B x)) =
      (TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        1 (leviCivitaConnection (I := I) g) B (duSec (I := I) f hf) x)
          (fun _ : Fin 1 => B x)
  rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.nabla0SFun_one_eval_smooth_slots
    (I := I) (leviCivitaConnection (I := I) g) B B (duSec (I := I) f hf) x]
  have hpairing :
      (fun y : M => duSec (I := I) f hf y (fun _ : Fin 1 => B y)) =
        fun y : M => mvfderiv (I := I) f y (B y) := by
    funext y
    rw [duSec_apply]
    exact differential1FormFun_apply_eq_mvfderiv (I := I) f y (B y)
  rw [hpairing, duSec_apply,
    differential1FormFun_apply_eq_mvfderiv]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem secondRS_scalar
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection (I := I) g) ∞)
    {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (B : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    (TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 0
        (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 0
            (leviCivitaConnection (I := I) g)) B
            (fun y : M =>
              (Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞ y)) x (B x) -
        (TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 0
          (leviCivitaConnection (I := I) g)).toFun
          (fun y : M =>
            (Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞ y) x
          ((leviCivitaConnection (I := I) g).toFun B x (B x)) =
      Tensor0SSpace.toTensorRSSpace
        ((Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
          (hessianSec (I := I) (leviCivitaConnection (I := I) g) hcov f hf x
            (vec2 (I := I) (B x) (B x)))) := by
  classical
  let A : Coordinates.Field.Tensor0SField ∞ 0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf
  let cov0 := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0
    (leviCivitaConnection (I := I) g)
  let covRS := TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 0
    (leviCivitaConnection (I := I) g)
  let dA : Coordinates.Field.Tensor0SField ∞ 0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    cov0SAlong (leviCivitaConnection (I := I) g) B A
  have hfirst :
      covApply covRS B (fun y => A.toTensorRSField ∞ y) =
        fun y => dA.toTensorRSField ∞ y := by
    funext y
    calc
      covApply covRS B (fun z => A.toTensorRSField ∞ z) y =
          Tensor0SSpace.toTensorRSSpace (cov0 A y (B y)) := by
            exact tensorRSCovariantDerivative_eq_toRS0_tensor0SCovariantDerivative (I := I) (M := M)
              (leviCivitaConnection (I := I) g) A y (B y)
      _ = dA.toTensorRSField ∞ y := by
        rw [Coordinates.Field.Tensor0SField.toRS0_eq]
        rfl
  have harg :
      cov0 dA x (B x) -
          cov0 A x ((leviCivitaConnection (I := I) g).toFun B x (B x)) =
        (Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
          (hessianSec (I := I) (leviCivitaConnection (I := I) g) hcov f hf x
            (vec2 (I := I) (B x) (B x))) := by
    apply (Connection.Realization.Tensor0SBridge.tensor0Iso I M x).injective
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
    simpa [A, cov0, dA] using
      (cov0_diag_hess (I := I) (M := M) g hcov hf B x)
  change covRS (covApply covRS B (fun y => A.toTensorRSField ∞ y)) x (B x) -
      covRS (fun y => A.toTensorRSField ∞ y) x
        ((leviCivitaConnection (I := I) g).toFun B x (B x)) = _
  rw [hfirst]
  rw [show covRS (fun y => dA.toTensorRSField ∞ y) x (B x) =
      Tensor0SSpace.toTensorRSSpace (cov0 dA x (B x)) by
        exact tensorRSCovariantDerivative_eq_toRS0_tensor0SCovariantDerivative (I := I) (M := M)
          (leviCivitaConnection (I := I) g) dA x (B x)]
  rw [show covRS (fun y => A.toTensorRSField ∞ y) x
        ((leviCivitaConnection (I := I) g).toFun B x (B x)) =
      Tensor0SSpace.toTensorRSSpace
        (cov0 A x ((leviCivitaConnection (I := I) g).toFun B x (B x))) by
        exact tensorRSCovariantDerivative_eq_toRS0_tensor0SCovariantDerivative (I := I) (M := M)
          (leviCivitaConnection (I := I) g) A x
          ((leviCivitaConnection (I := I) g).toFun B x (B x))]
  rw [← harg]
  apply ContinuousLinearMap.ext
  intro c
  rw [sub_apply, Tensor0SSpace.toRS0_apply,
    Tensor0SSpace.toRS0_apply, Tensor0SSpace.toRS0_apply, smul_sub]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem rawLap_scalar
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    rawTensorConnLap (I := I) g 0 0
        (fun y : M =>
          (Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞ y) x =
      Tensor0SSpace.toTensorRSSpace
        ((Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
          (laplacian (I := I) (leviCivitaConnection (I := I) g) g f x)) := by
  classical
  let A : Coordinates.Field.Tensor0SField ∞ 0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection (I := I) g) ∞ := by
    simpa [leviCivitaConnection] using
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  let Hess := hessianSec (I := I) (leviCivitaConnection (I := I) g) hcov f hf
  change rawTensorConnLap (I := I) g 0 0
      (fun y : M => A.toTensorRSField ∞ y) x = _
  rw [rawTensorConnLap_eq_toRS0_sum_tensor0SCovariantDerivative (I := I) (M := M) g A x]
  apply congrArg Tensor0SSpace.toTensorRSSpace
  apply (Connection.Realization.Tensor0SBridge.tensor0Iso I M x).injective
  rw [map_sum, ContinuousLinearEquiv.apply_symm_apply]
  calc
    ∑ i : Fin (Module.finrank ℝ E),
        Connection.Realization.Tensor0SBridge.tensor0Iso I M x
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0
                (leviCivitaConnection (I := I) g)
                (cov0SAlong (leviCivitaConnection (I := I) g)
                  ⟨smoothOrthoFrame (I := I) g x i,
                    DifferentialGeometry.Geometry.Connection.smoothOrthoFrame_smooth (I := I) g x i⟩ A)
                x (smoothOrthoFrame (I := I) g x i x) -
            TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0
                (leviCivitaConnection (I := I) g) A x
                ((leviCivitaConnection (I := I) g).toFun
                  (smoothOrthoFrame (I := I) g x i) x
                  (smoothOrthoFrame (I := I) g x i x))) =
      ∑ i : Fin (Module.finrank ℝ E),
        Hess x (vec2 (I := I)
          (smoothOrthoFrame (I := I) g x i x)
          (smoothOrthoFrame (I := I) g x i x)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simpa [A, Hess] using
          (cov0_diag_hess (I := I) (M := M) g hcov hf
            ⟨smoothOrthoFrame (I := I) g x i,
              DifferentialGeometry.Geometry.Connection.smoothOrthoFrame_smooth (I := I) g x i⟩ x)
    _ = scalarLapTraceAt (I := I) g (Hess x) := by
      let basis := orthoFrameBasis (I := I) (M := M) g x
      have horth : ∀ i j : Fin (Module.finrank ℝ E),
          g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
        intro i j
        rw [orthoBasis_apply, orthoBasis_apply]
        exact smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
      have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ E))) := by
        intro i j
        constructor <;> simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, horth]
      rw [scalarLapTraceAt,
        metricTracePair0SAt_eq_sum_basis (I := I) g basis
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ E))) hinv]
      simp only [basis, orthoBasis_apply]
      symm
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
      · intro j _ hji
        rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric,
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne (fun h => hji h.symm), zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    _ = laplacian (I := I) (leviCivitaConnection (I := I) g) g f x := by
      have hmc : IsMetricCompatible (I := I) (leviCivitaConnection (I := I) g) g := by
        simpa [leviCivitaConnection] using
          (leviCivitaConnection_isMetricCompatible (I := I) g)
      have hreal := scalarLap_smooth (I := I) (M := M)
        (leviCivitaConnection (I := I) g) hcov g hmc f hf (x := x)
      simpa [Hess] using
        (ScalarLaplacianRealizesTraceAt.eq_trace
          (I := I) (leviCivitaConnection (I := I) g) g f (Hess x) hreal).symm

end Connection
end Geometry
end DifferentialGeometry

end

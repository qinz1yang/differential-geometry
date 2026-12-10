module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.Smooth
public import DifferentialGeometry.Geometry.Connection.TensorNabla.InducedConnection
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field
import all DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section


noncomputable section

set_option autoImplicit false

open Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Connection
open scoped BigOperators Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type _} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type _} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CovariantDerivative

omit [FiniteDimensional ℝ E] in
private theorem connectionRiemannCurvatureField_tangentConst_add_first
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (X₁ X₂ Y Z : TangentSpace I x) :
    connectionRiemannCurvatureField cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (X₁ + X₂)))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x =
      connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X₁))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x +
        connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X₂))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x := by
  let X₁c : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X₁)
  let X₂c : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X₂)
  let Yc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y)
  let Zc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)
  have hX₁ : MDiffAt (T% X₁c) x := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x X₁
  have hX₂ : MDiffAt (T% X₂c) x := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x X₂
  have hZX₁ : MDiffAt (T% (fun p : M => (cov Zc p) (X₁c p))) x := by
    simpa [X₁c, Zc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z X₁
  have hZX₂ : MDiffAt (T% (fun p : M => (cov Zc p) (X₂c p))) x := by
    simpa [X₂c, Zc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z X₂
  have hmid :
      (fun p : M => (cov Zc p) ((X₁c + X₂c) p)) =
        (fun p : M => (cov Zc p) (X₁c p)) +
          (fun p : M => (cov Zc p) (X₂c p)) := by
    funext p
    simp [Pi.add_apply, map_add]
  rw [map_add, TensorNabla.tangentConstInChart_add]
  change
    connectionRiemannCurvatureField cov (X₁c + X₂c) Yc Zc x =
      connectionRiemannCurvatureField cov X₁c Yc Zc x +
        connectionRiemannCurvatureField cov X₂c Yc Zc x
  unfold connectionRiemannCurvatureField
  rw [hmid]
  rw [cov.isCovariantDerivativeOnUniv.add hZX₁ hZX₂]
  rw [VectorField.mlieBracket_add_left (I := I) hX₁ hX₂]
  simp [Pi.add_apply, map_add]
  module

omit [FiniteDimensional ℝ E] in
private theorem connectionRiemannCurvatureField_tangentConst_smul_first
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (a : Real) (X Y Z : TangentSpace I x) :
    connectionRiemannCurvatureField cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (a • X)))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x =
      a • connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x := by
  let Xc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)
  let Yc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y)
  let Zc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)
  have hX : MDiffAt (T% Xc) x := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x X
  have hZX : MDiffAt (T% (fun p : M => (cov Zc p) (Xc p))) x := by
    simpa [Xc, Zc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z X
  have hmid :
      (fun p : M => (cov Zc p) ((a • Xc) p)) =
        a • (fun p : M => (cov Zc p) (Xc p)) := by
    funext p
    simp [Pi.smul_apply, map_smul]
  rw [map_smul, TensorNabla.tangentConstInChart_smul]
  change
    connectionRiemannCurvatureField cov (a • Xc) Yc Zc x =
      a • connectionRiemannCurvatureField cov Xc Yc Zc x
  unfold connectionRiemannCurvatureField
  rw [hmid]
  rw [cov.isCovariantDerivativeOnUniv.smul_const a hZX]
  rw [VectorField.mlieBracket_const_smul_left (I := I) (c := a) hX]
  simp [Pi.smul_apply, map_smul]
  module

omit [FiniteDimensional ℝ E] in
private theorem connectionRiemannCurvatureField_tangentConst_add_second
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (X Y₁ Y₂ Z : TangentSpace I x) :
    connectionRiemannCurvatureField cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (Y₁ + Y₂)))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x =
      connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y₁))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x +
        connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y₂))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x := by
  let Xc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)
  let Y₁c : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y₁)
  let Y₂c : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y₂)
  let Zc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)
  have hY₁ : MDiffAt (T% Y₁c) x := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x Y₁
  have hY₂ : MDiffAt (T% Y₂c) x := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x Y₂
  have hZY₁ : MDiffAt (T% (fun p : M => (cov Zc p) (Y₁c p))) x := by
    simpa [Y₁c, Zc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z Y₁
  have hZY₂ : MDiffAt (T% (fun p : M => (cov Zc p) (Y₂c p))) x := by
    simpa [Y₂c, Zc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z Y₂
  have hmid :
      (fun p : M => (cov Zc p) ((Y₁c + Y₂c) p)) =
        (fun p : M => (cov Zc p) (Y₁c p)) +
          (fun p : M => (cov Zc p) (Y₂c p)) := by
    funext p
    simp [Pi.add_apply, map_add]
  rw [map_add, TensorNabla.tangentConstInChart_add]
  change
    connectionRiemannCurvatureField cov Xc (Y₁c + Y₂c) Zc x =
      connectionRiemannCurvatureField cov Xc Y₁c Zc x +
        connectionRiemannCurvatureField cov Xc Y₂c Zc x
  unfold connectionRiemannCurvatureField
  rw [hmid]
  rw [cov.isCovariantDerivativeOnUniv.add hZY₁ hZY₂]
  rw [VectorField.mlieBracket_add_right (I := I) hY₁ hY₂]
  simp [Pi.add_apply, map_add]
  module

omit [FiniteDimensional ℝ E] in
private theorem connectionRiemannCurvatureField_tangentConst_smul_second
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (a : Real) (X Y Z : TangentSpace I x) :
    connectionRiemannCurvatureField cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (a • Y)))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x =
      a • connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x := by
  let Xc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)
  let Yc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y)
  let Zc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)
  have hY : MDiffAt (T% Yc) x := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x Y
  have hZY : MDiffAt (T% (fun p : M => (cov Zc p) (Yc p))) x := by
    simpa [Yc, Zc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z Y
  have hmid :
      (fun p : M => (cov Zc p) ((a • Yc) p)) =
        a • (fun p : M => (cov Zc p) (Yc p)) := by
    funext p
    simp [Pi.smul_apply, map_smul]
  rw [map_smul, TensorNabla.tangentConstInChart_smul]
  change
    connectionRiemannCurvatureField cov Xc (a • Yc) Zc x =
      a • connectionRiemannCurvatureField cov Xc Yc Zc x
  unfold connectionRiemannCurvatureField
  rw [hmid]
  rw [cov.isCovariantDerivativeOnUniv.smul_const a hZY]
  rw [VectorField.mlieBracket_const_smul_right (I := I) (c := a) hY]
  simp [Pi.smul_apply, map_smul]
  module

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem connectionRiemannCurvatureField_tangentConst_add_third
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (X Y Z₁ Z₂ : TangentSpace I x) :
    connectionRiemannCurvatureField cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (Z₁ + Z₂))) x =
      connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z₁)) x +
        connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z₂)) x := by
  let Xc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)
  let Yc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y)
  let Z₁c : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z₁)
  let Z₂c : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z₂)
  let Z₁₂c : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (Z₁ + Z₂))
  have hZ₁ : MDiffAt (T% Z₁c) x := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x Z₁
  have hZ₂ : MDiffAt (T% Z₂c) x := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x Z₂
  have hZ₁₂Y : MDiffAt (T% (fun p : M => (cov Z₁₂c p) (Yc p))) x := by
    simpa [Z₁₂c, Yc] using
      cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x (Z₁ + Z₂) Y
  have hZ₁Y : MDiffAt (T% (fun p : M => (cov Z₁c p) (Yc p))) x := by
    simpa [Z₁c, Yc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z₁ Y
  have hZ₂Y : MDiffAt (T% (fun p : M => (cov Z₂c p) (Yc p))) x := by
    simpa [Z₂c, Yc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z₂ Y
  have hZ₁₂X : MDiffAt (T% (fun p : M => (cov Z₁₂c p) (Xc p))) x := by
    simpa [Z₁₂c, Xc] using
      cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x (Z₁ + Z₂) X
  have hZ₁X : MDiffAt (T% (fun p : M => (cov Z₁c p) (Xc p))) x := by
    simpa [Z₁c, Xc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z₁ X
  have hZ₂X : MDiffAt (T% (fun p : M => (cov Z₂c p) (Xc p))) x := by
    simpa [Z₂c, Xc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z₂ X
  have hsumY :
      MDiffAt
        (T% ((fun p : M => (cov Z₁c p) (Yc p)) +
          fun p : M => (cov Z₂c p) (Yc p))) x :=
    mdifferentiableAt_add_section hZ₁Y hZ₂Y
  have hsumX :
      MDiffAt
        (T% ((fun p : M => (cov Z₁c p) (Xc p)) +
          fun p : M => (cov Z₂c p) (Xc p))) x :=
    mdifferentiableAt_add_section hZ₁X hZ₂X
  have hcongrY :
      cov (fun p : M => (cov Z₁₂c p) (Yc p)) x =
        cov ((fun p : M => (cov Z₁c p) (Yc p)) +
          fun p : M => (cov Z₂c p) (Yc p)) x := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hZ₁₂Y hsumY
      (by simp)
      (by
        filter_upwards [cov_tangentConst_add_apply_eventuallyEq
          (I := I) cov x Z₁ Z₂ Y] with p hp
        simpa [Z₁₂c, Z₁c, Z₂c, Yc] using hp)
  have hcongrX :
      cov (fun p : M => (cov Z₁₂c p) (Xc p)) x =
        cov ((fun p : M => (cov Z₁c p) (Xc p)) +
          fun p : M => (cov Z₂c p) (Xc p)) x := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hZ₁₂X hsumX
      (by simp)
      (by
        filter_upwards [cov_tangentConst_add_apply_eventuallyEq
          (I := I) cov x Z₁ Z₂ X] with p hp
        simpa [Z₁₂c, Z₁c, Z₂c, Xc] using hp)
  change
    connectionRiemannCurvatureField cov Xc Yc Z₁₂c x =
      connectionRiemannCurvatureField cov Xc Yc Z₁c x +
        connectionRiemannCurvatureField cov Xc Yc Z₂c x
  unfold connectionRiemannCurvatureField
  rw [hcongrY, hcongrX]
  rw [show Z₁₂c = Z₁c + Z₂c by
    simp only [Z₁₂c, Z₁c, Z₂c]
    rw [map_add, TensorNabla.tangentConstInChart_add]]
  rw [cov.isCovariantDerivativeOnUniv.add hZ₁Y hZ₂Y]
  rw [cov.isCovariantDerivativeOnUniv.add hZ₁X hZ₂X]
  rw [cov.isCovariantDerivativeOnUniv.add hZ₁ hZ₂]
  simp
  module

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem connectionRiemannCurvatureField_tangentConst_smul_third
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (a : Real) (X Y Z : TangentSpace I x) :
    connectionRiemannCurvatureField cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (a • Z))) x =
      a • connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x := by
  let Xc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)
  let Yc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y)
  let Zc : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)
  let Za : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (a • Z))
  have hZ : MDiffAt (T% Zc) x := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x Z
  have hZaY : MDiffAt (T% (fun p : M => (cov Za p) (Yc p))) x := by
    simpa [Za, Yc] using
      cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x (a • Z) Y
  have hZY : MDiffAt (T% (fun p : M => (cov Zc p) (Yc p))) x := by
    simpa [Zc, Yc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z Y
  have hZaX : MDiffAt (T% (fun p : M => (cov Za p) (Xc p))) x := by
    simpa [Za, Xc] using
      cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x (a • Z) X
  have hZX : MDiffAt (T% (fun p : M => (cov Zc p) (Xc p))) x := by
    simpa [Zc, Xc] using cov_tangentConst_apply_mdiffAt_self (I := I) cov hcov x Z X
  have hsmulY :
      MDiffAt (T% (a • fun p : M => (cov Zc p) (Yc p))) x :=
    mdifferentiableAt_const.smul_section hZY
  have hsmulX :
      MDiffAt (T% (a • fun p : M => (cov Zc p) (Xc p))) x :=
    mdifferentiableAt_const.smul_section hZX
  have hcongrY :
      cov (fun p : M => (cov Za p) (Yc p)) x =
        cov (a • fun p : M => (cov Zc p) (Yc p)) x := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hZaY hsmulY
      (by simp)
      (by
        filter_upwards [cov_tangentConst_smul_apply_eventuallyEq
          (I := I) cov x a Z Y] with p hp
        simpa [Za, Zc, Yc] using hp)
  have hcongrX :
      cov (fun p : M => (cov Za p) (Xc p)) x =
        cov (a • fun p : M => (cov Zc p) (Xc p)) x := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hZaX hsmulX
      (by simp)
      (by
        filter_upwards [cov_tangentConst_smul_apply_eventuallyEq
          (I := I) cov x a Z X] with p hp
        simpa [Za, Zc, Xc] using hp)
  change
    connectionRiemannCurvatureField cov Xc Yc Za x =
      a • connectionRiemannCurvatureField cov Xc Yc Zc x
  unfold connectionRiemannCurvatureField
  rw [hcongrY, hcongrX]
  rw [show Za = a • Zc by
    simp only [Za, Zc]
    rw [map_smul, TensorNabla.tangentConstInChart_smul]]
  rw [cov.isCovariantDerivativeOnUniv.smul_const a hZY]
  rw [cov.isCovariantDerivativeOnUniv.smul_const a hZX]
  rw [cov.isCovariantDerivativeOnUniv.smul_const a hZ]
  simp
  module

noncomputable def riemannCurvatureCotangent
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M)
    (α : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y : TangentSpace I x) :
    TangentSpace I x →L[Real] Real :=
  let _ : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  LinearMap.toContinuousLinearMap
    { toFun := fun Z =>
        cotangentToDual α
          (connectionRiemannCurvatureField cov
            (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
            (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x)
      map_add' := by
        intro Z₁ Z₂
        change
          cotangentToDual α
              (connectionRiemannCurvatureField cov
                (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
                (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (Z₁ + Z₂))) x) =
            cotangentToDual α
                (connectionRiemannCurvatureField cov
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z₁)) x) +
              cotangentToDual α
                (connectionRiemannCurvatureField cov
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z₂)) x)
        rw [connectionRiemannCurvatureField_tangentConst_add_third cov hcov x X Y Z₁ Z₂]
        exact map_add (cotangentToDual α) _ _
      map_smul' := by
        intro a Z
        change
          cotangentToDual α
              (connectionRiemannCurvatureField cov
                (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
                (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (a • Z))) x) =
            a • cotangentToDual α
              (connectionRiemannCurvatureField cov
                (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
                (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x)
        rw [connectionRiemannCurvatureField_tangentConst_smul_third cov hcov x a X Y Z]
        exact map_smul (cotangentToDual α) a _ }

noncomputable def riemannCurvatureCotangentForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M)
    (α : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X : TangentSpace I x) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ :=
  ContinuousLinearMap.uncurryLeft
    (𝕜 := Real) (n := 1) (Ei := fun _ : Fin 2 => TangentSpace I x) (G := Real)
    (LinearMap.toContinuousLinearMap
      { toFun := fun Y =>
          (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
            (riemannCurvatureCotangent cov hcov x α X Y)
        map_add' := by
          intro Y₁ Y₂
          apply (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).injective
          ext Z
          change
            cotangentToDual α
                (connectionRiemannCurvatureField cov
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (Y₁ + Y₂)))
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x) =
              cotangentToDual α
                  (connectionRiemannCurvatureField cov
                    (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y₁))
                    (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x) +
                cotangentToDual α
                  (connectionRiemannCurvatureField cov
                    (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y₂))
                    (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x)
          rw [connectionRiemannCurvatureField_tangentConst_add_second cov hcov x X Y₁ Y₂ Z]
          exact map_add (cotangentToDual α) _ _
        map_smul' := by
          intro a Y
          apply (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).injective
          ext Z
          change
            cotangentToDual α
                (connectionRiemannCurvatureField cov
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (a • Y)))
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x) =
              a • cotangentToDual α
                (connectionRiemannCurvatureField cov
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
                  (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x)
          rw [connectionRiemannCurvatureField_tangentConst_smul_second cov hcov x a X Y Z]
          exact map_smul (cotangentToDual α) a _ })

@[simp] private theorem riemannCurvatureCotangentForm_apply_vec2
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M)
    (α : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y Z : TangentSpace I x) :
  riemannCurvatureCotangentForm cov hcov x α X (vec2 Y Z) =
      cotangentToDual α
        (connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x) := by
  unfold riemannCurvatureCotangentForm
  rw [ContinuousLinearMap.uncurryLeft_apply]
  change
    ((continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
      (riemannCurvatureCotangent cov hcov x α X Y))
      (fun i : Fin 1 => vec2 Y Z i.succ) =
    cotangentToDual α
      (connectionRiemannCurvatureField cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x)
  rw [show (fun i : Fin 1 => vec2 Y Z i.succ) = fun _ : Fin 1 => Z by
    funext i
    fin_cases i
    simp [vec2]]
  rfl

noncomputable def riemannCurvatureModel
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M)
    (α : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace I x) ℝ :=
  ContinuousLinearMap.uncurryLeft
    (𝕜 := Real) (n := 2) (Ei := fun _ : Fin 3 => TangentSpace I x) (G := Real)
    (LinearMap.toContinuousLinearMap
      { toFun := fun X => riemannCurvatureCotangentForm cov hcov x α X
        map_add' := by
          intro X₁ X₂
          apply ContinuousMultilinearMap.ext
          intro v
          have hv : v = vec2 (v 0) (v 1) := by
            funext i
            fin_cases i <;> simp [vec2]
          rw [hv]
          simp only [riemannCurvatureCotangentForm_apply_vec2]
          rw [connectionRiemannCurvatureField_tangentConst_add_first cov hcov x X₁ X₂ (v 0) (v 1)]
          exact map_add (cotangentToDual α) _ _
        map_smul' := by
          intro a X
          apply ContinuousMultilinearMap.ext
          intro v
          have hv : v = vec2 (v 0) (v 1) := by
            funext i
            fin_cases i <;> simp [vec2]
          rw [hv]
          simp only [riemannCurvatureCotangentForm_apply_vec2]
          rw [connectionRiemannCurvatureField_tangentConst_smul_first cov hcov x a X (v 0) (v 1)]
          exact map_smul (cotangentToDual α) a _ })

noncomputable def riemannCurvatureAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M) :
    Tensor13At (I := I) (M := M) x :=
  TensorField.TensorRSSpace.ofModel (I := I) (x := x)
    (LinearMap.toContinuousLinearMap
    { toFun := fun α =>
        riemannCurvatureModel cov hcov x
          (TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) α)
      map_add' := by
        intro α β
        apply ContinuousMultilinearMap.ext
        intro v
        let R := connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (v 0))) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (v 1)))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (v 2))) x
        change cotangentToDual (I := I)
            (TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) (α + β)) R =
          cotangentToDual (I := I)
              (TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) α) R +
            cotangentToDual (I := I)
              (TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) β) R
        have hαβ :
            TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) (α + β) =
              TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) α +
                TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) β := by
          exact map_add
            (TensorField.tensor0SSpaceContinuousLinearEquiv (𝕜 := Real) (E := E) (H := H)
              (I := I) (M := M) 1 x).symm α β
        rw [hαβ]
        rfl
      map_smul' := by
        intro c α
        apply ContinuousMultilinearMap.ext
        intro v
        let R := connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (v 0))) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (v 1)))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (v 2))) x
        change cotangentToDual (I := I)
            (TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) (c • α)) R =
          c • cotangentToDual (I := I)
            (TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) α) R
        have hα :
            TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) (c • α) =
              c • TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (I := I) (x := x) α := by
          exact map_smul
            (TensorField.tensor0SSpaceContinuousLinearEquiv (𝕜 := Real) (E := E) (H := H)
              (I := I) (M := M) 1 x).symm c α
        rw [hα]
        rfl })

noncomputable def tangentFlatCotangentModelCLM
    (g : SmoothRiemannianMetric I M) (x : M) :
    E →L[Real] ContinuousMultilinearMap Real (fun _ : Fin 1 => E) Real :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W =>
        (continuousMultilinearCurryFin1 Real E Real).symm
          (LinearMap.toContinuousLinearMap ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) W))
      map_add' := by
        intro W W'
        apply (continuousMultilinearCurryFin1 Real E Real).injective
        ext V
        change
          ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (W + W')) V =
            (((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) W) +
              ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) W')) V
        exact congrArg (fun L : Module.Dual Real (TangentSpace I x) => L V)
          ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x).map_add W W')
      map_smul' := by
        intro c W
        apply (continuousMultilinearCurryFin1 Real E Real).injective
        ext V
        change
          ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (c • W)) V =
            (c • ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) W)) V
        exact congrArg (fun L : Module.Dual Real (TangentSpace I x) => L V)
          ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x).map_smul c W) }

noncomputable def riemannCurvature04At
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M) :
    Tensor04At (I := I) (M := M) x :=
  tensor04StandardOfOutAt (I := I) (M := M)
    (TensorField.Tensor0SSpace.ofModel (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (ContinuousLinearMap.uncurryLeft
        (𝕜 := Real) (n := 3) (Ei := fun _ : Fin 4 => E) (G := Real)
        (((TensorField.TensorRSSpace.toModel (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (riemannCurvatureAt cov hcov x)).comp
          (tangentFlatCotangentModelCLM (I := I) g x)) :
          E →L[Real] ContinuousMultilinearMap Real (fun _ : Fin 3 => E) Real)))

noncomputable def ricciCurvatureAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  ricciFromRm13At (riemannCurvatureAt cov hcov x)

end CovariantDerivative

end DifferentialGeometry.Geometry.Curvature

module

public import DifferentialGeometry.Geometry.Curvature.Components.Basic
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Curvature
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric

@[expose] public section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}

def OrthonormalBasisAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) : Prop :=
  forall i j : Fin 3, g.inner x (basis i) (basis j) = delta3 i j

def standardRmCompAt
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (i j k l : Fin 3) : Real :=
  rm04CompAt (I := I) basis Rm04 i j k l

def RicciSymAt
    (Ric : Tensor02At (I := I) (M := M) x) : Prop :=
  forall X Y : TangentSpace I x,
    Ric (vec2 X Y) = Ric (vec2 Y X)

def RicciNonnegAt
    (Ric : Tensor02At (I := I) (M := M) x) : Prop :=
  forall X : TangentSpace I x, 0 <= Ric (vec2 X X)

def ricciCovAt
    (Ric : Tensor02At (I := I) (M := M) x)
    (X : TangentSpace I x) :
    Module.Dual Real (TangentSpace I x) where
  toFun := fun Y => Ric (vec2 X Y)
  map_add' := by
    intro Y Z
    classical
    let m : Fin 2 -> TangentSpace I x := vec2 X Y
    have hmap := Ric.map_update_add m 1 Y Z
    have hleft :
        Function.update m (1 : Fin 2) (Y + Z) = vec2 X (Y + Z) := by
      funext i
      fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
    have hY : Function.update m (1 : Fin 2) Y = vec2 X Y := by
      funext i
      fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
    have hZ : Function.update m (1 : Fin 2) Z = vec2 X Z := by
      funext i
      fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
    simpa [hleft, hY, hZ] using hmap
  map_smul' := by
    intro c Y
    classical
    let m : Fin 2 -> TangentSpace I x := vec2 X Y
    have hmap := Ric.map_update_smul m 1 c Y
    have hleft :
        Function.update m (1 : Fin 2) (c • Y) = vec2 X (c • Y) := by
      funext i
      fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
    have hY : Function.update m (1 : Fin 2) Y = vec2 X Y := by
      funext i
      fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
    simpa [hleft, hY] using hmap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem ricciCovAt_add
    (Ric : Tensor02At (I := I) (M := M) x)
    (X Y : TangentSpace I x) :
    ricciCovAt (I := I) Ric (X + Y) =
      ricciCovAt (I := I) Ric X + ricciCovAt (I := I) Ric Y := by
  ext Z
  classical
  let m : Fin 2 -> TangentSpace I x := vec2 X Z
  have hmap := Ric.map_update_add m 0 X Y
  have hleft :
      Function.update m (0 : Fin 2) (X + Y) = vec2 (X + Y) Z := by
    funext i
    fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
  have hX : Function.update m (0 : Fin 2) X = vec2 X Z := by
    funext i
    fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
  have hY : Function.update m (0 : Fin 2) Y = vec2 Y Z := by
    funext i
    fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
  simpa [ricciCovAt, hleft, hX, hY] using hmap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem ricciCovAt_smul
    (Ric : Tensor02At (I := I) (M := M) x)
    (c : Real) (X : TangentSpace I x) :
    ricciCovAt (I := I) Ric (c • X) =
      c • ricciCovAt (I := I) Ric X := by
  ext Z
  classical
  let m : Fin 2 -> TangentSpace I x := vec2 X Z
  have hmap := Ric.map_update_smul m 0 c X
  have hleft :
      Function.update m (0 : Fin 2) (c • X) = vec2 (c • X) Z := by
    funext i
    fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
  have hX : Function.update m (0 : Fin 2) X = vec2 X Z := by
    funext i
    fin_cases i <;> simp [m, DifferentialGeometry.Geometry.Curvature.vec2, Function.update]
  simpa [ricciCovAt, hleft, hX] using hmap

def ricciEndAt
    (g : SmoothRiemannianMetric I M)
    (Ric : Tensor02At (I := I) (M := M) x) :
    TangentSpace I x →ₗ[Real] TangentSpace I x where
  toFun := fun X =>
    cotangentSharp (I := I) g x
      (dualToCotangent (I := I) (ricciCovAt (I := I) Ric X))
  map_add' := by
    intro X Y
    change
      cotangentSharpLinear (I := I) g x
          (dualToCotangent (I := I) (ricciCovAt (I := I) Ric (X + Y))) =
        cotangentSharpLinear (I := I) g x
          (dualToCotangent (I := I) (ricciCovAt (I := I) Ric X)) +
          cotangentSharpLinear (I := I) g x
          (dualToCotangent (I := I) (ricciCovAt (I := I) Ric Y))
    rw [ricciCovAt_add (I := I) Ric X Y]
    change
      cotangentSharpLinear (I := I) g x
          (InverseMetric.dualToCotangentLinear (I := I)
            (ricciCovAt (I := I) Ric X + ricciCovAt (I := I) Ric Y)) =
        cotangentSharpLinear (I := I) g x
          (InverseMetric.dualToCotangentLinear (I := I) (ricciCovAt (I := I) Ric X)) +
          cotangentSharpLinear (I := I) g x
          (InverseMetric.dualToCotangentLinear (I := I) (ricciCovAt (I := I) Ric Y))
    rw [map_add, map_add]
  map_smul' := by
    intro c X
    change
      cotangentSharpLinear (I := I) g x
          (dualToCotangent (I := I) (ricciCovAt (I := I) Ric (c • X))) =
        c • cotangentSharpLinear (I := I) g x
          (dualToCotangent (I := I) (ricciCovAt (I := I) Ric X))
    rw [ricciCovAt_smul (I := I) Ric c X]
    change
      cotangentSharpLinear (I := I) g x
          (InverseMetric.dualToCotangentLinear (I := I)
            (c • ricciCovAt (I := I) Ric X)) =
        c • cotangentSharpLinear (I := I) g x
          (InverseMetric.dualToCotangentLinear (I := I) (ricciCovAt (I := I) Ric X))
    rw [map_smul, map_smul]

structure RiemannFromRicci3DTraceDataAt
    (g : SmoothRiemannianMetric I M)
    (Ric : Tensor02At (I := I) (M := M) x)
    (scalar : Real)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) : Prop where
  orthonormal : OrthonormalBasisAt g x basis
  curvature_symmetries :
    AlgebraicCurvatureSymmetries3 (standardRmCompAt basis Rm04)
  ricci_trace : forall i j : Fin 3,
    ricciCompAt (I := I) basis Ric i j =
      standardRicci3 (standardRmCompAt basis Rm04) i j
  scalar_trace :
    scalar = standardScalar3 (standardRmCompAt basis Rm04)
end DifferentialGeometry.Geometry.Curvature

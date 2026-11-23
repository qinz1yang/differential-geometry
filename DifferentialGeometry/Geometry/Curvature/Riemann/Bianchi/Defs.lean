module

public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open scoped _root_.Topology Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def vec5 {x : M} (A B C D F : TangentSpace I x) :
    Fin 5 -> TangentSpace I x :=
  fun i =>
    if i = 0 then A
    else if i = 1 then B
    else if i = 2 then C
    else if i = 3 then D
    else F

def FirstBianchiAt {x : M} (Rm04 : Tensor04At (I := I) (M := M) x) : Prop :=
  ∀ X Y Z W : TangentSpace I x,
    Rm04 (vec4 X Y Z W) + Rm04 (vec4 Y Z X W) + Rm04 (vec4 Z X Y W) = 0

def FirstBianchiSection (Rm04 : Tensor04Section (I := I) (M := M)) : Prop :=
  ∀ x : M, FirstBianchiAt (I := I) (Rm04 x)

def curvCovDerivOpAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X Y Z W :
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) : TangentSpace I x :=
  (cov (fun p : M =>
      connectionRiemannCurvatureField (I := I) cov
        (fun q : M => Y q) (fun q : M => Z q) (fun q : M => W q) p) x)
      (X x) -
    connectionRiemannCurvatureField (I := I) cov
      (fun p : M => (cov (fun q : M => Y q) p) (X p))
      (fun p : M => Z p) (fun p : M => W p) x -
    connectionRiemannCurvatureField (I := I) cov
      (fun p : M => Y p)
      (fun p : M => (cov (fun q : M => Z q) p) (X p))
      (fun p : M => W p) x -
    connectionRiemannCurvatureField (I := I) cov
      (fun p : M => Y p) (fun p : M => Z p)
      (fun p : M => (cov (fun q : M => W q) p) (X p)) x

def curvCommAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X Y Z W :
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) : TangentSpace I x :=
  (cov (fun p : M =>
      connectionRiemannCurvatureField (I := I) cov
        (fun q : M => Y q) (fun q : M => Z q) (fun q : M => W q) p) x)
      (X x) -
    connectionRiemannCurvatureField (I := I) cov
      (fun p : M => Y p) (fun p : M => Z p)
      (fun p : M => (cov (fun q : M => W q) p) (X p)) x

def SecondBianchiAt {x : M}
    (nablaRm04 :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x) :
    Prop :=
  ∀ A X Y Z W : TangentSpace I x,
    nablaRm04 (vec5 A X Y Z W) +
      nablaRm04 (vec5 X Y A Z W) +
        nablaRm04 (vec5 Y A X Z W) = 0

def SecondBianchiSection
    (nablaRm04 : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x) :
    Prop :=
  ∀ x : M, SecondBianchiAt (I := I) (nablaRm04 x)

def ContractedBianchiAt
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nablaRic :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (dScalar :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    Prop :=
  ∀ X : TangentSpace I x,
    (∑ i : Idx, ∑ j : Idx,
      gInv i j * nablaRic (vec3 (basis i) (basis j) X)) =
        (1 / 2 : Real) * dScalar (fun _ : Fin 1 => X)

def ContrBianchiSec
    {Idx : Type*} [Fintype Idx]
    (basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x))
    (gInv : (x : M) -> Idx -> Idx -> Real)
    (nablaRic : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (dScalar : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    Prop :=
  ∀ x : M,
    ContractedBianchiAt (I := I) (basis x) (gInv x) (nablaRic x) (dScalar x)

def DScalarTraceAt
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nablaRic :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (dScalar :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    Prop :=
  ∀ X : TangentSpace I x,
    dScalar (fun _ : Fin 1 => X) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nablaRic (vec3 X (basis i) (basis j))

def DScalarTraceSec
    {Idx : Type*} [Fintype Idx]
    (basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x))
    (gInv : (x : M) -> Idx -> Idx -> Real)
    (nablaRic : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (dScalar : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    Prop :=
  ∀ x : M, DScalarTraceAt (I := I) (basis x) (gInv x) (nablaRic x) (dScalar x)

def NablaRicTraceAt
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nablaRm04 :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x)
    (nablaRic :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Prop :=
  ∀ A B C : TangentSpace I x,
    nablaRic (vec3 A B C) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nablaRm04 (vec5 A (basis i) B C (basis j))

def NablaRicTraceSec
    {Idx : Type*} [Fintype Idx]
    (basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x))
    (gInv : (x : M) -> Idx -> Idx -> Real)
    (nablaRm04 : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x)
    (nablaRic : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Prop :=
  ∀ x : M, NablaRicTraceAt (I := I) (basis x) (gInv x) (nablaRm04 x) (nablaRic x)

def NablaRicSymmAt
    {x : M}
    (nablaRic :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Prop :=
  ∀ A B C : TangentSpace I x,
    nablaRic (vec3 A B C) = nablaRic (vec3 A C B)

def NablaRicSymmSec
    (nablaRic : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Prop :=
  ∀ x : M, NablaRicSymmAt (I := I) (nablaRic x)

def NablaRmSymmAt
    {x : M}
    (nablaRm04 :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x) :
    Prop :=
  (∀ A X Y Z W : TangentSpace I x,
      nablaRm04 (vec5 A X Y Z W) = -nablaRm04 (vec5 A X Y W Z)) ∧
    (∀ A X Y Z W : TangentSpace I x,
      nablaRm04 (vec5 A Y X Z W) = -nablaRm04 (vec5 A X Y Z W)) ∧
      ∀ A X Y Z W : TangentSpace I x,
        nablaRm04 (vec5 A X Y Z W) = nablaRm04 (vec5 A Z W X Y)

def NablaRmSymmSec
    (nablaRm04 : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x) :
    Prop :=
  ∀ x : M, NablaRmSymmAt (I := I) (nablaRm04 x)

def ContractedBianchiOfSecondAt
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nablaRm04 :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x)
    (nablaRic :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (dScalar :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    Prop :=
  SecondBianchiAt (I := I) nablaRm04 ->
    ContractedBianchiAt (I := I) basis gInv nablaRic dScalar

def ContrOfSecondSec
    {Idx : Type*} [Fintype Idx]
    (basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x))
    (gInv : (x : M) -> Idx -> Idx -> Real)
    (nablaRm04 : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x)
    (nablaRic : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (dScalar : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    Prop :=
  ∀ x : M,
    ContractedBianchiOfSecondAt (I := I) (basis x) (gInv x)
      (nablaRm04 x) (nablaRic x) (dScalar x)

end DifferentialGeometry.Geometry.Curvature

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Tactic
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Geometry.Curvature.Algebraic.Tensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.TensorField.Algebra.Product

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle
open DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

def twoFormTensorAt {x : M}
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    Tensor0SSpace 2 I x :=
  a.toContinuousMultilinearMap

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] [IsManifold I ∞ M] in
@[simp] theorem twoFormTensorAt_apply {x : M}
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real)
    (v : Fin 2 -> TangentSpace I x) :
    twoFormTensorAt (I := I) a v = a v :=
  rfl

def curvatureOperatorPairingAt (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) : Real :=
  -(1 / 2 : Real) * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x)
    (Tensor0SSpace.product (twoFormTensorAt (I := I) a) (twoFormTensorAt (I := I) b))

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] in
private theorem twoFormTensorProduct_zero_left {x : M}
    (b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    Tensor0SSpace.product (twoFormTensorAt (I := I)
        (0 : TangentSpace I x [⋀^Fin 2]→L[Real] Real))
        (twoFormTensorAt (I := I) b) = 0 := by
  apply tensor0SSpace_ext 4 x
  intro v
  rw [Tensor0SSpace.product_apply]
  change (0 : TangentSpace I x [⋀^Fin 2]→L[Real] Real)
      (v ∘ Fin.castAdd 2) * b (v ∘ Fin.natAdd 2) = 0
  simp

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] in
private theorem twoFormTensorProduct_add_left {x : M}
    (a b c : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    Tensor0SSpace.product (twoFormTensorAt (I := I) (a + b))
        (twoFormTensorAt (I := I) c) =
      Tensor0SSpace.product (twoFormTensorAt (I := I) a) (twoFormTensorAt (I := I) c) +
        Tensor0SSpace.product (twoFormTensorAt (I := I) b) (twoFormTensorAt (I := I) c) := by
  apply tensor0SSpace_ext 4 x
  intro v
  rw [Tensor0SSpace.product_apply]
  change (a + b) (v ∘ Fin.castAdd 2) * c (v ∘ Fin.natAdd 2) = _
  rw [ContinuousAlternatingMap.add_apply, add_apply, Tensor0SSpace.product_apply,
    Tensor0SSpace.product_apply]
  change (a (v ∘ Fin.castAdd 2) + b (v ∘ Fin.castAdd 2)) *
      c (v ∘ Fin.natAdd 2) =
    a (v ∘ Fin.castAdd 2) * c (v ∘ Fin.natAdd 2) +
      b (v ∘ Fin.castAdd 2) * c (v ∘ Fin.natAdd 2)
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] in
private theorem twoFormTensorProduct_smul_left {x : M}
    (c : Real) (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    Tensor0SSpace.product (twoFormTensorAt (I := I) (c • a))
        (twoFormTensorAt (I := I) b) =
      c • Tensor0SSpace.product (twoFormTensorAt (I := I) a)
        (twoFormTensorAt (I := I) b) := by
  apply tensor0SSpace_ext 4 x
  intro v
  rw [Tensor0SSpace.product_apply]
  change (c • a) (v ∘ Fin.castAdd 2) * b (v ∘ Fin.natAdd 2) = _
  rw [Tensor0SSpace.smul_apply, Tensor0SSpace.product_apply]
  change (c * a (v ∘ Fin.castAdd 2)) * b (v ∘ Fin.natAdd 2) =
    c * (a (v ∘ Fin.castAdd 2) * b (v ∘ Fin.natAdd 2))
  ring

omit [CompleteSpace E] [T2Space M] in
@[simp] theorem curvatureOperatorPairingAt_zero_left
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingAt (I := I) g x A 0 b = 0 := by
  rw [curvatureOperatorPairingAt, twoFormTensorProduct_zero_left]
  simp [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner]

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorPairingAt_add_left
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a b c : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingAt (I := I) g x A (a + b) c =
      curvatureOperatorPairingAt (I := I) g x A a c +
        curvatureOperatorPairingAt (I := I) g x A b c := by
  rw [curvatureOperatorPairingAt, twoFormTensorProduct_add_left, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_add_right]
  unfold curvatureOperatorPairingAt
  ring

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorPairingAt_smul_left
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (c : Real) (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingAt (I := I) g x A (c • a) b =
      c * curvatureOperatorPairingAt (I := I) g x A a b := by
  rw [curvatureOperatorPairingAt, twoFormTensorProduct_smul_left]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right]
  unfold curvatureOperatorPairingAt
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] in
private theorem twoFormTensorProduct_zero_right {x : M}
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    Tensor0SSpace.product (twoFormTensorAt (I := I) a)
        (twoFormTensorAt (I := I)
          (0 : TangentSpace I x [⋀^Fin 2]→L[Real] Real)) = 0 := by
  apply tensor0SSpace_ext 4 x
  intro v
  rw [Tensor0SSpace.product_apply]
  change a (v ∘ Fin.castAdd 2) *
      (0 : TangentSpace I x [⋀^Fin 2]→L[Real] Real) (v ∘ Fin.natAdd 2) = 0
  simp

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] in
private theorem twoFormTensorProduct_add_right {x : M}
    (a b c : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    Tensor0SSpace.product (twoFormTensorAt (I := I) a)
        (twoFormTensorAt (I := I) (b + c)) =
      Tensor0SSpace.product (twoFormTensorAt (I := I) a) (twoFormTensorAt (I := I) b) +
        Tensor0SSpace.product (twoFormTensorAt (I := I) a) (twoFormTensorAt (I := I) c) := by
  apply tensor0SSpace_ext 4 x
  intro v
  rw [Tensor0SSpace.product_apply]
  change a (v ∘ Fin.castAdd 2) * (b + c) (v ∘ Fin.natAdd 2) = _
  rw [ContinuousAlternatingMap.add_apply, add_apply, Tensor0SSpace.product_apply,
    Tensor0SSpace.product_apply]
  change a (v ∘ Fin.castAdd 2) *
      (b (v ∘ Fin.natAdd 2) + c (v ∘ Fin.natAdd 2)) =
    a (v ∘ Fin.castAdd 2) * b (v ∘ Fin.natAdd 2) +
      a (v ∘ Fin.castAdd 2) * c (v ∘ Fin.natAdd 2)
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] in
private theorem twoFormTensorProduct_smul_right {x : M}
    (c : Real) (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    Tensor0SSpace.product (twoFormTensorAt (I := I) a)
        (twoFormTensorAt (I := I) (c • b)) =
      c • Tensor0SSpace.product (twoFormTensorAt (I := I) a)
        (twoFormTensorAt (I := I) b) := by
  apply tensor0SSpace_ext 4 x
  intro v
  rw [Tensor0SSpace.product_apply]
  change a (v ∘ Fin.castAdd 2) * (c • b) (v ∘ Fin.natAdd 2) = _
  rw [Tensor0SSpace.smul_apply, Tensor0SSpace.product_apply]
  change a (v ∘ Fin.castAdd 2) * (c * b (v ∘ Fin.natAdd 2)) =
    c * (a (v ∘ Fin.castAdd 2) * b (v ∘ Fin.natAdd 2))
  ring

omit [CompleteSpace E] [T2Space M] in
@[simp] theorem curvatureOperatorPairingAt_zero_right
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingAt (I := I) g x A a 0 = 0 := by
  rw [curvatureOperatorPairingAt, twoFormTensorProduct_zero_right]
  simp [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner]

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorPairingAt_add_right
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a b c : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingAt (I := I) g x A a (b + c) =
      curvatureOperatorPairingAt (I := I) g x A a b +
        curvatureOperatorPairingAt (I := I) g x A a c := by
  rw [curvatureOperatorPairingAt, twoFormTensorProduct_add_right, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_add_right]
  unfold curvatureOperatorPairingAt
  ring

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorPairingAt_smul_right
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (c : Real) (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingAt (I := I) g x A a (c • b) =
      c * curvatureOperatorPairingAt (I := I) g x A a b := by
  rw [curvatureOperatorPairingAt, twoFormTensorProduct_smul_right]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right]
  unfold curvatureOperatorPairingAt
  ring

def curvatureOperatorPairingRightAt (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    (TangentSpace I x [⋀^Fin 2]→L[Real] Real) →ₗ[Real] Real where
  toFun := curvatureOperatorPairingAt (I := I) g x A a
  map_add' := curvatureOperatorPairingAt_add_right (I := I) g x A a
  map_smul' := by
    intro c b
    simpa [smul_eq_mul] using curvatureOperatorPairingAt_smul_right
      (I := I) g x A c a b

omit [CompleteSpace E] [T2Space M] in
@[simp] theorem curvatureOperatorPairingRightAt_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingRightAt (I := I) g x A a b =
      curvatureOperatorPairingAt (I := I) g x A a b :=
  rfl

def curvatureOperatorKernelAt (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    Submodule Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real) where
  carrier := {a | ∀ b, curvatureOperatorPairingAt (I := I) g x A a b = 0}
  zero_mem' := curvatureOperatorPairingAt_zero_left (I := I) g x A
  add_mem' := by
    intro a b ha hb c
    rw [curvatureOperatorPairingAt_add_left, ha c, hb c, add_zero]
  smul_mem' := by
    intro c a ha b
    rw [curvatureOperatorPairingAt_smul_left, ha b, mul_zero]

omit [CompleteSpace E] [T2Space M] in
@[simp] theorem curvatureOperatorKernelAt_zero
    (g : SmoothRiemannianMetric I M) (x : M) :
    curvatureOperatorKernelAt (I := I) g x
        (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) = ⊤ := by
  ext a
  simp only [Submodule.mem_top, iff_true]
  intro b
  simp [curvatureOperatorPairingAt, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner]

end DifferentialGeometry.Geometry.Curvature

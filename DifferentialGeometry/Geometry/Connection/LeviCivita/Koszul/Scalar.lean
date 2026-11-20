module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Defs
public import DifferentialGeometry.Geometry.Connection.TensorNabla.ChartConstantTangent
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.Tangent
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Connection

noncomputable section

open _root_.Bundle Filter
open scoped Bundle Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tangentConstInChart_eq_extend_of_mem
    (x : M) (v : TangentSpace I x) {p : M}
    (hp : p ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v) p =
      (FiberBundle.extend (E := TangentSpace I) E v : (p : M) → TangentSpace I p) p := by
  unfold FiberBundle.extend
  rw [TensorLieDeriv.tangentConstInChart_apply,
    ← Trivialization.symmL_apply (R := Real) (F := E) (E := TangentSpace I)
      (e := trivializationAt E (TangentSpace I) x) hp]
  congr 1
  exact (Trivialization.continuousLinearMapAt_apply_of_mem
    (R := Real) (F := E) (E := TangentSpace I)
    (e := trivializationAt E (TangentSpace I) x)
    (mem_baseSet_trivializationAt E (TangentSpace I) x) v)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tangentConstInChart_eventuallyEq_extend
    (x : M) (v : TangentSpace I x) :
    (TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x
          ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v) :
        (p : M) → TangentSpace I p) =ᶠ[𝓝 x]
      (FiberBundle.extend (E := TangentSpace I) E v : (p : M) → TangentSpace I p) := by
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x)] with p hp
  exact tangentConstInChart_eq_extend_of_mem x v hp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem extend_tangent_add_of_mem
    (x : M) (v w : TangentSpace I x) {p : M}
    (hp : p ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    (FiberBundle.extend (E := TangentSpace I) E (v + w) : (p : M) → TangentSpace I p) p =
      (FiberBundle.extend (E := TangentSpace I) E v : (p : M) → TangentSpace I p) p +
        (FiberBundle.extend (E := TangentSpace I) E w : (p : M) → TangentSpace I p) p := by
  rw [← tangentConstInChart_eq_extend_of_mem x (v + w) hp,
    ← tangentConstInChart_eq_extend_of_mem x v hp,
    ← tangentConstInChart_eq_extend_of_mem x w hp]
  rw [map_add]
  exact congrFun (TensorLieDeriv.tangentConstInChart_add (𝕜 := Real) (I := I) x _ _) p

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem extend_tangent_smul_of_mem
    (x : M) (a : Real) (v : TangentSpace I x) {p : M}
    (hp : p ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    (FiberBundle.extend (E := TangentSpace I) E (a • v) : (p : M) → TangentSpace I p) p =
      a • (FiberBundle.extend (E := TangentSpace I) E v : (p : M) → TangentSpace I p) p := by
  rw [← tangentConstInChart_eq_extend_of_mem x (a • v) hp,
    ← tangentConstInChart_eq_extend_of_mem x v hp]
  rw [map_smul]
  exact congrFun (TensorLieDeriv.tangentConstInChart_smul (𝕜 := Real) (I := I) x a _) p

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem mdifferentiableAt_tangentConstInChart_self
    (x : M) (v : TangentSpace I x) :
    MDiffAt (T% (TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v) :
      (p : M) → TangentSpace I p)) x := by
  have h := FiberBundle.mdifferentiableAt_extend (I := I) (F := E) (V := TangentSpace I) v
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [tangentConstInChart_eventuallyEq_extend x v] with p hp
  exact congrArg (fun z => (⟨p, z⟩ : TotalSpace E (TangentSpace I))) hp

def koszulScalar
    (g : SmoothRiemannianMetric I M)
    (X Y Z : (p : M) -> TangentSpace I p) (x : M) : Real :=
  mvfderiv (I := I) (fun y : M => g.inner y (Y y) (Z y)) x (X x) +
    mvfderiv (I := I) (fun y : M => g.inner y (Z y) (X y)) x (Y x) -
    mvfderiv (I := I) (fun y : M => g.inner y (X y) (Y y)) x (Z x) -
    g.inner x (X x) (VectorField.mlieBracket I Y Z x) +
    g.inner x (Y x) (VectorField.mlieBracket I Z X x) +
    g.inner x (Z x) (VectorField.mlieBracket I X Y x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem koszulScalar_pair_sum
    (g : SmoothRiemannianMetric I M)
    (X Y Z : (p : M) -> TangentSpace I p) (x : M) :
    (1 / 2 : Real) * koszulScalar (I := I) g X Y Z x +
      (1 / 2 : Real) * koszulScalar (I := I) g X Z Y x =
        mvfderiv (I := I) (fun y : M => g.inner y (Y y) (Z y)) x (X x) := by
  unfold koszulScalar
  rw [show (fun y : M => g.inner y (Z y) (Y y)) =
      (fun y : M => g.inner y (Y y) (Z y)) by
      funext y; exact g.symm y (Z y) (Y y)]
  rw [show (fun y : M => g.inner y (Y y) (X y)) =
      (fun y : M => g.inner y (X y) (Y y)) by
      funext y; exact g.symm y (Y y) (X y)]
  rw [show (fun y : M => g.inner y (X y) (Z y)) =
      (fun y : M => g.inner y (Z y) (X y)) by
      funext y; exact g.symm y (X y) (Z y)]
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := Z) (W := Y) (x := x)]
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := Y) (W := X) (x := x)]
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := X) (W := Z) (x := x)]
  simp only [map_neg]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem koszulScalar_swap_sub
    (g : SmoothRiemannianMetric I M)
    (X Y Z : (p : M) -> TangentSpace I p) (x : M) :
    (1 / 2 : Real) * koszulScalar (I := I) g X Y Z x -
      (1 / 2 : Real) * koszulScalar (I := I) g Y X Z x =
        g.inner x (VectorField.mlieBracket I X Y x) (Z x) := by
  unfold koszulScalar
  rw [show (fun y : M => g.inner y (X y) (Z y)) =
      (fun y : M => g.inner y (Z y) (X y)) by
      funext y
      exact g.symm y (X y) (Z y)]
  rw [show (fun y : M => g.inner y (Z y) (Y y)) =
      (fun y : M => g.inner y (Y y) (Z y)) by
      funext y
      exact g.symm y (Z y) (Y y)]
  rw [show (fun y : M => g.inner y (Y y) (X y)) =
      (fun y : M => g.inner y (X y) (Y y)) by
      funext y
      exact g.symm y (Y y) (X y)]
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := Z) (W := X) (x := x)]
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := Z) (W := Y) (x := x)]
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := Y) (W := X) (x := x)]
  simp only [map_neg]
  rw [g.symm x (VectorField.mlieBracket I X Y x) (Z x)]
  ring

end

end DifferentialGeometry.Geometry.Connection

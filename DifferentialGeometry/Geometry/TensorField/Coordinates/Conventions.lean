module

public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Data.Bundle
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.Tactic.Cases
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Trace
public import DifferentialGeometry.Geometry.TensorField.Algebra.Contraction
public import DifferentialGeometry.Geometry.TensorField.Coordinates.FieldComponents

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.TensorField.Coordinates


open _root_.Bundle Module
open scoped Manifold ContDiff Topology BigOperators

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
variable [FiniteDimensional K E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners K E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M]
variable {omega : WithTop ℕ∞} [IsManifold I omega M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

section Components

variable (basis : Module.Basis Idx K (TangentSpace I x))

omit [DecidableEq Idx] in
@[simp]
theorem componentRS_basisTensor_apply {r s : Nat}
    (T : TensorRSSpace r s I x)
    (upper : Fin r -> Idx) (lower : Fin s -> Idx) :
    componentRSField (I := I) basis T upper lower =
      (T (basisTensor0S (I := I) basis upper))
        (fun a => basis (lower a)) := by
  rfl

omit [DecidableEq Idx] in
@[simp]
theorem component11_apply
    (T : TensorRSSpace 1 1 I x) (i j : Idx) :
    componentRSField (I := I) basis T (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) =
      (T (basisTensor0S (I := I) basis (fun _ : Fin 1 => i)))
        (fun _ : Fin 1 => basis j) := by
  rfl

omit [DecidableEq Idx] in
theorem component13_apply
    (T : TensorRSSpace 1 3 I x) (a i j k : Idx) :
    componentRSField (I := I) basis T
        (fun _ : Fin 1 => a)
        (fun q : Fin 3 => if q = 0 then i else if q = 1 then j else k) =
      (T (basisTensor0S (I := I) basis (fun _ : Fin 1 => a)))
        (fun q : Fin 3 => if q = 0 then basis i else if q = 1 then basis j else basis k) := by
  rw [componentRSField_apply]
  congr 1
  funext q
  by_cases h0 : q = 0
  · simp [h0]
  · by_cases h1 : q = 1
    · simp [h1]
    · simp [h0, h1]

omit [CompleteSpace K] [FiniteDimensional K E] [Fintype Idx] [DecidableEq Idx] [IsManifold I 1 M] in
theorem component02_apply
    (A : Tensor0SSpace 2 I x) (i j : Idx) :
    component0S (I := I) basis A
        (fun q : Fin 2 => if q = 0 then i else j) =
      A (fun q : Fin 2 => if q = 0 then basis i else basis j) := by
  rw [component0S_apply]
  congr 1
  funext q
  by_cases h0 : q = 0 <;> simp [h0]

omit [CompleteSpace K] [FiniteDimensional K E] [Fintype Idx] [DecidableEq Idx] [IsManifold I 1 M] in
theorem component04_apply
    (A : Tensor0SSpace 4 I x) (i j k l : Idx) :
    component0S (I := I) basis A
        (fun q : Fin 4 => if q = 0 then i else if q = 1 then j else if q = 2 then k else l) =
      A (fun q : Fin 4 =>
        if q = 0 then basis i else if q = 1 then basis j else if q = 2 then basis k else basis
          l) := by
  rw [component0S_apply]
  congr 1
  funext q
  by_cases h0 : q = 0
  · simp [h0]
  · by_cases h1 : q = 1
    · simp [h1]
    · by_cases h2 : q = 2
      · simp [h2]
      · simp [h0, h1, h2]

end Components

section Contractions

attribute [simp] DifferentialGeometry.Geometry.TensorField.Algebra.model_contract_trace_apply

@[simp]
theorem contract_contravariant_first_model_apply
    {r : Nat} (alpha : Tensor0SModel 1 K E) (beta : Tensor0SModel r K E)
    (v : Fin (1 + r) -> E) :
    TensorField.Algebra.modelTensorWithCovectorFirst (𝕜 := K) (E := E) r alpha beta v =
      alpha (v ∘ Fin.castAdd r) * beta (v ∘ Fin.natAdd 1) := by
  change Bundle.continuousMultilinearMap.modelProduct 1 r alpha beta v =
    alpha (v ∘ Fin.castAdd r) * beta (v ∘ Fin.natAdd 1)
  rw [Bundle.continuousMultilinearMap.modelProduct_apply]

end Contractions


end DifferentialGeometry.Geometry.TensorField.Coordinates

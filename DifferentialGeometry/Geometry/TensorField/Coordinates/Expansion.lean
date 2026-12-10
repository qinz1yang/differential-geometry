module

public import Mathlib.Algebra.BigOperators.Pi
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
public import DifferentialGeometry.Geometry.TensorField.Coordinates.CoordinateBasis

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.TensorField.Coordinates


open _root_.Bundle Module
open scoped Manifold BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

section ModelBasis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

end ModelBasis

section Tensor0S

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {s : Nat} {x : M}

omit [DecidableEq Idx] [IsManifold I 1 M] in
theorem basisTensor0S_apply
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    (slots : Fin s -> Idx) (v : Fin s -> TangentSpace I x) :
    basisTensor0S (I := I) basis slots v =
      ∏ a : Fin s, basis.coord (slots a) (v a) := by
  classical
  change (continuousMultilinearMapBasis basis s slots) v =
    ∏ a : Fin s, basis.coord (slots a) (v a)
  rw [continuousMultilinearMapBasis_apply]
  simp [continuousMultilinearMapBasisElem]

omit [DecidableEq Idx] [IsManifold I 1 M] in
theorem tensor0S_apply_eq_sum
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    (A : Tensor0SSpace s I x) (v : Fin s -> TangentSpace I x) :
    A v =
      ∑ slots : Fin s -> Idx,
        component0S (I := I) basis A slots *
          ∏ a : Fin s, basis.coord (slots a) (v a) := by
  classical
  conv_lhs => rw [← (tensor0SBasis (I := I) basis s).sum_repr A]
  rw [sum_apply Finset.univ]
  refine Finset.sum_congr rfl ?_
  intro slots _hslots
  rw [tensor0SBasis_repr]
  change component0S (I := I) basis A slots *
      ((tensor0SBasis (I := I) basis s) slots) v =
    component0S (I := I) basis A slots *
      ∏ a : Fin s, basis.coord (slots a) (v a)
  have hb :
      ((tensor0SBasis (I := I) basis s) slots) v =
        ∏ a : Fin s, basis.coord (slots a) (v a) := by
    change basisTensor0S (I := I) basis slots v =
      ∏ a : Fin s, basis.coord (slots a) (v a)
    exact basisTensor0S_apply (I := I) basis slots v
  rw [hb]

omit [DecidableEq Idx] [IsManifold I 1 M] in
theorem tensor0S_apply_eq_sum_toMatrix
    (f : Module.Basis Idx 𝕜 (TangentSpace I x))
    (e : Idx → TangentSpace I x) (T : Tensor0SSpace s I x)
    (H : Fin s → Idx) :
    T (fun p => e (H p)) =
      ∑ J : Fin s → Idx,
        (∏ p : Fin s, f.toMatrix e (J p) (H p)) * T (fun p => f (J p)) := by
  classical
  rw [tensor0S_apply_eq_sum (𝕜 := 𝕜) f T (fun p => e (H p))]
  refine Finset.sum_congr rfl ?_
  intro J _
  rw [component0S_apply, mul_comm]
  congr 1

end Tensor0S


end DifferentialGeometry.Geometry.TensorField.Coordinates

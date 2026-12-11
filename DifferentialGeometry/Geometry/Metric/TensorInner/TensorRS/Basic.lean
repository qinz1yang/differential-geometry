module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.TensorRSMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.TensorField.Coordinates.FieldComponents
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

@[expose] public section


set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS


noncomputable section

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Time : Type*}

def componentL2SqRS
    {x : M} {Idx : Type*} [Fintype Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    {r s : Nat} (A : TensorField.TensorRSSpace r s I x) : Real :=
  ∑ upper : Fin r -> Idx, ∑ lower : Fin s -> Idx,
    (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2

theorem normSqRS_identity_eq_componentL2SqRS
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) (r s : Nat)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (A : TensorField.TensorRSSpace r s I x) :
    FiberMetric.normSqRS (I := I) (g := g) (x := x) r s A =
      componentL2SqRS (I := I) basis A := by
  classical
  rw [FiberMetric.normSqRS_eq_inner, FiberMetric.innerRS_eq_trace]
  rw [LinearMap.trace_eq_matrix_trace Real (TensorField.Coordinates.tensor0SBasis (I := I) basis r)
    ((FiberMetric.adjointRS (I := I) (g := g) (x := x) r s A).comp A.toLinearMap)]
  rw [Matrix.trace]
  unfold componentL2SqRS
  apply Finset.sum_congr rfl
  intro upper _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change
    (TensorField.Coordinates.tensor0SBasis (I := I) basis r).repr
        ((FiberMetric.adjointRS (I := I) (g := g) (x := x) r s A)
          (A (TensorField.Coordinates.basisTensor0S (I := I) basis upper))) upper =
      ∑ lower : Fin s -> Idx,
        (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2
  rw [TensorField.Coordinates.tensor0SBasis_repr]
  rw [← Tensor0S.Coordinates.inner0S_basisTensor_right_identity (I := I) g x r basis hinv
    ((FiberMetric.adjointRS (I := I) (g := g) (x := x) r s A)
      (A (TensorField.Coordinates.basisTensor0S (I := I) basis upper))) upper]
  rw [FiberMetric.adjointRS_inner]
  rw [FiberMetric.inner0S_eq_coord (I := I) g x s basis
    (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) hinv,
    Tensor0S.Coordinates.coordInner0S_identity_eq_sum (I := I) (x := x) s
      (A (TensorField.Coordinates.basisTensor0S (I := I) basis upper))
      (A (TensorField.Coordinates.basisTensor0S (I := I) basis upper)) basis]
  apply Finset.sum_congr rfl
  intro lower _
  change
    TensorField.Coordinates.componentRSField (I := I) basis A upper lower *
        TensorField.Coordinates.componentRSField (I := I) basis A upper lower =
      (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2
  ring

theorem normSqRS_one_two_identity_eq_sum
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (A : TensorField.TensorRSSpace 1 2 I x) :
    FiberMetric.normSqRS (I := I) (g := g) (x := x) 1 2 A =
      ∑ k : Idx, ∑ i : Idx, ∑ j : Idx,
        (TensorField.Coordinates.componentRSField (I := I) basis A (fun _ : Fin 1 => k)
          (fun q : Fin 2 => if q = 0 then i else j)) ^ 2 := by
  rw [normSqRS_identity_eq_componentL2SqRS (I := I) g x 1 2 basis hinv A]
  unfold componentL2SqRS
  rw [Tensor0S.Coordinates.sum_fin_one_fun]
  apply Finset.sum_congr rfl
  intro k _
  rw [Tensor0S.Coordinates.sum_fin_two_fun]

theorem componentRS_sq_le_componentL2SqRS
    {Idx : Type*} [Fintype Idx]
    {x : M} {r s : Nat}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (A : TensorField.TensorRSSpace r s I x)
    (upper : Fin r -> Idx) (lower : Fin s -> Idx) :
    (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2 <=
      componentL2SqRS (I := I) basis A := by
  classical
  unfold componentL2SqRS
  have h_lower :
      (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2 <=
        ∑ lower' : Fin s -> Idx,
          (TensorField.Coordinates.componentRSField (I := I) basis A upper lower') ^ 2 := by
    exact Finset.single_le_sum
      (fun lower' _ => sq_nonneg
        (TensorField.Coordinates.componentRSField (I := I) basis A upper lower'))
      (by simp)
  have h_upper :
      (∑ lower' : Fin s -> Idx,
          (TensorField.Coordinates.componentRSField (I := I) basis A upper lower') ^ 2) <=
        ∑ upper' : Fin r -> Idx, ∑ lower' : Fin s -> Idx,
          (TensorField.Coordinates.componentRSField (I := I) basis A upper' lower') ^ 2 := by
    exact Finset.single_le_sum
      (fun upper' _ =>
        Finset.sum_nonneg
          (fun lower' _ => sq_nonneg
            (TensorField.Coordinates.componentRSField (I := I) basis A upper' lower')))
      (by simp)
  exact h_lower.trans h_upper

theorem abs_componentRS_le_sqrt_normSqRS
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) (r s : Nat)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (A : TensorField.TensorRSSpace r s I x)
    (upper : Fin r -> Idx) (lower : Fin s -> Idx) :
    |TensorField.Coordinates.componentRSField (I := I) basis A upper lower| <=
      Real.sqrt (FiberMetric.normSqRS (I := I) (g := g) (x := x) r s A) := by
  classical
  have hcomp_nonneg :
      0 <= componentL2SqRS (I := I) basis A := by
    unfold componentL2SqRS
    exact Finset.sum_nonneg
      (fun upper' _ =>
        Finset.sum_nonneg
          (fun lower' _ => sq_nonneg
            (TensorField.Coordinates.componentRSField (I := I) basis A upper' lower')))
  have hnorm_nonneg :
      0 <= FiberMetric.normSqRS (I := I) (g := g) (x := x) r s A := by
    rw [normSqRS_identity_eq_componentL2SqRS
      (I := I) g x r s basis hinv A]
    exact hcomp_nonneg
  have hsq :
      |TensorField.Coordinates.componentRSField (I := I) basis A upper lower| ^ 2 <=
        (Real.sqrt (FiberMetric.normSqRS (I := I) (g := g) (x := x) r s A)) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt hnorm_nonneg,
      normSqRS_identity_eq_componentL2SqRS
        (I := I) g x r s basis hinv A]
    exact componentRS_sq_le_componentL2SqRS
      (I := I) basis A upper lower
  have hsq_no_abs :
      (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2 <=
        (Real.sqrt (FiberMetric.normSqRS (I := I) (g := g) (x := x) r s A)) ^ 2 := by
    simpa [sq_abs] using hsq
  exact abs_le_of_sq_le_sq hsq_no_abs (Real.sqrt_nonneg _)

theorem sqrt_normSqRS_apply
    (g : SmoothRiemannianMetric I M) {x : M} {r s : Nat}
    (A : TensorField.TensorRSSpace r s I x) (input : TensorField.Tensor0SSpace r I x) :
    Real.sqrt (FiberMetric.normSq0S (I := I) g x s (A input)) <=
      Real.sqrt (FiberMetric.normSqRS (I := I) (g := g) (x := x) r s A) *
        Real.sqrt (FiberMetric.normSq0S (I := I) g x r input) := by
  classical
  let D := (TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I x)
  let basis := ob.toBasis
  have hON : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      MetricFiberData.toCore_inner D (ob i) (ob j)
    change g.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
    rw [← TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
      (TensorInner.Fiber.tangentMetricData (I := I) g x) (ob.toBasis i) (ob.toBasis j)]
    change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
    rw [← hinner]
    exact ob.inner_eq_ite i j
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [Tensor0S.Coordinates.identityInvMetric, Tensor0S.Coordinates.diagonalInvMetric, hON]
  have hout :
      FiberMetric.normSq0S (I := I) g x s (A input) =
        ∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
          (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
            TensorField.Coordinates.component0S (I := I) basis input upper *
              TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2 := by
    rw [Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv]
    apply Finset.sum_congr rfl
    intro lower _
    rw [TensorField.Coordinates.componentRSField_apply_input_eq_sum (I := I) basis A input lower]
  have hinput :
      FiberMetric.normSq0S (I := I) g x r input =
        ∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
          (TensorField.Coordinates.component0S (I := I) basis input upper) ^ 2 :=
    Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x r basis hinv input
  have hA :
      FiberMetric.normSqRS (I := I) (g := g) (x := x) r s A =
        ∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
          ∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
            (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2 := by
    rw [normSqRS_identity_eq_componentL2SqRS (I := I) g x r s basis hinv A]
    rfl
  have hsq :
      (∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
          (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
            TensorField.Coordinates.component0S (I := I) basis input upper *
              TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2) <=
        (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
          ∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
            (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2) *
          (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
            (TensorField.Coordinates.component0S (I := I) basis input upper) ^ 2) := by
    calc
      (∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
          (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
            TensorField.Coordinates.component0S (I := I) basis input upper *
              TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2)
          <= ∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
            (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
              (TensorField.Coordinates.component0S (I := I) basis input upper) ^ 2) *
            (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
              (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2) := by
            apply Finset.sum_le_sum
            intro lower _
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
              ∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
                (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2) *
            (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
              (TensorField.Coordinates.component0S (I := I) basis input upper) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            ring
  rw [hout, hA, hinput]
  calc
    Real.sqrt
        (∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
          (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
            TensorField.Coordinates.component0S (I := I) basis input upper *
              TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2)
        <= Real.sqrt
          ((∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
              ∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
                (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2) *
            (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
              (TensorField.Coordinates.component0S (I := I) basis input upper) ^ 2)) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt
          (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
            ∑ lower : Fin s -> Fin (Module.finrank Real (TangentSpace I x)),
              (TensorField.Coordinates.componentRSField (I := I) basis A upper lower) ^ 2) *
        Real.sqrt
          (∑ upper : Fin r -> Fin (Module.finrank Real (TangentSpace I x)),
            (TensorField.Coordinates.component0S (I := I) basis input upper) ^ 2) := by
      rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)]

end


end DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS

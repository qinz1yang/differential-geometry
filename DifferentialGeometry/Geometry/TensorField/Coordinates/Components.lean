module

public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.TensorProduct
public import DifferentialGeometry.Geometry.TensorField.Coordinates.CoordinateBasis
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Tensor0SBundle

open Bundle Module
open scoped Manifold BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

section Covariant

variable {s q : Nat}
variable (basis : Module.Basis Idx Real (TangentSpace I x))

omit [FiniteDimensional ℝ E] [Fintype Idx] [DecidableEq Idx] in
theorem component0S_add
    (A B : Tensor0SSpace s I x) (slots : Fin s -> Idx) :
    component0S (I := I) basis (A + B) slots =
      component0S (I := I) basis A slots + component0S (I := I) basis B slots := by
  rfl

omit [FiniteDimensional ℝ E] [Fintype Idx] [DecidableEq Idx] in
theorem component0S_smul
    (c : Real) (A : Tensor0SSpace s I x) (slots : Fin s -> Idx) :
    component0S (I := I) basis (c • A) slots =
      c * component0S (I := I) basis A slots := by
  rfl

omit [FiniteDimensional ℝ E] [Fintype Idx] [DecidableEq Idx] in
theorem component0S_product
    (A : Tensor0SSpace s I x) (B : Tensor0SSpace q I x)
    (slots : Fin (s + q) -> Idx) :
    component0S (I := I) basis
        (Bundle.continuousMultilinearMap.productFun
          (𝕜 := Real) (F := E) (E := TangentSpace I) A B) slots =
      component0S (I := I) basis A (slots ∘ Fin.castAdd q) *
        component0S (I := I) basis B (slots ∘ Fin.natAdd s) := by
  have hP := Bundle.continuousMultilinearMap.product_fun_apply
    (𝕜 := Real) (F := E) (E := TangentSpace I) A B
    (fun a => basis (slots a))
  simp only [component0S_apply]
  exact hP

end Covariant

section Mixed

variable {r s : Nat}
variable (basis : Module.Basis Idx Real (TangentSpace I x))

def componentRS
    (T : TensorRSSpace r s I x)
    (upper : Fin r -> Idx) (lower : Fin s -> Idx) : Real :=
  component0S (I := I) basis (T (basisTensor0S (I := I) basis upper)) lower

omit [DecidableEq Idx] in
@[simp]
theorem componentRS_apply
    (T : TensorRSSpace r s I x)
    (upper : Fin r -> Idx) (lower : Fin s -> Idx) :
    componentRS (I := I) basis T upper lower =
      (T (basisTensor0S (I := I) basis upper))
        (fun a => basis (lower a)) :=
  rfl

omit [DecidableEq Idx] in
theorem componentRS_congr_slots
    (T : TensorRSSpace r s I x)
    {upper upper' : Fin r -> Idx} {lower lower' : Fin s -> Idx}
    (hu : upper = upper') (hl : lower = lower') :
    componentRS (I := I) basis T upper lower =
      componentRS (I := I) basis T upper' lower' := by
  rw [hu, hl]

omit [DecidableEq Idx] in
private theorem componentRS_expand_input
    (T : TensorRSSpace r s I x) (input : Tensor0SSpace r I x)
    (lower : Fin s -> Idx) :
    component0S (I := I) basis (T input) lower =
      ∑ upper : Fin r -> Idx,
        component0S (I := I) basis input upper *
          componentRS (I := I) basis T upper lower := by
  have hinput :
      (∑ upper : Fin r -> Idx,
        component0S (I := I) basis input upper • basisTensor0S (I := I) basis upper) =
        input := by
    simpa [basisTensor0S] using (tensor0SBasis (I := I) basis r).sum_repr input
  calc
    component0S (I := I) basis (T input) lower =
        component0S (I := I) basis
          (T (∑ upper : Fin r -> Idx,
            component0S (I := I) basis input upper •
              basisTensor0S (I := I) basis upper)) lower := by
          rw [hinput]
    _ = ∑ upper : Fin r -> Idx,
        component0S (I := I) basis input upper *
          componentRS (I := I) basis T upper lower := by
          let inputSum : Tensor0SSpace r I x :=
            ∑ upper : Fin r -> Idx,
              component0S (I := I) basis input upper •
                basisTensor0S (I := I) basis upper
          change component0S (I := I) basis (T inputSum) lower =
            ∑ upper : Fin r -> Idx,
              component0S (I := I) basis input upper *
                componentRS (I := I) basis T upper lower
          rw [← congrFun (coordMap0S_apply (I := I) basis (T inputSum)) lower]
          dsimp [inputSum]
          rw [map_sum]
          simp [map_smul]

omit [DecidableEq Idx] in
theorem extRS_basis
    {A B : TensorRSSpace r s I x}
    (h : ∀ upper : Fin r -> Idx, ∀ lower : Fin s -> Idx,
      componentRS (I := I) basis A upper lower =
        componentRS (I := I) basis B upper lower) :
    A = B := by
  classical
  have key : ∀ input : Tensor0SSpace r I x, A input = B input := by
    intro input
    apply ext0S_basis (I := I) basis
    intro lower
    rw [componentRS_expand_input (I := I) basis A input lower,
      componentRS_expand_input (I := I) basis B input lower]
    refine Finset.sum_congr rfl fun upper _ => ?_
    rw [h upper lower]
  exact ContinuousLinearMap.ext (f := A) (g := B) key

end Mixed

end Tensor0SBundle
end DifferentialGeometry

namespace DifferentialGeometry
namespace Tensor0SBundle

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem component0S_tensor0SFieldProduct {s q : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (B : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) q)
    {n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (slots : Fin (s + q) → Fin n) :
    component0S (I := I) basis (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x) slots =
      component0S (I := I) basis (A x) (fun a => slots (Fin.castAdd q a)) *
        component0S (I := I) basis (B x) (fun a => slots (Fin.natAdd s a)) := by
  rw [component0S_apply, tensor0SField_product_apply]
  simp only [Function.comp_def]
  rw [← component0S_apply (I := I) (A := A x) basis (fun a => slots (Fin.castAdd q a)),
    ← component0S_apply (I := I) (A := B x) basis (fun a => slots (Fin.natAdd s a))]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem component0S_metricTraceFirstTwoField {s : ℕ}
    (g : SmoothRiemannianMetric I M) {n : ℕ} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (slots : Fin s → Fin n) :
    component0S (I := I) basis (metricTraceFirstTwoField (I := I) (M := M) g A x) slots =
      ∑ i : Fin n, ∑ j : Fin n,
        basisInvMetric (I := I) g x basis i j *
          component0S (I := I) basis (A x) (Fin.cons i (Fin.cons j slots)) := by
  rw [component0S_apply, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
    (basisInvMetric (I := I) g x basis) (basisInvMetric_isInverse (I := I) g x basis) _
    (fun q => basis (slots q))]
  simp only [metricTrace0S2InBasis]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have harg : metricTraceInput (I := I) (basis i) (basis j) (fun q => basis (slots q))
      = (fun a : Fin (s + 2) =>
          basis ((Fin.cons i (Fin.cons j slots) : Fin (s + 2) → Fin n) a)) := by
    funext a
    cases a using Fin.cases with
    | zero => rfl
    | succ a =>
        cases a using Fin.cases with
        | zero => rfl
        | succ a => rfl
  rw [harg, ← component0S_apply]

end Tensor0SBundle
end DifferentialGeometry

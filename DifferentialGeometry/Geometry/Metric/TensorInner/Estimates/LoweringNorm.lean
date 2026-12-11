module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.DualMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Basic
public import DifferentialGeometry.Geometry.Connection.Realization.Tensor0SCurriedSection
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.MetricLowering
public import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic
public import DifferentialGeometry.Geometry.Metric.RiemannianMetricTensor

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Estimates



open _root_.Bundle Manifold Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Geometry.Metric.PointwiseInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [T2Space M] in
noncomputable def lowerAllSpace
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : TensorRSSpace r s I x) : Tensor0SSpace (r + s) I x :=
  Tensor0SSpace.ofModel
    (lowerAllUpperIndices (I := I) (M := M) g r s x (TensorRSSpace.toModel A))

omit [T2Space M] in
theorem lowerAllSpace_eval
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : TensorRSSpace r s I x) (v : Fin (r + s) → TangentSpace I x) :
    Tensor0SSpace.eval (lowerAllSpace g r s x A) v =
      TensorRSSpace.toModel A
        (separableFormAt (I := I) (M := M) g x r
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v (Fin.castAdd s i))))
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v (Fin.natAdd r j))) := by
  have hMfd : IsManifold I 1 M := inferInstance
  let := hMfd
  rw [Tensor0SSpace.eval_eq]
  calc
    lowerAllSpace g r s x A v =
        Tensor0SSpace.toModel (lowerAllSpace g r s x A)
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) := by
      symm
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        (Tensor0SSpace.toModel_apply_model_vector
          (T := lowerAllSpace g r s x A)
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)))
    _ = _ := by
      rw [lowerAllSpace, Tensor0SSpace.toModel_ofModel, lowerAllUpperIndices_apply]

omit [T2Space M] in
theorem normSqRS_eq_normSq0S_lowerAllSpace
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (A : TensorRSSpace r s I x) :
    FiberMetric.normSqRS (I := I) (g := g) (x := x) r s A =
      FiberMetric.normSq0S (I := I) g x (r + s) (lowerAllSpace g r s x A) := by
  classical
  have hMfd : IsManifold I 1 M := inferInstance
  let := hMfd
  rw [TensorRS.normSqRS_identity_eq_componentL2SqRS (I := I) g x r s basis hinv A,
    Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x (r + s) basis hinv (lowerAllSpace g r s x A)]
  unfold TensorRS.componentL2SqRS
  have hsplit : ∀ F : (Fin (r + s) → Idx) → ℝ,
      (∑ idx : Fin (r + s) → Idx, F idx) =
        ∑ a : Fin r → Idx, ∑ b : Fin s → Idx, F (Fin.append a b) := by
    intro F
    rw [show (∑ a : Fin r → Idx, ∑ b : Fin s → Idx, F (Fin.append a b))
        = ∑ ab : (Fin r → Idx) × (Fin s → Idx), F (Fin.append ab.1 ab.2) from
      (Fintype.sum_prod_type (fun ab => F (Fin.append ab.1 ab.2))).symm]
    refine Fintype.sum_equiv
      { toFun := fun idx => (fun i => idx (Fin.castAdd s i), fun j => idx (Fin.natAdd r j))
        invFun := fun ab => Fin.append ab.1 ab.2
        left_inv := fun idx => by
          funext k
          refine Fin.addCases (fun i => ?_) (fun j => ?_) k
          · simp [Fin.append_left]
          · simp [Fin.append_right]
        right_inv := fun ab => by
          refine Prod.ext ?_ ?_
          · funext i; simp [Fin.append_left]
          · funext j; simp [Fin.append_right] } F (fun ab => F (Fin.append ab.1 ab.2)) ?_
    intro idx
    congr 1
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  have hbij :
      (∑ slots : Fin (r + s) → Idx,
          Coordinates.component0S (I := I) basis (lowerAllSpace g r s x A) slots ^ 2) =
        ∑ up : Fin r → Idx, ∑ low : Fin s → Idx,
          Coordinates.component0S (I := I) basis (lowerAllSpace g r s x A) (Fin.append up low) ^ 2 :=
    hsplit (fun slots => Coordinates.component0S (I := I) basis (lowerAllSpace g r s x A) slots ^ 2)
  rw [hbij]
  refine Finset.sum_congr rfl fun up _ => Finset.sum_congr rfl fun low _ => ?_
  congr 1
  have hgram : ∀ i j : Idx, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0 := by
    intro i j
    have hsum : (∑ k : Idx, Tensor0S.Coordinates.identityInvMetric (Idx := Idx) i k * g.inner x (basis k) (basis j))
        = g.inner x (basis i) (basis j) := by
      rw [Finset.sum_eq_single i]
      · rw [Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
      · intro k _ hk
        rw [show Tensor0S.Coordinates.identityInvMetric (Idx := Idx) i k = 0 from
          Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne (Ne.symm hk), zero_mul]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    rw [← hsum]; exact (hinv i j).1
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have hsep : Tensor0SSpace.ofModel
      (separableFormAt (I := I) (M := M) g x r (fun i => e (basis (up i)))) =
      Coordinates.basisTensor0S (I := I) basis up := by
    apply Coordinates.ext0S_basis (I := I) basis
    intro jdx
    rw [Coordinates.component0S_apply, Coordinates.basisTensor0S_component]
    calc
      Tensor0SSpace.ofModel
          (separableFormAt (I := I) (M := M) g x r (fun i => e (basis (up i))))
          (fun a => basis (jdx a)) =
          separableFormAt (I := I) (M := M) g x r (fun i => e (basis (up i)))
            (fun a => e (basis (jdx a))) := by
        symm
        simpa only [Tensor0SSpace.toModel_ofModel, e,
          ContinuousLinearEquiv.symm_apply_apply] using
          (Tensor0SSpace.toModel_apply_model_vector (𝕜 := ℝ) (I := I)
            (T := Tensor0SSpace.ofModel (I := I) (x := x)
              (separableFormAt (I := I) (M := M) g x r (fun i => e (basis (up i)))))
            (fun a => e (basis (jdx a))))
      _ = ∏ i : Fin r, g.inner x (basis (up i)) (basis (jdx i)) := by
        rw [separableFormAt_apply]
        simp only [e, modelInnerAt_apply, ContinuousLinearEquiv.symm_apply_apply]
      _ = if up = jdx then (1 : Real) else 0 := by
        rw [Finset.prod_congr rfl (fun i _ => hgram (up i) (jdx i))]
        by_cases h : up = jdx
        · subst h; simp
        · rw [ite_eq_right h]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [Coordinates.componentRSField_apply, Coordinates.component0S_apply]
  change A (Coordinates.basisTensor0S (I := I) basis up) (fun a => basis (low a)) =
    Tensor0SSpace.eval (lowerAllSpace g r s x A) (fun a => basis (Fin.append up low a))
  rw [lowerAllSpace_eval]
  simp only [Fin.append_left, Fin.append_right]
  have hsepModel :
      separableFormAt (I := I) (M := M) g x r (fun i => e (basis (up i))) =
        Tensor0SSpace.toModel (Coordinates.basisTensor0S (I := I) basis up) := by
    rw [← hsep, Tensor0SSpace.toModel_ofModel]
  rw [hsepModel, TensorRSSpace.toModel_apply_toModel,
    Tensor0SSpace.toModel_apply_model_vector]
  simp only [ContinuousLinearEquiv.symm_apply_apply]



end DifferentialGeometry.Geometry.Metric.TensorInner.Estimates

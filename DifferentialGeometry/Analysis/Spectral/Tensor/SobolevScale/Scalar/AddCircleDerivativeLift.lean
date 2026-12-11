module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.ApplicationInclusion
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleLaplacian
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private def derivativeHsNext
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ) :=
  (parameterDerivativeHs g (n + 1)).comp
    (tensorHsInclusion (by push_cast; linarith :
      ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2))

private theorem parameterSecondDerivativeHs_eq_inclusion_derivativeHsNext
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u v : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))
    (h : derivativeHsNext g n u =
      tensorHsInclusion (by push_cast; linarith : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2) v) :
    parameterSecondDerivativeHs g n u =
      tensorHsInclusion (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
        (derivativeHsNext g n v) := by
  have hc := parameterDerivativeHs_tensorHsInclusion g (Nat.le_succ n)
    (tensorHsInclusion (by push_cast; linarith :
      ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2) v)
  simp only [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] at hc
  change parameterDerivativeHs g n
    (tensorHsInclusion (by norm_num : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))
      (derivativeHsNext g n u)) = _
  rw [h, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
  exact hc

private theorem parameterDerivativeHs_inclusion_eq_of_derivativeHsNext
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u v : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))
    (h : derivativeHsNext g n u =
      tensorHsInclusion (by push_cast; linarith : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2) v) :
    parameterDerivativeHs g n
      (tensorHsInclusion (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2) u) =
    tensorHsInclusion (by linarith : (n : ℝ) ≤ (n : ℝ) + 2) v := by
  have hc := parameterDerivativeHs_tensorHsInclusion g (Nat.le_succ n)
    (tensorHsInclusion (by push_cast; linarith :
      ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2) u)
  simp only [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] at hc
  change _ = tensorHsInclusion _ (derivativeHsNext g n u) at hc
  rw [h, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] at hc
  exact hc

private def parameterDerivativeLaplacianLift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 : ℕ) : ℝ) :=
  (appHs g 0 0 (n + 1) (scalarCc g (laplacianPrincipalCoefficient g))).comp
    (derivativeHsNext g n) +
  (appHs g 0 0 (n + 1) (scalarCc g (laplacianDriftCoefficient g))).comp
    (tensorHsInclusion (by push_cast; linarith :
      ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2))

private theorem tensorHsInclusion_parameterDerivativeLaplacianLift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u v : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))
    (h : derivativeHsNext g n u =
      tensorHsInclusion (by push_cast; linarith : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2) v) :
    tensorHsInclusion (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
      (parameterDerivativeLaplacianLift g n v) = tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ) u := by
  have hQ := parameterSecondDerivativeHs_eq_inclusion_derivativeHsNext g n u v h
  have hD := parameterDerivativeHs_inclusion_eq_of_derivativeHsNext g n u v h
  rw [tensorScaleLaplacian_eq_principal_add_drift]
  simp only [parameterDerivativeLaplacianLift, add_apply,
    ContinuousLinearMap.comp_apply, map_add,
    tensorHsInclusion_appHs g 0 0 (Nat.le_succ n),
    ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
  rw [← hQ, ← hD]

private def parameterDerivativeReconstructionState
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2) :=
  (Tensor.SobolevScale.Basic.tensorHsEquivOfFractionalPower (g := g) (r := 0) (s := 0)
    ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 2)).toLinearIsometry.toContinuousLinearMap.comp
      (tensorHsInclusion (by push_cast; linarith : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2))

private def parameterDerivativeReconstructionDerivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2) :=
  (Tensor.SobolevScale.Basic.tensorHsEquivOfFractionalPower (g := g) (r := 0) (s := 0)
    ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 2)).toLinearIsometry.toContinuousLinearMap.comp
      (parameterDerivativeLaplacianLift g n)

private theorem tensorHsInclusion_parameterDerivativeReconstruction
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u v : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))
    (h : derivativeHsNext g n u =
      tensorHsInclusion (by push_cast; linarith : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2) v) :
    tensorHsInclusion (by push_cast; linarith :
      (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2)
      (parameterDerivativeReconstructionState g n u -
        parameterDerivativeReconstructionDerivative g n v) = u := by
  have hL := tensorHsInclusion_parameterDerivativeLaplacianLift g n u v h
  apply Tensor.SobolevScale.TensorHs.ext
  funext i
  have hLi := congrArg (fun z => z.coeff i) hL
  simp only [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, tensorScaleLaplacian_coeff] at hLi
  change (tensorHsInclusion _
    ((Tensor.SobolevScale.Basic.tensorHsEquivOfFractionalPower (g := g) (r := 0) (s := 0)
      ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 2))
        (tensorHsInclusion _ u) -
     (Tensor.SobolevScale.Basic.tensorHsEquivOfFractionalPower (g := g) (r := 0) (s := 0)
      ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 2))
        (parameterDerivativeLaplacianLift g n v))).coeff i = u.coeff i
  rw [← map_sub, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, Tensor.SobolevScale.Basic.tensorHsEquivOfFractionalPower_coeff]
  change Tensor.SobolevScale.tensorSobolevWeight i _ *
    ((tensorHsInclusion _ u).coeff i - (parameterDerivativeLaplacianLift g n v).coeff i) = _
  rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, hLi]
  have hbase : 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (Tensor.SobolevScale.one_le_one_add_lambda i))
  rw [show ((((n + 1 : ℕ) : ℝ) - (((n + 1 : ℕ) : ℝ) + 2)) / 2) = -1 by ring,
    Tensor.SobolevScale.tensorSobolevWeight, Real.rpow_neg (by linarith [Tensor.SobolevScale.one_le_one_add_lambda i]), Real.rpow_one]
  field_simp; ring

theorem exists_tensorHsInclusion_eq_of_parameterDerivative_lift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u v : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))
    (h : parameterDerivativeHs g (n + 1)
      (tensorHsInclusion (by push_cast; linarith :
        ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2) u) =
      tensorHsInclusion (by push_cast; linarith : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2) v) :
    ∃ w : Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2),
      tensorHsInclusion (by push_cast; linarith :
        (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2) w = u :=
  ⟨parameterDerivativeReconstructionState g n u - parameterDerivativeReconstructionDerivative g n v,
    tensorHsInclusion_parameterDerivativeReconstruction g n u v h⟩

open MeasureTheory Filter
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem exists_timeL2_tensorHsInclusion_eq_of_parameterDerivative_lift
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T σ : ℝ} (hσ : σ ≤ ((n + 1 : ℕ) : ℝ))
    (u v : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))) T)
    (h : ∀ᵐ t ∂timeMeasure T, ∀ i : ι,
      tensorHsInclusion hσ (parameterDerivativeHs g (n + 1)
        (tensorHsInclusion (by push_cast; linarith :
          ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2) (u t i))) =
      tensorHsInclusion (hσ.trans (by push_cast; linarith :
        ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2)) (v t i)) :
    ∃ w : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))) T,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by push_cast; linarith : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2))).compLpL
            2 (timeMeasure T) w = u := by
  let E := PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))
  let F := PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))
  let A : E →L[ℝ] F :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => parameterDerivativeReconstructionState g n)
  let B : E →L[ℝ] F :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => parameterDerivativeReconstructionDerivative g n)
  let K : F →L[ℝ] E := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2))
  let w : timeL2 F T := A.compLpL 2 (timeMeasure T) u - B.compLpL 2 (timeMeasure T) v
  have hKsub : ∀ (K : F →L[ℝ] E) (A B : E →L[ℝ] F) (u v : timeL2 E T),
      K.compLpL 2 (timeMeasure T) (A.compLpL 2 (timeMeasure T) u -
        B.compLpL 2 (timeMeasure T) v) =ᵐ[timeMeasure T]
        fun t => K (A (u t) - B (v t)) := by
    intro K A B u v
    have hcomp := K.coeFn_compLpL (A.compLpL 2 (timeMeasure T) u -
      B.compLpL 2 (timeMeasure T) v)
    have hsub := Lp.coeFn_sub (A.compLpL 2 (timeMeasure T) u)
      (B.compLpL 2 (timeMeasure T) v)
    have hA := A.coeFn_compLpL u
    have hB := B.coeFn_compLpL v
    filter_upwards [hcomp, hsub, hA, hB] with t hcomp' hsub' hA' hB'
    rw [hcomp', hsub']
    simp only [Pi.sub_apply, hA', hB']
  have hK := hKsub K A B u v
  refine ⟨w, ?_⟩
  change K.compLpL 2 (timeMeasure T) w = u
  apply Lp.ext
  filter_upwards [hK, h] with t hK' ht
  rw [hK']
  apply PiLp.ext
  intro i
  have hi : derivativeHsNext g n (u t i) =
      tensorHsInclusion (by push_cast; linarith :
        ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2) (v t i) := by
    apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective hσ
    rw [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
    exact ht i
  exact tensorHsInclusion_parameterDerivativeReconstruction g n (u t i) (v t i) hi

theorem exists_continuousOn_tensorHsInclusion_eq_of_parameterDerivative_lift
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {s : Set X} {σ : ℝ} (hσ : σ ≤ ((n + 1 : ℕ) : ℝ))
    (u v : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)))
    (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (h : ∀ x ∈ s, ∀ i : ι,
      tensorHsInclusion hσ (parameterDerivativeHs g (n + 1)
        (tensorHsInclusion (by push_cast; linarith :
          ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2) (u x i))) =
      tensorHsInclusion (hσ.trans (by push_cast; linarith :
        ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2)) (v x i)) :
    ∃ w : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2)),
      ContinuousOn w s ∧ ∀ x ∈ s,
        ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2)) (w x) = u x := by
  let _ := Fintype.ofFinite ι
  let A : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => parameterDerivativeReconstructionState g n)
  let B : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => parameterDerivativeReconstructionDerivative g n)
  refine ⟨fun x => A (u x) - B (v x),
    (A.continuous.comp_continuousOn hu).sub (B.continuous.comp_continuousOn hv), ?_⟩
  intro x hx
  apply PiLp.ext
  intro i
  have hi : derivativeHsNext g n (u x i) =
      tensorHsInclusion (by push_cast; linarith :
        ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2) (v x i) := by
    apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective hσ
    rw [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
    exact h x hx i
  exact tensorHsInclusion_parameterDerivativeReconstruction g n (u x i) (v x i) hi

private def secondDerivativeHsPredecessor
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2) :=
  (tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))).comp
      ((parameterDerivativeHs g (n + 2)).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by push_cast; linarith :
            ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2)))

private theorem parameterDerivativeHs_secondDerivativeHsPredecessor
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2)) :
    parameterDerivativeHs g (n + 1)
        (tensorHsInclusion (by push_cast; linarith :
          ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2)
            (secondDerivativeHsPredecessor g n u)) =
      parameterSecondDerivativeHs g (n + 1) u := by
  simp only [secondDerivativeHsPredecessor, parameterSecondDerivativeHs,
    ContinuousLinearMap.comp_apply, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]

theorem exists_continuousOn_tensorHsInclusion_eq_of_parameterSecondDerivative_lift
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {s : Set X} {σ : ℝ} (hσ : σ ≤ ((n + 1 : ℕ) : ℝ))
    (u : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2)))
    (v : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)))
    (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (h : ∀ x ∈ s, ∀ i : ι,
      tensorHsInclusion hσ (parameterSecondDerivativeHs g (n + 1) (u x i)) =
        tensorHsInclusion (hσ.trans (by push_cast; linarith :
          ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2)) (v x i)) :
    ∃ w : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 2 : ℕ) : ℝ) + 2)),
      ContinuousOn w s ∧ ∀ x ∈ s,
        ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith :
              ((n + 1 : ℕ) : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ) + 2)) (w x) = u x := by
  let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => secondDerivativeHsPredecessor g n)
  obtain ⟨du, hdu, hduproj⟩ :=
    exists_continuousOn_tensorHsInclusion_eq_of_parameterDerivative_lift
      g n hσ (fun x => P (u x)) v (P.continuous.comp_continuousOn hu) hv (by
        intro x hx i
        change tensorHsInclusion hσ
            (parameterDerivativeHs g (n + 1)
              (tensorHsInclusion _ (secondDerivativeHsPredecessor g n (u x i)))) = _
        rw [parameterDerivativeHs_secondDerivativeHsPredecessor]
        exact h x hx i)
  exact exists_continuousOn_tensorHsInclusion_eq_of_parameterDerivative_lift
    g (n + 1) (σ := (n : ℝ) + 2) (by push_cast; linarith) u du hu hdu (by
      intro x hx i
      have hi := congrArg (fun z => z i) (hduproj x hx)
      exact hi.symm)

theorem exists_timeL2_tensorHsInclusion_eq_of_parameterSecondDerivative_lift
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T σ : ℝ} (hσ : σ ≤ ((n + 1 : ℕ) : ℝ))
    (u : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2))) T)
    (v : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))) T)
    (h : ∀ᵐ t ∂timeMeasure T, ∀ i : ι,
      tensorHsInclusion hσ (parameterSecondDerivativeHs g (n + 1) (u t i)) =
        tensorHsInclusion (hσ.trans (by push_cast; linarith :
          ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2)) (v t i)) :
    ∃ w : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 2 : ℕ) : ℝ) + 2))) T,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by push_cast; linarith :
            ((n + 1 : ℕ) : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ) + 2))).compLpL
              2 (timeMeasure T) w = u := by
  let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => secondDerivativeHsPredecessor g n)
  let p := P.compLpL 2 (timeMeasure T) u
  obtain ⟨du, hduproj⟩ :=
    exists_timeL2_tensorHsInclusion_eq_of_parameterDerivative_lift g n hσ p v (by
      filter_upwards [P.coeFn_compLpL u, h] with t ht hh
      intro i
      change p t = P (u t) at ht
      rw [ht]
      change tensorHsInclusion hσ
          (parameterDerivativeHs g (n + 1)
            (tensorHsInclusion _ (secondDerivativeHsPredecessor g n (u t i)))) = _
      rw [parameterDerivativeHs_secondDerivativeHsPredecessor]
      exact hh i)
  let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2))
  change K.compLpL 2 (timeMeasure T) du = p at hduproj
  apply exists_timeL2_tensorHsInclusion_eq_of_parameterDerivative_lift
    g (n + 1) (σ := (n : ℝ) + 2) (by push_cast; linarith) u du
  filter_upwards [K.coeFn_compLpL du, P.coeFn_compLpL u] with t hK hP
  have ht : K (du t) = P (u t) := by
    rw [← hK]
    change (K.compLpL 2 (timeMeasure T) du) t = _
    rw [hduproj]
    exact hP
  intro i
  have hi := congrArg (fun z => z i) ht
  exact hi.symm

end AddCircle

module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivativeLift
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleIteratedDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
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
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Group.Quotient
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
open MeasureTheory Filter
open scoped Manifold ContDiff
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem exists_continuousOn_tensorHsInclusion_eq_of_iteratedParameterDerivative_lift
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ)
    {s : Set X} {σ : ℝ} (hσ : σ ≤ ((n + 1 : ℕ) : ℝ))
    (u : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 + m : ℕ) : ℝ)))
    (v : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 : ℕ) : ℝ)))
    (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (h : ∀ x ∈ s, ∀ i : ι,
      tensorHsInclusion hσ (iteratedParameterDerivativeHs g (n + 1) m (u x i)) =
        tensorHsInclusion (hσ.trans (by push_cast; linarith :
          ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ))) (v x i)) :
    ∃ w : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 + m : ℕ) : ℝ)),
      ContinuousOn w s ∧ ∀ x ∈ s,
        ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith :
              ((n + 1 + m : ℕ) : ℝ) ≤ ((n + 2 + m : ℕ) : ℝ))) (w x) = u x := by
  induction m with
  | zero =>
      refine ⟨v, hv, ?_⟩
      intro x hx
      apply PiLp.ext
      intro i
      apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective hσ
      simpa only [ContinuousLinearMap.piLpMap_apply,
        ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply, iteratedParameterDerivativeHs_zero,
        ContinuousLinearMap.id_apply] using (h x hx i).symm
  | succ m ih =>
      let P :
          PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 + (m + 1) : ℕ) : ℝ)) →L[ℝ]
            PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 + m : ℕ) : ℝ)) :=
        ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        (parameterDerivativeHs g (n + 1 + m)).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by apply le_of_eq; push_cast; ring :
              ((n + 1 + m : ℕ) : ℝ) + 1 ≤ ((n + 1 + (m + 1) : ℕ) : ℝ))))
      obtain ⟨du, hdu, hduproj⟩ := ih (fun x => P (u x))
        (P.continuous.comp_continuousOn hu) (by
          intro x hx i
          simpa only [P, ContinuousLinearMap.piLpMap_apply,
            ContinuousLinearMap.comp_apply, iteratedParameterDerivativeHs_succ_apply]
            using h x hx i)
      let J :
          PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 + (m + 1) : ℕ) : ℝ)) →L[ℝ]
            PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m : ℕ) : ℝ) + 2)) :=
        ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by apply le_of_eq; push_cast; ring :
            ((n + m : ℕ) : ℝ) + 2 ≤ ((n + 1 + (m + 1) : ℕ) : ℝ)))
      let K : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 + m : ℕ) : ℝ)) →L[ℝ]
          PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m : ℕ) : ℝ) + 2)) :=
        ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by apply le_of_eq; push_cast; ring :
            ((n + m : ℕ) : ℝ) + 2 ≤ ((n + 2 + m : ℕ) : ℝ)))
      obtain ⟨w, hw, hwproj⟩ :=
        exists_continuousOn_tensorHsInclusion_eq_of_parameterDerivative_lift
          g (n + m) (σ := ((n + 1 + m : ℕ) : ℝ)) (by apply le_of_eq; push_cast; ring)
          (fun x => J (u x)) (fun x => K (du x))
          (J.continuous.comp_continuousOn hu) (K.continuous.comp_continuousOn hdu) (by
            intro x hx i
            have hi := congrArg
              (fun z : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 + m : ℕ) : ℝ)) => z i)
              (hduproj x hx)
            simp only [P, ContinuousLinearMap.piLpMap_apply,
              ContinuousLinearMap.comp_apply] at hi
            simp only [J, K, ContinuousLinearMap.piLpMap_apply,
              ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
            have hc := parameterDerivativeHs_tensorHsInclusion g
              (Nat.add_right_comm n m 1).le
              (tensorHsInclusion (g := g) (r := 0) (s := 0)
                (by apply le_of_eq; push_cast; ring :
                  ((n + 1 + m : ℕ) : ℝ) + 1 ≤ ((n + 1 + (m + 1) : ℕ) : ℝ))
                (u x i))
            have hp := congrArg (tensorHsInclusion (g := g) (r := 0) (s := 0)
              (by apply le_of_eq; push_cast; ring :
                ((n + 1 + m : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ))) hc
            simp only [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply,
              Tensor.SobolevScale.Embedding.tensorHsInclusion_refl_apply] at hp
            exact hp.trans hi.symm)
      let L :
          PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m + 1 : ℕ) : ℝ) + 2)) →L[ℝ]
            PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 + (m + 1) : ℕ) : ℝ)) :=
        ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by apply le_of_eq; push_cast; ring :
            ((n + 2 + (m + 1) : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ) + 2))
      refine ⟨fun x => L (w x), L.continuous.comp_continuousOn hw, ?_⟩
      intro x hx
      apply PiLp.ext
      intro i
      have hi := congrArg
        (fun z : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m : ℕ) : ℝ) + 2)) => z i)
        (hwproj x hx)
      have hp := congrArg (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by apply le_of_eq; push_cast; ring :
          ((n + 1 + (m + 1) : ℕ) : ℝ) ≤ ((n + m : ℕ) : ℝ) + 2)) hi
      simpa only [J, L, ContinuousLinearMap.piLpMap_apply,
        ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply, Tensor.SobolevScale.Embedding.tensorHsInclusion_refl_apply] using hp

private def derivativePredecessor
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 + (m + 1) : ℕ) : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 + m : ℕ) : ℝ))) :=
  ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    (parameterDerivativeHs g (n + 1 + m)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith :
          ((n + 1 + m : ℕ) : ℝ) + 1 ≤ ((n + 1 + (m + 1) : ℕ) : ℝ))))

def derivativePredecessorProjection
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 2 + m : ℕ) : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 + m : ℕ) : ℝ))) :=
  ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show n + 1 + m ≤ n + 2 + m by omega) :
        ((n + 1 + m : ℕ) : ℝ) ≤ ((n + 2 + m : ℕ) : ℝ)))

private def derivativeStateNormalization
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 + (m + 1) : ℕ) : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m : ℕ) : ℝ) + 2)) :=
  ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((n + m : ℕ) : ℝ) + 2 ≤ ((n + 1 + (m + 1) : ℕ) : ℝ)))

private def derivativePredecessorNormalization
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 2 + m : ℕ) : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m : ℕ) : ℝ) + 2)) :=
  ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((n + m : ℕ) : ℝ) + 2 ≤ ((n + 2 + m : ℕ) : ℝ)))

private def derivativeReconstructionNormalization
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m + 1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 2 + (m + 1) : ℕ) : ℝ))) :=
  ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((n + 2 + (m + 1) : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ) + 2))

private def derivativeReconstructionProjection
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m + 1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m : ℕ) : ℝ) + 2)) :=
  ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((n + m : ℕ) : ℝ) + 2 ≤ ((n + m + 1 : ℕ) : ℝ) + 2))

private def derivativeStateProjection
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 2 + (m + 1) : ℕ) : ℝ))) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + 1 + (m + 1) : ℕ) : ℝ))) :=
  ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show n + 1 + (m + 1) ≤ n + 2 + (m + 1) by omega) :
        ((n + 1 + (m + 1) : ℕ) : ℝ) ≤ ((n + 2 + (m + 1) : ℕ) : ℝ)))

private theorem parameterDerivative_compLpL_eq_of_predecessor_projection
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ)
    {T : ℝ}
    (u : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 + (m + 1) : ℕ) : ℝ))) T)
    (wD : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 + m : ℕ) : ℝ))) T)
    (hwD : (derivativePredecessorProjection g n m).compLpL 2 (timeMeasure T) wD =
      (derivativePredecessor g n m).compLpL 2 (timeMeasure T) u) : ∀ᵐ t ∂timeMeasure T, ∀ i : ι,
      tensorHsInclusion
          (by exact_mod_cast (show n + 1 + m ≤ n + m + 1 by omega) :
            ((n + 1 + m : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ))
          (parameterDerivativeHs g (n + m + 1)
            (tensorHsInclusion (by push_cast; linarith :
              ((n + m + 1 : ℕ) : ℝ) + 1 ≤ ((n + m : ℕ) : ℝ) + 2)
                (((derivativeStateNormalization g n m).compLpL 2 (timeMeasure T) u) t i))) =
        tensorHsInclusion (by push_cast; linarith :
          ((n + 1 + m : ℕ) : ℝ) ≤ ((n + m : ℕ) : ℝ) + 2)
          (((derivativePredecessorNormalization g n m).compLpL 2 (timeMeasure T) wD) t i) := by
  filter_upwards [(derivativeStateNormalization g n m).coeFn_compLpL u,
    (derivativePredecessorNormalization g n m).coeFn_compLpL wD,
    (derivativePredecessorProjection g n m).coeFn_compLpL wD,
    (derivativePredecessor g n m).coeFn_compLpL u] with t hA hB hK hP
  intro i
  have hEq : derivativePredecessorProjection g n m (wD t) =
      derivativePredecessor g n m (u t) := by
    rw [← hK, hwD]
    exact hP
  have hi := congrArg (fun z => z i) hEq
  rw [hA, hB]
  simp only [derivativeStateNormalization, derivativePredecessorNormalization,
    derivativePredecessorProjection, derivativePredecessor,
    ContinuousLinearMap.piLpMap_apply, ContinuousLinearMap.comp_apply,
    ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] at hi ⊢
  have hc := parameterDerivativeHs_tensorHsInclusion g
    (show n + m + 1 ≤ n + 1 + m by omega)
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((n + 1 + m : ℕ) : ℝ) + 1 ≤ ((n + 1 + (m + 1) : ℕ) : ℝ))
      (u t i))
  have hp := congrArg (tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; linarith :
      ((n + 1 + m : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ))) hc
  simp only [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply,
    Tensor.SobolevScale.Embedding.tensorHsInclusion_refl_apply] at hp
  exact hp.trans hi.symm

private theorem derivativeStateProjection_compLpL_eq
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ)
    {T : ℝ}
    (u : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 + (m + 1) : ℕ) : ℝ))) T)
    (W : timeL2
      (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m + 1 : ℕ) : ℝ) + 2))) T)
    (hW : (derivativeReconstructionProjection g n m).compLpL 2 (timeMeasure T) W =
      (derivativeStateNormalization g n m).compLpL 2 (timeMeasure T) u) :
    (derivativeStateProjection g n m).compLpL 2 (timeMeasure T)
      ((derivativeReconstructionNormalization g n m).compLpL 2 (timeMeasure T) W) = u := by
  let A := derivativeStateNormalization (ι := ι) g n m
  let C := derivativeReconstructionNormalization (ι := ι) g n m
  let J := derivativeReconstructionProjection (ι := ι) g n m
  let R := derivativeStateProjection (ι := ι) g n m
  change J.compLpL 2 (timeMeasure T) W = A.compLpL 2 (timeMeasure T) u at hW
  change R.compLpL 2 (timeMeasure T) (C.compLpL 2 (timeMeasure T) W) = u
  apply Lp.ext
  filter_upwards [R.coeFn_compLpL (C.compLpL 2 (timeMeasure T) W),
    C.coeFn_compLpL W, J.coeFn_compLpL W, A.coeFn_compLpL u]
      with t hR hC hJ hA
  rw [hR, hC]
  apply PiLp.ext
  intro i
  apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective
    (by push_cast; linarith :
      ((n + m : ℕ) : ℝ) + 2 ≤ ((n + 1 + (m + 1) : ℕ) : ℝ))
  have heq : J (W t) = A (u t) := by
    rw [← hJ, hW]
    exact hA
  have hi := congrArg (fun z => z i) heq
  simpa only [R, C, J, A, derivativeStateProjection, derivativeReconstructionNormalization,
      derivativeReconstructionProjection, derivativeStateNormalization,
      ContinuousLinearMap.piLpMap_apply,
    ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using hi

private theorem exists_timeL2_tensorHsInclusion_eq_of_derivative_predecessor_lift
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ)
    {T : ℝ}
    (u : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 + (m + 1) : ℕ) : ℝ))) T)
    (wD : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 + m : ℕ) : ℝ))) T)
    (hwD : (derivativePredecessorProjection g n m).compLpL 2 (timeMeasure T) wD =
      (derivativePredecessor g n m).compLpL 2 (timeMeasure T) u) :
    ∃ w : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 + (m + 1) : ℕ) : ℝ))) T,
      (derivativeStateProjection g n m).compLpL 2 (timeMeasure T) w = u := by
  let A := derivativeStateNormalization (ι := ι) g n m
  let B := derivativePredecessorNormalization (ι := ι) g n m
  let U : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m : ℕ) : ℝ) + 2))) T :=
    A.compLpL 2 (timeMeasure T) u
  let V : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((n + m : ℕ) : ℝ) + 2))) T :=
    B.compLpL 2 (timeMeasure T) wD
  have hstep := parameterDerivative_compLpL_eq_of_predecessor_projection g n m u wD hwD
  obtain ⟨W, hW⟩ := exists_timeL2_tensorHsInclusion_eq_of_parameterDerivative_lift
    g (n + m)
    (by exact_mod_cast (show n + 1 + m ≤ n + m + 1 by omega) :
            ((n + 1 + m : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ)) U V hstep
  refine ⟨(derivativeReconstructionNormalization g n m).compLpL
    2 (timeMeasure T) W, ?_⟩
  exact derivativeStateProjection_compLpL_eq g n m u W hW

theorem exists_timeL2_tensorHsInclusion_eq_of_iteratedParameterDerivative_lift
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ)
    {T σ : ℝ} (hσ : σ ≤ ((n + 1 : ℕ) : ℝ))
    (u : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 1 + m : ℕ) : ℝ))) T)
    (v : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 : ℕ) : ℝ))) T)
    (h : ∀ᵐ t ∂timeMeasure T, ∀ i : ι,
      tensorHsInclusion hσ (iteratedParameterDerivativeHs g (n + 1) m (u t i)) =
        tensorHsInclusion (hσ.trans (by exact_mod_cast (show n + 1 ≤ n + 2 by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ)))
          (v t i)) :
    ∃ w : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n + 2 + m : ℕ) : ℝ))) T,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by exact_mod_cast (show n + 1 + m ≤ n + 2 + m by omega) :
            ((n + 1 + m : ℕ) : ℝ) ≤ ((n + 2 + m : ℕ) : ℝ)))).compLpL
            2 (timeMeasure T) w = u := by
  induction m with
  | zero =>
      refine ⟨v, ?_⟩
      let K := derivativePredecessorProjection (ι := ι) g n 0
      apply Lp.ext
      filter_upwards [K.coeFn_compLpL v, h] with t ht hh
      dsimp only [K, derivativePredecessorProjection] at ht
      rw [ht]
      apply PiLp.ext
      intro i
      apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective hσ
      simpa only [K, derivativePredecessorProjection, ContinuousLinearMap.piLpMap_apply,
        ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply, iteratedParameterDerivativeHs_zero,
        ContinuousLinearMap.id_apply] using (hh i).symm
  | succ m ih =>
      let P := derivativePredecessor (ι := ι) g n m
      let du := P.compLpL 2 (timeMeasure T) u
      have hdu : ∀ᵐ t ∂timeMeasure T, ∀ i : ι,
          tensorHsInclusion hσ
              (iteratedParameterDerivativeHs g (n + 1) m (du t i)) =
            tensorHsInclusion
              (hσ.trans (by exact_mod_cast (show n + 1 ≤ n + 2 by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ))) (v t i) := by
        filter_upwards [P.coeFn_compLpL u, h] with t ht hh
        intro i
        change du t = P (u t) at ht
        rw [ht]
        simpa only [P, derivativePredecessor, ContinuousLinearMap.piLpMap_apply,
          ContinuousLinearMap.comp_apply, iteratedParameterDerivativeHs_succ_apply]
          using hh i
      rcases ih du hdu with ⟨wD, hwD⟩
      exact exists_timeL2_tensorHsInclusion_eq_of_derivative_predecessor_lift
          g n m u wD hwD

end AddCircle

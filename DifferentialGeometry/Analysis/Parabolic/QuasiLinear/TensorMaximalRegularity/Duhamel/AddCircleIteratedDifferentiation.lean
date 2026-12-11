module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleDifferentiation
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleIteratedDerivative
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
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
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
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

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open TimeSobolev MaximalRegularity
open DifferentialGeometry.Analysis.Spectral

variable {ι : Type*} [Fintype ι]

def iteratedParameterDerivativeDuhamelForcing
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m + n : ℕ) : ℝ))) T) :
    timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) T :=
  let D := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    (AddCircle.iteratedParameterDerivativeHs g n m).comp
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith :
          ((n + m : ℕ) : ℝ) ≤ ((m + n : ℕ) : ℝ))))
  let Dh := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))).comp
        ((AddCircle.iteratedParameterDerivativeHs g (n + 2) m).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith :
              ((n + 2 + m : ℕ) : ℝ) ≤ ((m + n : ℕ) : ℝ) + 2))))
  let U := maximalRegularityDuhamelVectorField
    (g := g) (r := 0) (s := 0) (a := ((m + n : ℕ) : ℝ)) hT 0 F
  let Lh := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((m + n : ℕ) : ℝ))
  let Ll := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ))
  D.compLpL 2 (timeMeasure T) F +
    (D.comp Lh - Ll.comp Dh).compLpL 2 (timeMeasure T) U

theorem iteratedParameterDerivative_duhamel_vector_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m + n : ℕ) : ℝ))) T) :
    let D := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      (AddCircle.iteratedParameterDerivativeHs g n m).comp
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by push_cast; linarith :
            ((n + m : ℕ) : ℝ) ≤ ((m + n : ℕ) : ℝ))))
    let Dh := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))).comp
          ((AddCircle.iteratedParameterDerivativeHs g (n + 2) m).comp
            (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
              (by push_cast; linarith :
                ((n + 2 + m : ℕ) : ℝ) ≤ ((m + n : ℕ) : ℝ) + 2))))
    let U := maximalRegularityDuhamelVectorField
      (g := g) (r := 0) (s := 0) (a := ((m + n : ℕ) : ℝ)) hT 0 F
    let G := iteratedParameterDerivativeDuhamelForcing g n m hT F
    Dh.compLpL 2 (timeMeasure T) U =
        maximalRegularityDuhamelVectorField
          (g := g) (r := 0) (s := 0) (a := n) hT 0 G ∧
      (maximalRegularityDuhamelVectorMap
        (g := g) (r := 0) (s := 0) (a := n) hT 0 G).initial = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (maximalRegularityDuhamelVectorMap
          (g := g) (r := 0) (s := 0) (a := n) hT 0 G).toFun t =
          D ((maximalRegularityDuhamelVectorMap
            (g := g) (r := 0) (s := 0)
            (a := ((m + n : ℕ) : ℝ)) hT 0 F).toFun t) := by
  intro D Dh U G
  have hc := tensorResolventL2_isCompactOperator
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g 0 0
  refine duhamel_vector_comp_zero_eq (ι := ι) (E := ℝ) (H := ℝ)
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0)
    (a := n) (b := ((m + n : ℕ) : ℝ)) hT hc D Dh ?_ F
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro i
  simp only [D, Dh, ContinuousLinearMap.comp_apply, ContinuousLinearMap.piLpMap_apply]
  have hi := AddCircle.iteratedParameterDerivativeHs_tensorHsInclusion g
    (Nat.le_add_right n 2) m
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by simp only [Nat.cast_add, Nat.cast_ofNat]; exact le_of_eq (by ac_rfl) :
        ((n + 2 + m : ℕ) : ℝ) ≤ ((m + n : ℕ) : ℝ) + 2) (f i))
  rw [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] at hi
  rw [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]
  exact hi.symm

theorem iteratedParameterDerivativeDuhamelForcing_one
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T) :
    iteratedParameterDerivativeDuhamelForcing g 0 1 hT F =
      parameterDerivativeDuhamelForcing g 0 hT F := by
  have hone (k : ℕ) :
      AddCircle.iteratedParameterDerivativeHs g k 1 =
        (AddCircle.parameterDerivativeHs g k).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; rfl : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ))) := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.comp_apply,
      AddCircle.iteratedParameterDerivativeHs_succ_apply,
      AddCircle.iteratedParameterDerivativeHs_zero,
      ContinuousLinearMap.id_apply, Nat.add_zero]
  simp only [iteratedParameterDerivativeDuhamelForcing, parameterDerivativeDuhamelForcing,
    hone, AddCircle.parameterDerivativeHsPi,
    ContinuousLinearMap.piLpMap_comp,
    ContinuousLinearMap.comp_assoc, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans,
    Tensor.SobolevScale.Embedding.tensorHsInclusion_refl, ContinuousLinearMap.comp_id, Nat.add_zero]

open scoped _root_.Topology in
private theorem tendsto_iteratedParameterDerivativeDuhamelForcing
    {ι P : Type*} [Fintype ι] {l : Filter P}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n m : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F₀ : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m + n : ℕ) : ℝ))) T)
    (F : P → timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((m + n : ℕ) : ℝ))) T)
    (hF : Tendsto F l (𝓝 F₀)) :
    Tendsto (fun p => iteratedParameterDerivativeDuhamelForcing g n m hT (F p)) l
      (𝓝 (iteratedParameterDerivativeDuhamelForcing g n m hT F₀)) := by
  let S := maximalRegularityVectorFieldL
    (ι := ι) (g := g) (r := 0) (s := 0) ((m + n : ℕ) : ℝ) hT.le
  have hS : Tendsto (fun p => S (F p)) l (𝓝 (S F₀)) :=
    (S.continuous.tendsto F₀).comp hF
  have heq (f : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0
      ((m + n : ℕ) : ℝ))) T) :
      S f = maximalRegularityDuhamelVectorField hT 0 f :=
    maximalRegularityVectorFieldL_eq_duhamel hT f
  have hU : Tendsto (fun p => maximalRegularityDuhamelVectorField hT 0 (F p)) l
      (𝓝 (maximalRegularityDuhamelVectorField hT 0 F₀)) := by
    simpa only [heq] using hS
  unfold iteratedParameterDerivativeDuhamelForcing
  dsimp only
  apply Filter.Tendsto.add
  · exact ((ContinuousLinearMap.continuous _).tendsto F₀).comp hF
  · exact ((ContinuousLinearMap.continuous _).tendsto
      (maximalRegularityDuhamelVectorField hT 0 F₀)).comp hU

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

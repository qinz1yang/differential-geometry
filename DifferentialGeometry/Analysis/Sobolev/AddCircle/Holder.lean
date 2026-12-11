module

public import Mathlib.Topology.Sequences
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm
public import DifferentialGeometry.Analysis.Integration.Measure.AddCircle
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Compactness.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuous
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.AddCircle
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.Sequences

public section

noncomputable section

open scoped Manifold ContDiff Topology InnerProductSpace
open Set MeasureTheory Filter

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private theorem exists_scalar0_sub_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (x y : ℝ),
      x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      |TensorRSField.scalar0 S.toSection (x : AddCircle (1 : ℝ)) -
        TensorRSField.scalar0 S.toSection (y : AddCircle (1 : ℝ))| ≤
        C * ‖parameterDerivativeCcTensor g S‖ * Real.sqrt |x - y| := by
  obtain ⟨K, hK, hbound⟩ := exists_integral_comp_coe_le_mul_riemannianVolumeMeasure g
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro S x y hx hy
  let f : ℝ → ℝ := fun x => TensorRSField.scalar0 S.toSection (x : AddCircle (1 : ℝ))
  have hf : ContDiff ℝ ∞ f :=
    contMDiff_iff_contDiff.mp ((TensorRSField.scalar0_smooth S.toSection).comp contMDiff_coe)
  have hf1 : ContDiffOn ℝ 1 f (Icc 0 1) := (hf.of_le (by decide)).contDiffOn
  let u := timeH1.ofContDiffOn (by norm_num : (0 : ℝ) ≤ 1) f hf1
  have hu : EqOn u.toFun f (Icc 0 1) := timeH1.toFun_ofContDiffOn (by norm_num) f hf1
  have hderiv : ‖u.deriv‖ = Real.sqrt (∫ s in Icc (0 : ℝ) 1, ‖deriv f s‖ ^ 2) := by
    rw [norm_eq_sqrt_integral]
    congr 1
    apply integral_congr_ae
    filter_upwards [timeH1.deriv_ofContDiffOn (by norm_num : (0 : ℝ) ≤ 1) f hf1] with s hs
    exact congrArg (fun z => ‖z‖ ^ 2) hs
  have hdf : deriv f = fun s : ℝ =>
      TensorRSField.scalar0 (parameterDerivativeCcTensor g S).toSection (s : AddCircle (1 : ℝ)) := by
    funext s
    exact (scalar0_parameterDerivativeCcTensor_coe g S s).symm
  have hsq : ‖parameterDerivativeCcTensor g S‖ ^ 2 =
      ∫ z, (TensorRSField.scalar0 (parameterDerivativeCcTensor g S).toSection z) ^ 2
        ∂Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g := by
    rw [← real_inner_self_eq_norm_sq, SmoothCcTensor.inner_eq_integral_scalar0_mul]
    simp only [pow_two]
  have hint := hbound (fun z => (TensorRSField.scalar0
    (parameterDerivativeCcTensor g S).toSection z) ^ 2)
    ((TensorRSField.scalar0_smooth (parameterDerivativeCcTensor g S).toSection).continuous.pow 2)
    (fun z => sq_nonneg _)
  have hd : ‖u.deriv‖ ≤ Real.sqrt K * ‖parameterDerivativeCcTensor g S‖ := by
    rw [hderiv, hdf]
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ Real.sqrt (K * ‖parameterDerivativeCcTensor g S‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        simpa only [← hsq] using hint
      _ = _ := by rw [Real.sqrt_mul hK.le, Real.sqrt_sq (norm_nonneg _)]
  have h := u.toFun_sub_le hy hx
  rw [hu hx, hu hy, Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)).trans_eq (by ring))
theorem exists_norm_representative_sub_le_sqrt_dist
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Tensor.SobolevScale.TensorHs g 0 0 1) (x y : ℝ),
      x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      |(scalarH1ToContinuous g u) (x : AddCircle (1 : ℝ)) -
        (scalarH1ToContinuous g u) (y : AddCircle (1 : ℝ))| ≤
        C * ‖u‖ * Real.sqrt |x - y| := by
  obtain ⟨C, hC, hcore⟩ := exists_scalar0_sub_le g
  obtain ⟨A, hA, hjet⟩ := Analysis.Sobolev.TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm g 0 0
  let D := ‖parameterDerivativeHs g 0‖
  have hD : 0 ≤ D := norm_nonneg _
  have hnormeq {a b : ℝ} (h : a = b) (S : SmoothCcTensor g 0 0) :
      ‖Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 a S‖ = ‖Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 b S‖ := by
    subst b
    rfl
  have hderiv (S : SmoothCcTensor g 0 0) :
      ‖parameterDerivativeCcTensor g S‖ ≤ A * D * ‖Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 S‖ := by
    have hd := (parameterDerivativeHs g 0).le_opNorm (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((0 : ℕ) + 1) S)
    rw [parameterDerivativeHs_apply_ccTensorToHs] at hd
    rw [hnormeq (by norm_num : ((0 : ℕ) : ℝ) = 0),
      hnormeq (by norm_num : ((0 : ℕ) : ℝ) + 1 = 1)] at hd
    have hj := hjet (parameterDerivativeCcTensor g S)
    norm_num only [Nat.zero_add, Finset.sum_range_one,
      DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] at hj
    rw [hnormeq (by norm_num : ((0 : ℕ) : ℝ) = 0)] at hj
    exact hj.trans ((mul_le_mul_of_nonneg_left hd hA).trans_eq (by dsimp only [D]; ring))
  have hcore' (S : SmoothCcTensor g 0 0) (x y : ℝ)
      (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      |scalarH1ToContinuous g (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 S) (x : AddCircle (1 : ℝ)) -
          scalarH1ToContinuous g (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 S) (y : AddCircle (1 : ℝ))| ≤
        (C * A * D) * ‖Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 S‖ * Real.sqrt |x - y| := by
    rw [scalarH1ToContinuous_apply_ccTensorToHs,
      scalarH1ToContinuous_apply_ccTensorToHs]
    exact (hcore S x y hx hy).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hderiv S) hC) (Real.sqrt_nonneg _)).trans_eq (by ring))
  refine ⟨C * A * D, by positivity, ?_⟩
  intro u x y hx hy
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp
    (ccToHsLin_dense g 0 (by norm_num : (0 : ℝ) ≤ 1) u)
  choose S hS using hv
  have hleft : Tendsto (fun i => |scalarH1ToContinuous g (v i) (x : AddCircle (1 : ℝ)) -
      scalarH1ToContinuous g (v i) (y : AddCircle (1 : ℝ))|) atTop
      (𝓝 (|(scalarH1ToContinuous g u) (x : AddCircle (1 : ℝ)) -
        (scalarH1ToContinuous g u) (y : AddCircle (1 : ℝ))|)) := by
    have heval (z : AddCircle (1 : ℝ)) :
        Tendsto (fun i => scalarH1ToContinuous g (v i) z) atTop
          (𝓝 (scalarH1ToContinuous g u z)) :=
      ((ContinuousMap.evalCLM ℝ z).continuous.tendsto
        (scalarH1ToContinuous g u)).comp
          (((scalarH1ToContinuous g).continuous.tendsto u).comp hvlim)
    exact ((heval (x : AddCircle (1 : ℝ))).sub (heval (y : AddCircle (1 : ℝ)))).abs
  have hright : Tendsto (fun i => (C * A * D) * ‖v i‖ * Real.sqrt |x - y|) atTop
      (𝓝 ((C * A * D) * ‖u‖ * Real.sqrt |x - y|)) := by
    exact ((tendsto_const_nhds.mul hvlim.norm).mul tendsto_const_nhds)
  apply le_of_tendsto_of_tendsto hleft hright
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [← hS i]
  exact hcore' (S i) x y hx hy

end AddCircle

end

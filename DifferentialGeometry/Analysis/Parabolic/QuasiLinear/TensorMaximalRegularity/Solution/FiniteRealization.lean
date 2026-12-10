module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ContinuousRepresentative
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Inclusion
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleFiniteRegularity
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
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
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

public section

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open TimeSobolev
open DifferentialGeometry.Analysis.Spectral
variable {ι : Type*} [Fintype ι]

theorem contDiff_and_continuousOn_iteratedDeriv_duhamel_realization
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T)
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) T) :
    let J := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0) (by exact_mod_cast hn))
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1))
    let u := maximalRegularityDuhamelVectorMap hT
      (0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℝ) + 2)))
      (J.compLpL 2 (timeMeasure T) F)
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (P f₀ + u.toFun t)
      (x : AddCircle (1 : ℝ))
    (∀ t ∈ Icc 0 T, ContDiff ℝ n (f t)) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n (f p.1) p.2)
        (Icc 0 T ×ˢ univ) := by
  intro J P u f
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_add_one : (n : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  have hc := tensorResolventL2_isCompactOperator
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g 0 0
  obtain ⟨w, hw, hwlo, _⟩ := maximalRegularityDuhamelVectorMap_exists_continuousOn_representative
    hT hc (0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))) F
  have hlow (t : ℝ) (ht : t ∈ Icc 0 T) : P (w t) = u.toFun t := by
    have h := maximalRegularityDuhamelVectorMap_toFun_tensorHsInclusion
      hnR hT hc
      (0 : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))) F ht
    rw [map_zero] at h
    have hcomp : P (w t) = J
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
            hnR_add_one) (w t)) := by
      apply PiLp.ext
      intro i
      exact Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply (g := g) (r := 0) (s := 0)
        hnR hnR_add_one (w t i)
    exact hcomp.trans ((congrArg J (hwlo t ht)).trans h)
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) : f t = fun x : ℝ =>
      scalarH1PiToContinuous g (P (f₀ + w t)) (x : AddCircle (1 : ℝ)) := by
    exact congrArg (fun v => fun x : ℝ =>
      scalarH1PiToContinuous g v (x : AddCircle (1 : ℝ)))
        ((congrArg (fun v => P f₀ + v) (hlow t ht).symm).trans
          (map_add P f₀ (w t)).symm)
  constructor
  · intro t ht
    exact (hf t ht).symm ▸
      (AddCircle.contDiff_scalarH1PiToContinuous g n (f₀ + w t))
  · have htime : ContinuousOn (fun t : ℝ => f₀ + w t) (Icc 0 T) :=
      continuousOn_const.add hw
    have hW : ContinuousOn (fun p : ℝ × ℝ => (f₀ + w p.1, p.2))
        (Icc 0 T ×ˢ univ) :=
      (htime.comp continuousOn_fst Set.mapsTo_fst_prod).prodMk continuousOn_snd
    have h := (AddCircle.continuous_iteratedDeriv_scalarH1PiToContinuous g n).comp_continuousOn hW
    exact h.congr (by
      intro p hp
      dsimp only [Function.comp_apply]
      exact congrArg (fun k : ℝ → ι → ℝ => iteratedDeriv n k p.2) (hf p.1 hp.1))

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

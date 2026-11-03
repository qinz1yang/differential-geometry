module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ContinuousRepresentative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleClassicalDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Hom.ContinuousEval
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TensorHeatEquation TensorSpectral TimeSobolev
open DifferentialGeometry.Analysis.Spectral

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

variable {ι : Type*} [Fintype ι]

local instance ContinuousRealization.scalarTensorHsNormedSpace
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    NormedSpace ℝ (TensorHs g 0 0 a) := inferInstance

local instance ContinuousRealization.vectorTensorHsNormedSpace
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    NormedSpace ℝ (PiLp 2 (fun _ : ι => TensorHs g 0 0 a)) := inferInstance

local instance scalarTensorHsSeminormedAddCommGroup
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    SeminormedAddCommGroup (TensorHs g 0 0 a) := inferInstance

local instance scalarTensorHsNormedAddCommGroup
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    NormedAddCommGroup (TensorHs g 0 0 a) := inferInstance

private local instance scalarTensorHsCompleteSpace
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    CompleteSpace (TensorHs g 0 0 a) := inferInstance

private local instance vectorTensorHsSeminormedAddCommGroup
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    SeminormedAddCommGroup (PiLp 2 (fun _ : ι => TensorHs g 0 0 a)) := inferInstance

local instance vectorTensorHsNormedAddCommGroup
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    NormedAddCommGroup (PiLp 2 (fun _ : ι => TensorHs g 0 0 a)) := inferInstance

private local instance vectorTensorHsCompleteSpace
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    CompleteSpace (PiLp 2 (fun _ : ι => TensorHs g 0 0 a)) := inferInstance

private theorem continuousOn_scalarH1PiToContinuous_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {K : Set ℝ} {f : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 1)}
    (hf : ContinuousOn f K) :
    ContinuousOn (fun p : AddCircle (1 : ℝ) × ℝ => scalarH1PiToContinuous g (f p.2) p.1)
      (univ ×ˢ K) := by
  exact (((scalarH1PiToContinuous g).continuous.comp_continuousOn hf).comp
    continuousOn_snd (fun _ h => h.2)).eval continuousOn_fst

theorem exists_continuousOn_parameterDerivative_representative
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)
    (u : timeH1 (PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) T)
    (v : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℝ) + 2))) T)
    (hlink : ∀ᵐ t ∂timeMeasure T,
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (1 : ℝ) ≤ (1 : ℝ) + 2 by norm_num)) (v t) = u.toFun t) :
    ∃ d : ℝ → C(AddCircle (1 : ℝ), ι → ℝ),
      ContinuousOn (fun p : AddCircle (1 : ℝ) × ℝ =>
        scalarH1PiToContinuous g (u.toFun p.2) p.1) (univ ×ˢ Icc 0 T) ∧
      ContinuousOn d (Icc 0 T) ∧
      ContinuousOn (fun p : AddCircle (1 : ℝ) × ℝ => d p.2 p.1) (univ ×ˢ Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 1
        (fun x : ℝ => scalarH1PiToContinuous g (u.toFun t)
          (x : AddCircle (1 : ℝ)))) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ,
        HasDerivAt (fun y : ℝ => scalarH1PiToContinuous g (u.toFun t)
          (y : AddCircle (1 : ℝ))) (d t (x : AddCircle (1 : ℝ))) x) ∧
      d =ᵐ[timeMeasure T] fun t =>
        scalarH1PiToContinuous g
          (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
            tensorHsInclusion (g := g) (r := 0) (s := 0)
              (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
            (AddCircle.parameterDerivativeHsPi g 1
              (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
                tensorHsInclusion (g := g) (r := 0) (s := 0)
                  (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ (1 : ℝ) + 2)) (v t)))) := by
  obtain ⟨w, hw, hwlo, hwhi⟩ := exists_continuousOn_intermediate_representative hT u v hlink
  let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ (1 : ℝ) + 1))
  let D : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℝ) + 1)) →
      C(AddCircle (1 : ℝ), ι → ℝ) :=
    fun z => scalarH1PiToContinuous (ι := ι) g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
        (AddCircle.parameterDerivativeHsPi g 1 (L z)))
  let d : ℝ → C(AddCircle (1 : ℝ), ι → ℝ) := fun t => D (w t)
  have hd : ContinuousOn d (Icc 0 T) := by
    exact (scalarH1PiToContinuous (ι := ι) g).continuous.comp_continuousOn
      ((ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))).continuous.comp_continuousOn
        ((AddCircle.parameterDerivativeHsPi g 1).continuous.comp_continuousOn
          (L.continuous.comp_continuousOn hw)))
  have hder : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => scalarH1PiToContinuous g (u.toFun t)
        (y : AddCircle (1 : ℝ))) (D (w t) (x : AddCircle (1 : ℝ))) x := by
    intro t ht x
    have h := AddCircle.hasDerivAt_scalarH1PiToContinuous g (L (w t)) x
    have hlo : ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)) (L (w t)) = u.toFun t := by
      refine Eq.trans ?_ (hwlo t ht)
      apply PiLp.ext
      intro i
      exact (tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (w t i)).symm
    exact hlo ▸ h
  refine ⟨d, continuousOn_scalarH1PiToContinuous_apply g u.continuousOn_toFun,
    hd, ?_, ?_, hder, ?_⟩
  · exact (hd.comp continuousOn_snd (fun _ h => h.2)).eval continuousOn_fst
  · intro t ht
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hder t ht x).differentiableAt, ?_⟩
    have heq := funext (fun x => (hder t ht x).deriv)
    exact heq.symm ▸ (D (w t)).continuous.comp (AddCircle.continuous_mk' 1)
  · filter_upwards [hwhi] with t ht
    refine (congrArg D ht).trans ?_
    dsimp only [D, ContinuousLinearMap.comp_apply]
    apply congrArg (fun z => scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
        (AddCircle.parameterDerivativeHsPi g 1 z)))
    apply PiLp.ext
    intro i
    exact (tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (v t i)).symm

theorem maximalRegularityDuhamelVectorMap_exists_continuousOn_parameterDerivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℝ) + 2)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) T) :
    let u := maximalRegularityDuhamelVectorMap hT u₀ F
    let v := maximalRegularityDuhamelVectorField hT u₀ F
    ∃ d : ℝ → C(AddCircle (1 : ℝ), ι → ℝ),
      ContinuousOn (fun p : AddCircle (1 : ℝ) × ℝ =>
        scalarH1PiToContinuous g (u.toFun p.2) p.1) (univ ×ˢ Icc 0 T) ∧
      ContinuousOn d (Icc 0 T) ∧
      ContinuousOn (fun p : AddCircle (1 : ℝ) × ℝ => d p.2 p.1) (univ ×ˢ Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 1
        (fun x : ℝ => scalarH1PiToContinuous g (u.toFun t)
          (x : AddCircle (1 : ℝ)))) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ,
        HasDerivAt (fun y : ℝ => scalarH1PiToContinuous g (u.toFun t)
          (y : AddCircle (1 : ℝ))) (d t (x : AddCircle (1 : ℝ))) x) ∧
      d =ᵐ[timeMeasure T] fun t =>
        scalarH1PiToContinuous g
          (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
            tensorHsInclusion (g := g) (r := 0) (s := 0)
              (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
            (AddCircle.parameterDerivativeHsPi g 1
              (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
                tensorHsInclusion (g := g) (r := 0) (s := 0)
                  (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ (1 : ℝ) + 2)) (v t)))) := by
  dsimp only
  let u := maximalRegularityDuhamelVectorMap hT u₀ F
  let v := maximalRegularityDuhamelVectorField hT u₀ F
  apply exists_continuousOn_parameterDerivative_representative g hT u v
  let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (1 : ℝ) ≤ (1 : ℝ) + 2 by norm_num))
  have hpin := maximalRegularityDuhamelVectorField_toFunL2 hT
    (tensorResolventL2_isCompactOperator
      (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g 0 0) u₀ F
  have ha := L.coeFn_compLpL (p := 2) (μ := timeMeasure T) v
  have hb := coeFn_ofContinuousOn u.continuousOn_toFun
  filter_upwards [(hpin ▸ ha).symm.trans hb] with t ht
  exact ht

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

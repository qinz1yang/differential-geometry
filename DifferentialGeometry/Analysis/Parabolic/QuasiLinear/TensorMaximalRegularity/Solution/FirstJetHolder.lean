module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.DerivativeHolder
public import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity
public import DifferentialGeometry.Analysis.Schauder.Holder.ParabolicSlices
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleClassicalDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleHolder
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.NNReal.Basic
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.EMetricSpace.Basic
import all Mathlib.Topology.EMetricSpace.Pi
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.MetricSpace.Pseudo.Pi
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Holder
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Compactness.Basic

open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

@[expose] public section
section

noncomputable section

open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}

theorem holderOnWith_toFun (u : timeH1 X T) :
    HolderOnWith ‖u.deriv‖₊ (1 / 2) u.toFun (Set.Icc 0 T) := by
  intro x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (by positivity),
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  change (nndist (u.toFun x) (u.toFun y) : ℝ) ≤
    (‖u.deriv‖₊ * nndist x y ^ ((1 / 2 : ℝ≥0) : ℝ) : ℝ≥0)
  simp only [coe_nndist, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat, coe_nnNorm, dist_eq_norm, Real.norm_eq_abs,
    ← Real.sqrt_eq_rpow]
  simpa only [mul_comm] using u.toFun_sub_le hy hx

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1
end
end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TimeSobolev
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Schauder

variable {ι : Type*} [Fintype ι]

private def spatialDerivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 2) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1) :=
  ((ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (show (1 : ℝ) ≤ ((1 : ℕ) : ℝ) by norm_num))) :
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) →L[ℝ]
        PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1)).comp
      ((AddCircle.parameterDerivativeHsPi g 1).comp
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (show ((1 : ℕ) : ℝ) + 1 ≤ 2 by norm_num))) :
          PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 2) →L[ℝ]
            PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))))

private theorem hasDerivAt_realization
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (u : timeH1 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1)) T)
    (w : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 2))
    (hproducer : ∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (show (1 : ℝ) ≤ 2 by norm_num)) (w t) = u.toFun t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y : ℝ => scalarH1PiToContinuous g (u.toFun t)
      (y : AddCircle (1 : ℝ)))
      (scalarH1PiToContinuous g (spatialDerivative g (w t)) (x : AddCircle (1 : ℝ))) x := by
  let L : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 2) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show ((1 : ℕ) : ℝ) + 1 ≤ 2 by norm_num))
  let low : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1 by norm_num))
  have h := AddCircle.hasDerivAt_scalarH1PiToContinuous g (L (w t)) x
  have hlo : low (L (w t)) = u.toFun t := by
    rw [← hproducer t ht]
    apply PiLp.ext
    intro i
    exact (Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (w t i)).symm
  rw [hlo] at h
  exact h

private theorem exists_holderOnWith_time_coordinate (T : ℝ) :
    ∃ C : ℝ≥0, HolderOnWith C (1 / 2) (fun p : ParabolicPoint ℝ => p.time)
      (parabolicCylinder (Icc 0 T) (Icc 0 1)) := by
  obtain ⟨C, hC⟩ := exists_holderWith_restrict_parabolicCylinder_Icc_of_contDiffOn
    (0 : ℝ) T isCompact_Icc (convex_Icc 0 1)
    (contDiff_fst.contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.1)
      (Icc 0 T ×ˢ Icc 0 1)) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
  exact ⟨C, HolderWith.restrict_iff.mp hC⟩

private theorem exists_holderOnWith_time_realization
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (u : timeH1 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1)) T) :
    ∃ C : ℝ≥0, HolderOnWith C (1 / 4)
      (fun t => scalarH1PiToContinuous g (u.toFun t)) (Icc 0 T) := by
  have h := (scalarH1PiToContinuous (ι := ι) g).lipschitzWith.holderWith.comp_holderOnWith
    u.holderOnWith_toFun
  have hhalf : ∃ C : ℝ≥0, HolderOnWith C (1 / 2)
      (fun t => scalarH1PiToContinuous g (u.toFun t)) (Icc 0 T) := by
    refine ⟨‖scalarH1PiToContinuous (ι := ι) g‖₊ * ‖u.deriv‖₊, ?_⟩
    simpa only [Function.comp_def, one_mul, NNReal.coe_one, NNReal.rpow_one] using h
  exact HolderOnWith.exists_holderOnWith_of_le hhalf (by norm_num [← NNReal.coe_le_coe] : (1 / 4 : ℝ≥0) ≤ 1 / 2) isCompact_Icc.isBounded

private theorem holderOnWith_evaluation {X F : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace F] {J : Set ℝ} {A α : ℝ≥0} {f : ℝ → C(X, F)}
    (h : HolderOnWith A α f J) (x : X) :
    HolderOnWith A α (fun t => f t x) J := by
  intro t ht s hs
  have hdist : dist (f t x) (f s x) ≤ dist (f t) (f s) :=
    ContinuousMap.dist_apply_le_dist x
  have hedist : edist (f t x) (f s x) ≤ edist (f t) (f s) := by
    simpa only [edist_dist] using ENNReal.ofReal_le_ofReal hdist
  exact hedist.trans (h t ht s hs)

private theorem exists_uniform_spatial_holder
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    {f : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1)}
    (hf : ContinuousOn f (Icc 0 T)) :
    ∃ B : ℝ≥0, ∀ t ∈ Icc 0 T, HolderOnWith B (1 / 2)
      (fun x : ℝ => scalarH1PiToContinuous g (f t) (x : AddCircle (1 : ℝ)))
      (Icc 0 1) := by
  obtain ⟨C, hC, hbound⟩ := AddCircle.exists_scalarH1PiToContinuous_coe_sub_le (ι := ι) g
  obtain ⟨R, hR⟩ := exists_norm_bound_of_continuousOn_isCompact isCompact_Icc hf
  refine ⟨⟨C * R, mul_nonneg hC R.coe_nonneg⟩, ?_⟩
  intro t ht x hx y hy
  have hreal : dist (scalarH1PiToContinuous g (f t) (x : AddCircle (1 : ℝ)))
      (scalarH1PiToContinuous g (f t) (y : AddCircle (1 : ℝ))) ≤
      (C * R) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, ← Real.sqrt_eq_rpow]
    exact (hbound (f t) x y hx hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hR t ht) hC) (Real.sqrt_nonneg _))
  rw [edist_dist, edist_dist]
  calc
    ENNReal.ofReal _ ≤ ENNReal.ofReal ((C * R) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_mul (mul_nonneg hC R.coe_nonneg),
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
      congr 1
      exact ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hC R.coe_nonneg)

private theorem exists_joint_holder
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    {f : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1)}
    (hf : ContinuousOn f (Icc 0 T))
    (ht : ∃ A : ℝ≥0, HolderOnWith A (1 / 4)
      (fun t => scalarH1PiToContinuous g (f t)) (Icc 0 T)) :
    ∃ C : ℝ≥0, HolderOnWith C (1 / 2)
      (fun p : ParabolicPoint ℝ => scalarH1PiToContinuous g (f p.time)
        (p.space : AddCircle (1 : ℝ))) (parabolicCylinder (Icc 0 T) (Icc 0 1)) := by
  obtain ⟨A, hA⟩ := ht
  obtain ⟨B, hB⟩ := exists_uniform_spatial_holder g hf
  refine ⟨A + B, holderOnWith_parabolicCylinder_of_slices ?_ hB⟩
  intro x _
  have heq : (1 / 2 : ℝ≥0) / 2 = 1 / 4 := by norm_num [← NNReal.coe_inj]
  rw [heq]
  exact holderOnWith_evaluation hA (x : AddCircle (1 : ℝ))

theorem exists_holderOnWith_firstJet_of_timeH1
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (u : timeH1 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1)) T)
    (w : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 2))
    (hw : ContinuousOn w (Icc 0 T))
    (hproducer : ∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (show (1 : ℝ) ≤ 2 by norm_num)) (w t) = u.toFun t) :
    ∃ C : ℝ≥0, HolderOnWith C (1 / 2)
      (fun p : ParabolicPoint ℝ => (p.time,
        scalarH1PiToContinuous g (u.toFun p.time) (p.space : AddCircle (1 : ℝ)),
        deriv (fun x : ℝ => scalarH1PiToContinuous g (u.toFun p.time)
          (x : AddCircle (1 : ℝ))) p.space))
      (parabolicCylinder (Icc 0 T) (Icc 0 1)) := by
  obtain ⟨A, hA⟩ := exists_holderOnWith_time_coordinate T
  obtain ⟨B, hB⟩ := exists_joint_holder g u.continuousOn_toFun
    (exists_holderOnWith_time_realization g u)
  have hD : ∃ C : ℝ≥0, HolderOnWith C (1 / 4)
      (fun t => scalarH1PiToContinuous g (spatialDerivative g (w t))) (Icc 0 T) :=
    AddCircle.exists_holderOnWith_parameterDerivativeHsPi g u w hw hproducer
  obtain ⟨C, hC⟩ := exists_joint_holder g
    ((spatialDerivative (ι := ι) g).continuous.comp_continuousOn hw) hD
  refine ⟨max A (max B C), ?_⟩
  intro p hp q hq
  change edist (p.time,
      scalarH1PiToContinuous g (u.toFun p.time) (p.space : AddCircle (1 : ℝ)),
      deriv (fun x : ℝ => scalarH1PiToContinuous g (u.toFun p.time)
        (x : AddCircle (1 : ℝ))) p.space)
    (q.time, scalarH1PiToContinuous g (u.toFun q.time) (q.space : AddCircle (1 : ℝ)),
      deriv (fun x : ℝ => scalarH1PiToContinuous g (u.toFun q.time)
        (x : AddCircle (1 : ℝ))) q.space) ≤ _
  rw [(hasDerivAt_realization g u w hproducer hp.1 p.space).deriv,
    (hasDerivAt_realization g u w hproducer hq.1 q.space).deriv]
  exact (holderOnWith_prodMk hA (holderOnWith_prodMk hB hC)) p hp q hq

theorem maximalRegularityDuhamelVectorMap_exists_holderOnWith_firstJet
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)
    (u₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℝ) + 2)))
    (F : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1)) T) :
    ∃ w : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 2),
      ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (show (1 : ℝ) ≤ 2 by norm_num)) (w t) =
        (maximalRegularityDuhamelVectorMap hT u₀ F).toFun t) ∧
      (w =ᵐ[timeMeasure T] fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (show (2 : ℝ) ≤ (1 : ℝ) + 2 by norm_num))
        (maximalRegularityDuhamelVectorField hT u₀ F t)) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ,
        HasDerivAt (fun y : ℝ => scalarH1PiToContinuous g
          ((maximalRegularityDuhamelVectorMap hT u₀ F).toFun t)
          (y : AddCircle (1 : ℝ)))
          (scalarH1PiToContinuous g
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorHsInclusion (show (1 : ℝ) ≤ ((1 : ℕ) : ℝ) by norm_num))
              (AddCircle.parameterDerivativeHsPi g 1
                (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
                  tensorHsInclusion (show ((1 : ℕ) : ℝ) + 1 ≤ 2 by norm_num)) (w t))))
            (x : AddCircle (1 : ℝ))) x) ∧
      ∃ C : ℝ≥0, HolderOnWith C (1 / 2)
        (fun p : ParabolicPoint ℝ => (p.time,
          scalarH1PiToContinuous g ((maximalRegularityDuhamelVectorMap hT u₀ F).toFun p.time)
            (p.space : AddCircle (1 : ℝ)),
          deriv (fun x : ℝ => scalarH1PiToContinuous g
            ((maximalRegularityDuhamelVectorMap hT u₀ F).toFun p.time)
            (x : AddCircle (1 : ℝ))) p.space))
        (parabolicCylinder (Icc 0 T) (Icc 0 1)) := by
  let u := maximalRegularityDuhamelVectorMap hT u₀ F
  obtain ⟨w, hw, hlo, hhi, _⟩ :=
    maximalRegularityDuhamelVectorMap_exists_holderOnWith_parameterDerivative
      (ι := ι) g hT u₀ F
  refine ⟨w, hw, hlo, hhi, ?_, ?_⟩
  · exact fun t ht x => hasDerivAt_realization (ι := ι) g u w hlo ht x
  · exact exists_holderOnWith_firstJet_of_timeH1 (ι := ι) g u w hw hlo

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end

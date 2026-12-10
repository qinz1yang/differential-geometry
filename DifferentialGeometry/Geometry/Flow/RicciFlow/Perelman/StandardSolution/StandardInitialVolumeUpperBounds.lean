module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.ScalarLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CarrierActionContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CarrierActionDilation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarLower
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.lRegAction_lower
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (b : ℝ) (hb : 0 ≤ b) (hbT : b ^ 2 ≤ T)
    (alpha : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3)
    (halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) (𝓡 3) 1 alpha) :
    (2 / 3 : ℝ) * b ^ 3 ≤ lRegularizedAction S.toSolutionOn T alpha 0 b := by
  have hTlife : ENNReal.ofReal T < S.lifetime :=
    ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos T).mp hT).2
  have hback (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      T - s ^ 2 ∈ S.domain := by
    have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb).mpr hs.2
    exact (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos (T - s ^ 2)).mpr
      ⟨sub_nonneg.mpr (hs2.trans hbT),
        (ENNReal.ofReal_le_ofReal (sub_le_self T (sq_nonneg s))).trans_lt hTlife⟩
  have hLag : IntervalIntegrable (lRegularizedLagrangian S.toSolutionOn T alpha) volume 0 b :=
    lRegLag_integrable_on_carrier S.toSolutionOn S.isSolutionOn.smoothMetric
      ⟨S.isSolutionOn.scalarCont⟩ T 0 b alpha halpha
      (fun s hs ↦ hback s (by simpa only [uIcc_of_le hb] using hs))
  have h := lRegularizedAction_ge_of_scalar_lower_bound (S := S.toSolutionOn)
    (T := T) (a := 0) (b := b) (B := -1) hb alpha
    (fun s hs ↦ by
      have hscalar : 1 ≤ S.toSolutionOn.scalar (T - s ^ 2) (alpha s) := by
        change 1 ≤ metricScalarAt (S.metric (T - s ^ 2)) (alpha s)
        exact S.one_le_scalar (T - s ^ 2) (hback s ⟨hs.1.le, hs.2.le⟩) (alpha s)
      linarith only [hscalar]) hLag
  have hleft : -(2 * (-1 : ℝ) / 3) * (b ^ 3 - 0 ^ 3) = (2 / 3 : ℝ) * b ^ 3 := by
    ring
  rwa [hleft] at h

theorem PartialStandardSolution.lCost_competitors_bddBelow
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (x y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3) (tau : ℝ) (htau : 0 ≤ tau) (htauT : tau ≤ T) :
    BddBelow {r : ℝ | ∃ alpha : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3,
      ContMDiff (modelWithCornersSelf ℝ ℝ) (𝓡 3) 1 alpha ∧
        alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
        lLength S.toSolutionOn T (squareRootReparametrization alpha) 0 tau = r} := by
  refine ⟨(2 / 3 : ℝ) * (Real.sqrt tau) ^ 3, ?_⟩
  rintro r ⟨alpha, halpha, _hstart, _hend, hr⟩
  rw [← hr, lLength_squareRootReparametrization_eq_lRegularizedAction (I := 𝓡 3) S.toSolutionOn T alpha tau htau]
  exact S.lRegAction_lower T hT (Real.sqrt tau) (Real.sqrt_nonneg tau)
    (by simpa only [Real.sq_sqrt htau] using htauT) alpha halpha

theorem PartialStandardSolution.lCost_competitors_nonempty
    (S : PartialStandardSolution) (T : ℝ)
    (x y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3) (tau : ℝ) (htau : 0 < tau) :
    ({r : ℝ | ∃ alpha : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3,
      ContMDiff (modelWithCornersSelf ℝ ℝ) (𝓡 3) 1 alpha ∧
        alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
        lLength S.toSolutionOn T (squareRootReparametrization alpha) 0 tau = r} : Set ℝ).Nonempty := by
  let b : ℝ := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  let alpha : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3 := fun s ↦ x + (s / b) • (y - x)
  have halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) (𝓡 3) 1 alpha := by
    have haff : ContDiff ℝ 1 alpha :=
      contDiff_const.add ((contDiff_id.div_const b).smul contDiff_const)
    exact haff.contMDiff
  have hstart : alpha 0 = x := by
    simp only [alpha, zero_div, zero_smul, add_zero]
  have hend : alpha (Real.sqrt tau) = y := by
    change x + (b / b) • (y - x) = y
    rw [div_self hb.ne', one_smul]
    abel
  exact ⟨lLength S.toSolutionOn T (squareRootReparametrization alpha) 0 tau,
    alpha, halpha, hstart, hend, rfl⟩

theorem PartialStandardSolution.lCost_lower
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (x y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3) (tau : ℝ) (htau : 0 < tau) (htauT : tau ≤ T) :
    (2 / 3 : ℝ) * (Real.sqrt tau) ^ 3 ≤ lCost S.toSolutionOn T x y tau := by
  let C : Set ℝ := {r : ℝ | ∃ beta : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3,
    ContMDiff (modelWithCornersSelf ℝ ℝ) (𝓡 3) 1 beta ∧
      beta 0 = x ∧ beta (Real.sqrt tau) = y ∧
      lLength S.toSolutionOn T (squareRootReparametrization beta) 0 tau = r}
  have hC : C.Nonempty :=
    S.lCost_competitors_nonempty T x y tau htau
  change (2 / 3 : ℝ) * (Real.sqrt tau) ^ 3 ≤ sInf C
  apply le_csInf hC
  rintro r ⟨beta, hbeta, _hstart, _hend, hr⟩
  rw [← hr, lLength_squareRootReparametrization_eq_lRegularizedAction (I := 𝓡 3) S.toSolutionOn T beta tau htau.le]
  exact S.lRegAction_lower T hT (Real.sqrt tau) (Real.sqrt_nonneg tau)
    (by simpa only [Real.sq_sqrt htau.le] using htauT) beta hbeta

theorem PartialStandardSolution.redLength_lower
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (x y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCarrierActionLower.E3) (tau : ℝ) (htau : 0 < tau) (htauT : tau ≤ T) :
    tau / 3 ≤ redLength S.toSolutionOn T x y tau := by
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have hden : 0 < 2 * Real.sqrt tau := mul_pos (by norm_num) hb
  have hcost := S.lCost_lower T hT x y tau htau htauT
  change tau / 3 ≤ lCost S.toSolutionOn T x y tau / (2 * Real.sqrt tau)
  apply (le_div_iff₀ hden).mpr
  calc
    tau / 3 * (2 * Real.sqrt tau) = (2 / 3 : ℝ) * tau * Real.sqrt tau := by ring
    _ = (2 / 3 : ℝ) * (Real.sqrt tau) ^ 2 * Real.sqrt tau := by
      rw [Real.sq_sqrt htau.le]
    _ = (2 / 3 : ℝ) * (Real.sqrt tau) ^ 3 := by ring
    _ ≤ lCost S.toSolutionOn T x y tau := hcost

end DifferentialGeometry.RicciFlow

end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCostSemicontinuity.E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.lCost_upperSemicontinuousWithinAt
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (x y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCostSemicontinuity.E3) (tau : ℝ) (htau : 0 < tau) (htauT : tau ≤ T) :
    UpperSemicontinuousWithinAt
      (fun r : ℝ ↦ lCost S.toSolutionOn T x y r) (Ioc 0 tau) tau := by
  rw [upperSemicontinuousWithinAt_iff]
  intro A hA
  obtain ⟨a, ⟨alpha, halpha, hstart, hend, ha⟩, haA⟩ :=
    exists_lt_of_csInf_lt (S.lCost_competitors_nonempty T x y tau htau) hA
  have hact : lRegularizedAction S.toSolutionOn T alpha 0 (Real.sqrt tau) < A := by
    rw [← lLength_squareRootReparametrization_eq_lRegularizedAction (I := 𝓡 3) S.toSolutionOn T alpha tau htau.le, ha]
    exact haA
  have hTpos : 0 < T := htau.trans_le htauT
  have hTlife : ENNReal.ofReal T < S.lifetime :=
    ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos T).mp hT).2
  have hcarrier : Icc (0 : ℝ) T ⊆ S.domain :=
    (Icc_subset_lifetimeInterval_iff S.lifetime S.lifetime_pos T hTpos.le).mpr hTlife
  have hslab : Icc (T - (Real.sqrt tau) ^ 2) T ⊆
      (lifetimeInterval S.lifetime S.lifetime_pos).carrier := by
    intro t ht
    apply hcarrier
    rw [Real.sq_sqrt htau.le] at ht
    exact ⟨(sub_nonneg.mpr htauT).trans ht.1, ht.2⟩
  have hdil := lRegAction_dilation_tendsto_on_carrier
    S.toSolutionOn S.isSolutionOn.smoothMetric ⟨S.isSolutionOn.scalarCont⟩
    T (Real.sqrt tau) (Real.sqrt_pos.mpr htau) hslab alpha halpha
  have hsqrt : Tendsto Real.sqrt (𝓝[Ioc (0 : ℝ) tau] tau)
      (𝓝[Ioc (0 : ℝ) (Real.sqrt tau)] (Real.sqrt tau)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨Real.sqrt_pos.mpr hr.1, Real.sqrt_le_sqrt hr.2⟩
  have hnear := (hdil.comp hsqrt).eventually (Iio_mem_nhds hact)
  filter_upwards [hnear, self_mem_nhdsWithin] with r hrA hr
  let beta : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCostSemicontinuity.E3 := fun s ↦ alpha (Real.sqrt tau * s / Real.sqrt r)
  have hbeta : ContMDiff (modelWithCornersSelf ℝ ℝ) (𝓡 3) 1 beta := by
    have hclock : ContDiff ℝ 1
        (fun s : ℝ ↦ Real.sqrt tau * s / Real.sqrt r) :=
      (contDiff_const.mul contDiff_id).div_const (Real.sqrt r)
    exact halpha.comp hclock.contMDiff
  have hbstart : beta 0 = x := by
    simpa only [beta, mul_zero, zero_div] using hstart
  have hbend : beta (Real.sqrt r) = y := by
    simpa only [beta, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hr.1).ne'] using hend
  have hcost : lCost S.toSolutionOn T x y r ≤
      lRegularizedAction S.toSolutionOn T beta 0 (Real.sqrt r) := by
    change sInf _ ≤ _
    apply csInf_le (S.lCost_competitors_bddBelow T hT x y r hr.1.le
      (hr.2.trans htauT))
    exact ⟨beta, hbeta, hbstart, hbend,
      lLength_squareRootReparametrization_eq_lRegularizedAction (I := 𝓡 3) S.toSolutionOn T beta r hr.1.le⟩
  exact hcost.trans_lt hrA

theorem PartialStandardSolution.redDensity_lowerSemicontinuousWithinAt
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (x y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCostSemicontinuity.E3) (tau : ℝ) (htau : 0 < tau) (htauT : tau ≤ T) :
    LowerSemicontinuousWithinAt
      (fun r : ℝ ↦ ENNReal.ofReal (redDensity S.toSolutionOn T x y r))
      (Ioc 0 tau) tau := by
  have hcost := S.lCost_upperSemicontinuousWithinAt T hT x y tau htau htauT
  have hred : UpperSemicontinuousWithinAt
      (fun r : ℝ ↦ redLength S.toSolutionOn T x y r) (Ioc 0 tau) tau := by
    rw [upperSemicontinuousWithinAt_iff]
    intro A hA
    have hden : 0 < 2 * Real.sqrt tau := mul_pos (by norm_num) (Real.sqrt_pos.mpr htau)
    have hgap : lCost S.toSolutionOn T x y tau < A * (2 * Real.sqrt tau) :=
      (div_lt_iff₀ hden).mp hA
    obtain ⟨C, hC, hCA⟩ := exists_between hgap
    have hnearCost := (upperSemicontinuousWithinAt_iff.mp hcost) C hC
    have hdenCont : ContinuousAt (fun r : ℝ ↦ A * (2 * Real.sqrt r)) tau :=
      continuousAt_const.mul (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
    have hnearDen : ∀ᶠ r in 𝓝[Ioc (0 : ℝ) tau] tau,
        C < A * (2 * Real.sqrt r) :=
      (hdenCont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hCA)
    filter_upwards [hnearCost, hnearDen, self_mem_nhdsWithin] with r hrC hrDen hr
    change lCost S.toSolutionOn T x y r / (2 * Real.sqrt r) < A
    exact (div_lt_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hr.1))).mpr
      (hrC.trans hrDen)
  let n : ℝ := Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.StandardCostSemicontinuity.E3
  have hlog : ContinuousAt (fun r : ℝ ↦ (n / 2) * Real.log r) tau :=
    continuousAt_const.mul (Real.continuousAt_log htau.ne')
  have hsum : UpperSemicontinuousWithinAt
      (fun r : ℝ ↦ redLength S.toSolutionOn T x y r +
        (n / 2) * Real.log r + (n / 2) * Real.log (4 * Real.pi))
      (Ioc 0 tau) tau :=
    (hred.add hlog.continuousWithinAt.upperSemicontinuousWithinAt).add
      upperSemicontinuousWithinAt_const
  have houter : Continuous (fun q : ℝ ↦ Real.exp (-q)) :=
    Real.continuous_exp.comp continuous_neg
  have hanti : Antitone (fun q : ℝ ↦ Real.exp (-q)) :=
    fun _ _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg hab)
  have hexp := houter.continuousAt.comp_upperSemicontinuousWithinAt_antitone hsum hanti
  have hof := ENNReal.continuous_ofReal.continuousAt.comp_lowerSemicontinuousWithinAt
    hexp (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab)
  have heq : (ENNReal.ofReal ∘ (fun q : ℝ ↦ Real.exp (-q)) ∘
      fun r : ℝ ↦ redLength S.toSolutionOn T x y r +
        (n / 2) * Real.log r + (n / 2) * Real.log (4 * Real.pi)) =
      fun r : ℝ ↦ ENNReal.ofReal (redDensity S.toSolutionOn T x y r) := by
    funext r
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    dsimp only [Function.comp_apply, redDensity, n]
    ring
  rw [heq] at hof
  exact hof

end DifferentialGeometry.RicciFlow

end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Function MeasureTheory Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 := EuclideanSpace ℝ (Fin 3)

private local instance : MeasurableSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 := borel DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3
private local instance : BorelSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 := ⟨rfl⟩

private def standardVolumeIdentity : PartialDiffeomorph (𝓡 3) (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 1 where
  toPartialEquiv := PartialEquiv.refl DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

private theorem standardVolume_modelHaar
    (S : PartialStandardSolution) (T : ℝ) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) (tau : ℝ) :
    DifferentialGeometry.RicciFlow.redVolume S.toSolutionOn T x tau =
      ∫⁻ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3,
        ENNReal.ofReal (paramDensity (S.metric (T - tau)) standardVolumeIdentity y) *
          ENNReal.ofReal (redDensity S.toSolutionOn T x y tau)
        ∂Analysis.Integration.Measure.Chart.modelHaar (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) := by
  have h := riemVol_param_lint (S.metric (T - tau)) standardVolumeIdentity
    (fun y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 ↦ ENNReal.ofReal (redDensity S.toSolutionOn T x y tau))
    (B := univ) MeasurableSet.univ (subset_refl _)
  unfold DifferentialGeometry.RicciFlow.redVolume
  rw [show S.toSolutionOn.metric (T - tau) = S.metric (T - tau) from rfl]
  simpa only [standardVolumeIdentity, PartialEquiv.refl_coe, image_id, id_eq,
    Measure.restrict_univ] using h

private theorem standardVolume_metricDensity_continuousOn
    (S : PartialStandardSolution) (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) :
    ContinuousOn
      (fun t : ℝ ↦ paramDensity (S.metric t) standardVolumeIdentity y) S.domain := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmetric : Continuous (fun t : S.domain ↦ Geometry.Metric.Family.cartesianMetricFamily S.metric (t, y)) :=
    S.smooth.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
      (fun t ↦ ⟨t.property, mem_univ y⟩)
  have hgram : Continuous
      (fun t : S.domain ↦ paramGramMatrix (S.metric t) standardVolumeIdentity y) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hpair := (hmetric.clm_apply (continuous_const (y := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 i))).clm_apply
      (continuous_const (y := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 j))
    change Continuous (fun t : S.domain ↦
      (S.metric t).inner y (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 i) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 j)) at hpair
    have heq : (fun t : S.domain ↦
        paramGramMatrix (S.metric t) standardVolumeIdentity y i j) =
        (fun t : S.domain ↦ (S.metric t).inner y
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 i) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 j)) := by
      funext t
      change (S.metric t).inner y
        (mfderiv (𝓡 3) (𝓡 3) id y (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 i))
        (mfderiv (𝓡 3) (𝓡 3) id y (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 j)) = _
      rw [mfderiv_id]
      rfl
    rw [heq]
    exact hpair
  exact Real.continuous_sqrt.comp hgram.matrix_det

private theorem standardVolume_regular_slab
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (tau : ℝ) (htauT : tau < T) :
    Icc (T - tau) T ⊆ (lifetimeInterval S.lifetime S.lifetime_pos).regular := by
  have hTlife := ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos T).mp hT).2
  intro t ht
  exact (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos t).mpr
    ⟨(sub_pos.mpr htauT).trans_le ht.1,
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt hTlife⟩

private theorem standardVolume_integrand_measurable
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (K : ℝ) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) (tau : ℝ) (htau : 0 < tau) (htauT : tau < T)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3,
      normSq0S (I := 𝓡 3) (S.toSolutionOn.metric t) y 4
        (S.toSolutionOn.rm04 t y) ≤ K) :
    Measurable (fun y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 ↦
      ENNReal.ofReal (paramDensity (S.metric (T - tau)) standardVolumeIdentity y) *
        ENNReal.ofReal (redDensity S.toSolutionOn T x y tau)) := by
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) := ⟨by simp⟩
  have hcostChart := lCost_chart_lip_of_rm (I := 𝓡 3)
    S.toSolutionOn S.isSolutionOn K T (S.complete T hT) x tau htau
    (standardVolume_regular_slab S T hT tau htauT) hRm x
  have hcost : Continuous (fun y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 ↦ lCost S.toSolutionOn T x y tau) := by
    simpa only [extChartAt_model_space_eq_id,
      PartialEquiv.refl_target, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, continuousOn_univ] using hcostChart.continuousOn
  have hred : Continuous (fun y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 ↦ redDensity S.toSolutionOn T x y tau) := by
    unfold redDensity redLength
    exact Real.continuous_exp.comp
      (((hcost.div_const (2 * Real.sqrt tau)).neg.sub continuous_const).sub continuous_const)
  have hmetric : Continuous
      (fun y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 ↦ paramDensity (S.metric (T - tau)) standardVolumeIdentity y) :=
    continuousOn_univ.mp (paramDensity_contOn (S.metric (T - tau)) standardVolumeIdentity)
  exact (ENNReal.measurable_ofReal.comp hmetric.measurable).mul
    (ENNReal.measurable_ofReal.comp hred.measurable)

theorem PartialStandardSolution.redVolume_initial_le_liminf
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (hTpos : 0 < T) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) (tau : ℕ → ℝ)
    (htau : ∀ n, 0 < tau n ∧ tau n < T)
    (hlim : Tendsto tau atTop (𝓝 T)) :
    DifferentialGeometry.RicciFlow.redVolume S.toSolutionOn T x T ≤
      liminf (fun n ↦ DifferentialGeometry.RicciFlow.redVolume
        S.toSolutionOn T x (tau n)) atTop := by
  have hTlife := ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos T).mp hT).2
  have hcarrier : Icc (0 : ℝ) T ⊆ S.domain :=
    (Icc_subset_lifetimeInterval_iff S.lifetime S.lifetime_pos T hTpos.le).mpr hTlife
  have hzero : (0 : ℝ) ∈ S.domain := hcarrier ⟨le_rfl, hTpos.le⟩
  obtain ⟨K, _hK, hbound⟩ := S.curvature_bound T hTpos.le hTlife
  have hRmClosed : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3,
      normSq0S (I := 𝓡 3) (S.toSolutionOn.metric t) y 4
        (S.toSolutionOn.rm04 t y) ≤ K ^ 2 := by
    intro t ht y
    change normSq0S (S.metric t) y 4 (metricRm04 (S.metric t) y) ≤ K ^ 2
    exact (Real.sqrt_le_iff.mp (hbound t ht y)).2
  let F : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3 → ℝ≥0∞ := fun r y ↦
    ENNReal.ofReal (paramDensity (S.metric (T - r)) standardVolumeIdentity y) *
      ENNReal.ofReal (redDensity S.toSolutionOn T x y r)
  have hmeas (n : ℕ) : Measurable (F (tau n)) := by
    apply standardVolume_integrand_measurable S T hT (K ^ 2) x (tau n)
      (htau n).1 (htau n).2
    intro t ht y
    exact hRmClosed t ⟨(sub_nonneg.mpr (htau n).2.le).trans ht.1, ht.2⟩ y
  have hclock : Tendsto tau atTop (𝓝[Ioc (0 : ℝ) T] T) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall (fun n ↦ ⟨(htau n).1, (htau n).2.le⟩)⟩
  have hphysical : Tendsto (fun n ↦ T - tau n) atTop (𝓝[S.domain] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hlim, ?_⟩
    exact Eventually.of_forall (fun n ↦ hcarrier
      ⟨(sub_pos.mpr (htau n).2).le, sub_le_self T (htau n).1.le⟩)
  have hpoint (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) : F T y ≤ liminf (fun n ↦ F (tau n) y) atTop := by
    have hmetric : Tendsto
        (fun n ↦ ENNReal.ofReal
          (paramDensity (S.metric (T - tau n)) standardVolumeIdentity y))
        atTop (𝓝 (ENNReal.ofReal (paramDensity (S.metric 0) standardVolumeIdentity y))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((standardVolume_metricDensity_continuousOn S y 0 hzero).tendsto.comp hphysical)
    have hweight : ENNReal.ofReal (redDensity S.toSolutionOn T x y T) ≤
        liminf (fun n ↦ ENNReal.ofReal
          (redDensity S.toSolutionOn T x y (tau n))) atTop :=
      (S.redDensity_lowerSemicontinuousWithinAt T hT x y T hTpos le_rfl).le_liminf.trans
        hclock.liminf_le_liminf_comp
    have hmul := ENNReal.le_liminf_mul
      (u := fun n ↦ ENNReal.ofReal
        (paramDensity (S.metric (T - tau n)) standardVolumeIdentity y))
      (v := fun n ↦ ENNReal.ofReal (redDensity S.toSolutionOn T x y (tau n)))
      (f := atTop)
    rw [hmetric.liminf_eq, Pi.mul_def] at hmul
    simpa only [F, sub_self, Pi.mul_apply] using
      (mul_le_mul (le_rfl : ENNReal.ofReal (paramDensity (S.metric 0) standardVolumeIdentity y) ≤ _)
        hweight (by positivity) (by positivity)).trans hmul
  calc
    DifferentialGeometry.RicciFlow.redVolume S.toSolutionOn T x T =
        ∫⁻ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3, F T y ∂Analysis.Integration.Measure.Chart.modelHaar (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) := standardVolume_modelHaar S T x T
    _ ≤ ∫⁻ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3, liminf (fun n ↦ F (tau n) y) atTop ∂Analysis.Integration.Measure.Chart.modelHaar (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) :=
      lintegral_mono hpoint
    _ ≤ liminf (fun n ↦ ∫⁻ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3, F (tau n) y ∂Analysis.Integration.Measure.Chart.modelHaar (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3)) atTop :=
      lintegral_liminf_le hmeas
    _ = liminf (fun n ↦ DifferentialGeometry.RicciFlow.redVolume
        S.toSolutionOn T x (tau n)) atTop := by
      congr 1
      funext n
      exact (standardVolume_modelHaar S T x (tau n)).symm

theorem PartialStandardSolution.redVolume_initial_le
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) (tau : ℝ) (htau : 0 < tau) (htauT : tau < T) :
    DifferentialGeometry.RicciFlow.redVolume S.toSolutionOn T x T ≤
      DifferentialGeometry.RicciFlow.redVolume S.toSolutionOn T x tau := by
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) := ⟨by simp⟩
  have hTpos : 0 < T := htau.trans htauT
  have hTlife := ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos T).mp hT).2
  obtain ⟨K, _hK, hbound⟩ := S.curvature_bound T hTpos.le hTlife
  have hRm : ∀ sigma : ℝ, 0 < sigma →
      Icc (T - sigma) T ⊆ (lifetimeInterval S.lifetime S.lifetime_pos).regular →
      ∃ K' : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3,
        normSq0S (I := 𝓡 3) (S.toSolutionOn.metric t) y 4
          (S.toSolutionOn.rm04 t y) ≤ K' := by
    intro sigma _hsigma hslab
    refine ⟨K ^ 2, ?_⟩
    intro t ht y
    have htpos := ((mem_lifetimeInterval_regular S.lifetime S.lifetime_pos t).mp
      (hslab ht)).1
    change normSq0S (S.metric t) y 4 (metricRm04 (S.metric t) y) ≤ K ^ 2
    exact (Real.sqrt_le_iff.mp (hbound t ⟨htpos.le, ht.2⟩ y)).2
  let u : ℕ → ℝ := fun n ↦ T - (T - tau) * (1 / ((n : ℝ) + 1))
  have hu (n : ℕ) : tau ≤ u n ∧ u n < T := by
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfracpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hfracle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one hden).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    have hdiff : 0 < T - tau := sub_pos.mpr htauT
    have hprod := mul_le_mul_of_nonneg_left hfracle hdiff.le
    have hprodpos := mul_pos hdiff hfracpos
    constructor <;> dsimp only [u] <;> nlinarith
  have hup (n : ℕ) : 0 < u n ∧ u n < T := ⟨htau.trans_le (hu n).1, (hu n).2⟩
  have hulim : Tendsto u atTop (𝓝 T) := by
    simpa only [u, mul_zero, sub_zero] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
  have hanti (n : ℕ) :
      DifferentialGeometry.RicciFlow.redVolume S.toSolutionOn T x (u n) ≤
        DifferentialGeometry.RicciFlow.redVolume S.toSolutionOn T x tau :=
    redVolume_anti_of_rm (I := 𝓡 3) S.toSolutionOn S.isSolutionOn T
      (S.complete T hT) x hRm htau (hu n).1
      (standardVolume_regular_slab S T hT (u n) (hu n).2)
  exact (S.redVolume_initial_le_liminf T hT hTpos x u hup hulim).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hanti).frequently)

theorem PartialStandardSolution.redVolume_initial_le_one
    (S : PartialStandardSolution) (T : ℝ) (hT : T ∈ S.domain)
    (hTpos : 0 < T) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) :
    DifferentialGeometry.RicciFlow.redVolume S.toSolutionOn T x T ≤ 1 := by
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3) := ⟨by simp⟩
  have hTlife := ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos T).mp hT).2
  obtain ⟨K, _hK, hbound⟩ := S.curvature_bound T hTpos.le hTlife
  have hRm : ∀ sigma : ℝ, 0 < sigma →
      Icc (T - sigma) T ⊆ (lifetimeInterval S.lifetime S.lifetime_pos).regular →
      ∃ K' : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialVolumeUpperBounds.E3,
        normSq0S (I := 𝓡 3) (S.toSolutionOn.metric t) y 4
          (S.toSolutionOn.rm04 t y) ≤ K' := by
    intro sigma _hsigma hslab
    refine ⟨K ^ 2, ?_⟩
    intro t ht y
    have htpos := ((mem_lifetimeInterval_regular S.lifetime S.lifetime_pos t).mp
      (hslab ht)).1
    change normSq0S (S.metric t) y 4 (metricRm04 (S.metric t) y) ≤ K ^ 2
    exact (Real.sqrt_le_iff.mp (hbound t ⟨htpos.le, ht.2⟩ y)).2
  have hhalfpos : 0 < T / 2 := by positivity
  have hhalfT : T / 2 < T := by linarith
  exact (S.redVolume_initial_le T hT x (T / 2) hhalfpos hhalfT).trans
    (redVolume_le_one_of_rm (I := 𝓡 3) S.toSolutionOn S.isSolutionOn T
      (S.complete T hT) x hRm (T / 2) hhalfpos
      (standardVolume_regular_slab S T hT (T / 2) hhalfT))

end DifferentialGeometry.RicciFlow

end

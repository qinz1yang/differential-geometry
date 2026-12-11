module

public import DifferentialGeometry.Analysis.ODE.Comparison.DiniIntegral
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostDistanceSlope
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostDistanceBound

@[expose] public section

open DifferentialGeometry.Analysis.Integration

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set MeasureTheory intervalIntegral
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance reducedCostChangingTopology : TopologicalSpace F.M := F.topology
local instance reducedCostChangingCharted : ChartedSpace H F.M := F.charted
local instance reducedCostChangingSmooth : IsManifold I ∞ F.M := F.smooth
local instance reducedCostChangingT2 : T2Space F.M := F.t2
local instance reducedCostChangingSigma : SigmaCompactSpace F.M := F.sigmaCompact

def ReducedCostChangingDistanceBound
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) : Prop :=
  ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F → ∀ (hdim : Module.finrank ℝ E = 3),
    let _ := hdim
    ∀ (x a b : F.M) {tau : ℝ}, 0 < tau →
      redLength F.S 0 x b tau ≤ redLength F.S 0 x a tau →
      1 + redLength F.S 0 x b tau <
          collapsedVolumeChi *
            ((riemannianEDistOf (F.S.metric (-tau)) a b).toReal) ^ 2 / tau →
        ∃ D : ℝ → ℝ,
          D 0 = 0 ∧
          D 1 = (Real.sqrt tau)⁻¹ *
            (riemannianEDistOf (F.S.metric (-tau)) a b).toReal ∧
          ContinuousOn D (Icc 0 1) ∧
          (∀ c ∈ Ioc (0 : ℝ) 1, AbsolutelyContinuousOnInterval D c 1) ∧
          ∀ t ∈ Ioo (0 : ℝ) 1, ∀ eps : ℝ, 0 < eps →
            ∀ᶠ s in 𝓝[>] t,
              slope D t s ≤
                ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) *
                    t ^ (-(3 / 4) : ℝ) +
                  4 * Real.sqrt 3 * t ^ (-(1 / 4) : ℝ) + 3 * t ^ ((1 / 4) : ℝ)) *
                  Real.sqrt (redLength F.S 0 x b tau + 1) +
                Real.sqrt 3 * t ^ (-(3 / 4) : ℝ) *
                  Real.sqrt (redLength F.S 0 x a tau + 1) + eps

theorem collapsedVolumeChi_eq_blueprint_two_point_constant :
    collapsedVolumeChi = (576 * ((3 : ℝ) + 1) ^ 2)⁻¹ := by
  norm_num [collapsedVolumeChi]

theorem collapsedVolumeChi_mul_two_point_denominator :
    collapsedVolumeChi * 9216 = 1 := by
  norm_num [collapsedVolumeChi]

theorem reducedCostDistanceEikonal_of_changingDistance
    (h : ReducedCostChangingDistanceBound (I := I) F) :
    ReducedCostDistanceEikonal (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x a b tau htau hle hfar
  obtain ⟨D, hD0, hD1, hcont, hac, hdini⟩ := h hF hdim x a b htau hle hfar
  let G : ℝ → ℝ := fun t =>
    ((4 + 2 * ((Module.finrank ℝ E : ℝ) - 1) + Real.sqrt 3) * t ^ (-(3 / 4) : ℝ) +
      4 * Real.sqrt 3 * t ^ (-(1 / 4) : ℝ) + 3 * t ^ ((1 / 4) : ℝ)) *
      Real.sqrt (redLength F.S 0 x b tau + 1) +
    Real.sqrt 3 * t ^ (-(3 / 4) : ℝ) * Real.sqrt (redLength F.S 0 x a tau + 1)
  have hGint : IntervalIntegrable G volume 0 1 :=
    intervalIntegrable_reducedCostDistanceGrowthIntegrand (E := E)
      (Lm := redLength F.S 0 x b tau) (LM := redLength F.S 0 x a tau)
  have hstep := ContinuousOn.sub_le_integral_of_dini_le (f := D) (g := G) (a := 0) (b := 1)
    (by norm_num) hcont hac hGint hdini
  have hmain : (Real.sqrt tau)⁻¹ *
      (riemannianEDistOf (F.S.metric (-tau)) a b).toReal ≤ ∫ s in (0 : ℝ)..1, G s := by
    have h' : D 1 - D 0 ≤ ∫ s in (0 : ℝ)..1, G s := hstep
    rwa [hD1, hD0, sub_zero] at h'
  simpa only [G] using hmain

theorem reducedCostDistanceBound_of_changingDistance
    (h : ReducedCostChangingDistanceBound (I := I) F) :
    ReducedCostDistanceBound (I := I) F :=
  reducedCostDistanceBound_of_eikonal (I := I) F
    (reducedCostDistanceEikonal_of_changingDistance (I := I) F h)

theorem ancientKappaThree_reducedCost_two_point_of_changingDistance
    (h : ReducedCostChangingDistanceBound (I := I) F)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) :=
  ancientKappaThree_reducedCost_two_point_of_distanceBound (I := I) F
    (reducedCostDistanceBound_of_changingDistance (I := I) F h) hF hdim p q htau

theorem reducedCostChangingDistanceBound_of_slope
    (h : ReducedCostDistanceSlope (I := I) F) :
    ReducedCostChangingDistanceBound (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x a b tau htau hle hfar
  obtain ⟨gamma₁, gamma₂, h0₁, h0₂, h1₁, h1₂, hcont, hac, hdini⟩ :=
    h hF hdim x a b htau hle hfar
  refine ⟨fun s : ℝ => (Real.sqrt tau)⁻¹ *
      (riemannianEDistOf (F.S.metric (-(tau * s))) (gamma₁ s) (gamma₂ s)).toReal,
    ?_, ?_, hcont, hac, hdini⟩
  · dsimp only
    rw [mul_zero, neg_zero, h0₁, h0₂, riemannianEDistOf_self, ENNReal.toReal_zero, mul_zero]
  · dsimp only
    rw [mul_one, h1₁, h1₂]

theorem reducedCostChangingDistanceBound_of_growth
    (h : ReducedCostDistanceGrowth (I := I) F) :
    ReducedCostChangingDistanceBound (I := I) F :=
  reducedCostChangingDistanceBound_of_slope (I := I) F
    (reducedCostDistanceSlope_of_growth (I := I) F h)

theorem ancientKappaThree_reducedCost_two_point_self {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.metric (-tau)) p p).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p p tau / (2 * Real.sqrt tau) := by
  refine reducedCost_two_point_of_near_regime (I := I) F hF p p htau
    (c := collapsedVolumeChi) ?_
  have hself : (riemannianEDistOf (F.S.metric (-tau)) p p).toReal = 0 := by
    rw [riemannianEDistOf_self, ENNReal.toReal_zero]
  rw [hself]
  have hscalar : ∀ s ∈ Icc 0 tau, ∀ y : F.M, 0 ≤ F.S.scalar (0 - s) y := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro s hs y
    have hmem : -s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
      rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
      exact Set.mem_Iic.mpr (by linarith [hs.1])
    simpa only [zero_sub] using (hC (-s) hmem y).1
  have hnonneg : 0 ≤ lCost F.S 0 p p tau :=
    lCost_nonneg_of_scalar_nonneg F.S 0 htau.le hscalar p p
  have hquot : 0 ≤ lCost F.S 0 p p tau / (2 * Real.sqrt tau) :=
    div_nonneg hnonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg tau))
  have hzero : collapsedVolumeChi * (0 : ℝ) ^ 2 / tau = 0 := by norm_num
  rw [hzero]
  linarith only [hquot]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section


open DifferentialGeometry.Analysis.Integration


open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance reducedCostPoleBoundTopology : TopologicalSpace F.M := F.topology
local instance reducedCostPoleBoundCharted : ChartedSpace H F.M := F.charted
local instance reducedCostPoleBoundSmooth : IsManifold I ∞ F.M := F.smooth
local instance reducedCostPoleBoundT2 : T2Space F.M := F.t2
local instance reducedCostPoleBoundSigma : SigmaCompactSpace F.M := F.sigmaCompact

private def ReducedCostPoleBound
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) : Prop :=
  ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F → ∀ (hdim : Module.finrank ℝ E = 3),
    let _ := hdim
    ∀ (x b : F.M) {tau : ℝ}, 0 < tau →
      collapsedVolumeChi *
          ((riemannianEDistOf (F.S.metric (-tau)) x b).toReal) ^ 2 / tau - 1 ≤
        lCost F.S 0 x x tau / (2 * Real.sqrt tau) +
          lCost F.S 0 x b tau / (2 * Real.sqrt tau)

omit [I.Boundaryless] in
private theorem reducedCostPoleBound_of_additiveBound
    (h : ReducedCostAdditiveBound (I := I) F) : ReducedCostPoleBound (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x b tau htau
  have hkey := h hF hdim x x b htau
  linarith

omit [I.Boundaryless] in
private theorem ancientKappaThree_reducedCost_two_point_of_poleBound
    (h : ReducedCostPoleBound (I := I) F)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) := by
  have hkey := h hF hdim p q htau
  linarith

omit [I.Boundaryless] in
private theorem reducedCost_poleBound_self {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.metric (-tau)) x x).toReal) ^ 2 / tau - 1 ≤
      lCost F.S 0 x x tau / (2 * Real.sqrt tau) +
        lCost F.S 0 x x tau / (2 * Real.sqrt tau) := by
  have hself : (riemannianEDistOf (F.S.metric (-tau)) x x).toReal = 0 := by
    rw [riemannianEDistOf_self, ENNReal.toReal_zero]
  have hscalar : ∀ s ∈ Icc 0 tau, ∀ y : F.M, 0 ≤ F.S.scalar (0 - s) y := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro s hs y
    have hmem : -s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
      rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
      exact Set.mem_Iic.mpr (by linarith [hs.1])
    simpa only [zero_sub] using (hC (-s) hmem y).1
  have hnonneg : 0 ≤ lCost F.S 0 x x tau :=
    lCost_nonneg_of_scalar_nonneg F.S 0 htau.le hscalar x x
  have hquot : 0 ≤ lCost F.S 0 x x tau / (2 * Real.sqrt tau) :=
    div_nonneg hnonneg (by positivity)
  rw [hself]
  norm_num
  linarith

end

section


open DifferentialGeometry.Analysis.Integration


open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance reducedCostTwoPointReductionTopology : TopologicalSpace F.M := F.topology
local instance reducedCostTwoPointReductionCharted : ChartedSpace H F.M := F.charted
local instance reducedCostTwoPointReductionSmooth : IsManifold I ∞ F.M := F.smooth
local instance reducedCostTwoPointReductionT2 : T2Space F.M := F.t2
local instance reducedCostTwoPointReductionSigma : SigmaCompactSpace F.M := F.sigmaCompact

private def ReducedCostPoleFarBound
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) : Prop :=
  ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F → ∀ (hdim : Module.finrank ℝ E = 3),
    let _ := hdim
    ∀ (x b : F.M) {tau : ℝ}, 0 < tau →
      1 + redLength F.S 0 x x tau <
          collapsedVolumeChi *
            ((riemannianEDistOf (F.S.metric (-tau)) x b).toReal) ^ 2 / tau →
        collapsedVolumeChi *
            ((riemannianEDistOf (F.S.metric (-tau)) x b).toReal) ^ 2 / tau - 1 ≤
          lCost F.S 0 x x tau / (2 * Real.sqrt tau) +
            lCost F.S 0 x b tau / (2 * Real.sqrt tau)

omit [I.Boundaryless] in
private theorem reducedCostPoleFarBound_of_poleBound
    (h : ReducedCostPoleBound (I := I) F) : ReducedCostPoleFarBound (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x b tau htau _
  exact h hF hdim x b htau

omit [I.Boundaryless] in
private theorem reducedCostPoleBound_of_poleFarBound
    (h : ReducedCostPoleFarBound (I := I) F) : ReducedCostPoleBound (I := I) F := by
  intro kappa hF hdim
  dsimp only
  intro x b tau htau
  by_cases hfar : 1 + redLength F.S 0 x x tau <
      collapsedVolumeChi * ((riemannianEDistOf (F.S.metric (-tau)) x b).toReal) ^ 2 / tau
  · exact h hF hdim x b htau hfar
  · have hnear := reducedCost_two_point_of_near_regime (I := I) F hF x b htau
      (c := collapsedVolumeChi) ?_
    · linarith
    · simpa only [redLength] using le_of_not_gt hfar

omit [I.Boundaryless] in
private theorem reducedCostPoleBound_iff_poleFarBound :
    ReducedCostPoleBound (I := I) F ↔ ReducedCostPoleFarBound (I := I) F :=
  ⟨reducedCostPoleFarBound_of_poleBound (I := I) F,
    reducedCostPoleBound_of_poleFarBound (I := I) F⟩

omit [I.Boundaryless] in
private theorem ancientKappaThree_reducedCost_two_point_of_poleFarBound
    (h : ReducedCostPoleFarBound (I := I) F)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) :=
  ancientKappaThree_reducedCost_two_point_of_poleBound (I := I) F
    (reducedCostPoleBound_of_poleFarBound (I := I) F h) hF hdim p q htau

omit [I.Boundaryless] in
private theorem ancientKappaThree_reducedCost_two_point_of_not_far
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau)
    (hnear : ¬ 1 + redLength F.S 0 p p tau <
      collapsedVolumeChi * ((riemannianEDistOf (F.S.metric (-tau)) p q).toReal) ^ 2 / tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) := by
  refine reducedCost_two_point_of_near_regime (I := I) F hF p q htau
    (c := collapsedVolumeChi) ?_
  simpa only [redLength] using le_of_not_gt hnear

omit [I.Boundaryless] in
private theorem reducedCostPoleFarBound_of_additiveBound
    (h : ReducedCostAdditiveBound (I := I) F) : ReducedCostPoleFarBound (I := I) F :=
  reducedCostPoleFarBound_of_poleBound (I := I) F
    (reducedCostPoleBound_of_additiveBound (I := I) F h)

omit [I.Boundaryless] in
private theorem reducedCostPoleFarBound_of_distanceBound
    (h : ReducedCostDistanceBound (I := I) F) : ReducedCostPoleFarBound (I := I) F :=
  reducedCostPoleFarBound_of_additiveBound (I := I) F
    (reducedCostAdditiveBound_of_distanceBound (I := I) F h)

omit [I.Boundaryless] in
private theorem reducedCostPoleFarBound_of_distanceSlope
    (h : ReducedCostDistanceSlope (I := I) F) : ReducedCostPoleFarBound (I := I) F :=
  reducedCostPoleFarBound_of_distanceBound (I := I) F
    (reducedCostDistanceBound_of_slope (I := I) F h)

omit [I.Boundaryless] in
private theorem reducedCostPoleFarBound_of_distanceGrowth
    (h : ReducedCostDistanceGrowth (I := I) F) : ReducedCostPoleFarBound (I := I) F :=
  reducedCostPoleFarBound_of_distanceSlope (I := I) F
    (reducedCostDistanceSlope_of_growth (I := I) F h)

private theorem exists_far_pole_data :
    ∃ D Lm LM : ℝ, 0 ≤ D ∧ 0 ≤ Lm ∧ 0 ≤ LM ∧
      1 + Lm < collapsedVolumeChi * D ^ 2 ∧
      collapsedVolumeChi * D ^ 2 - 1 = Lm + LM ∧ 0 < LM := by
  refine ⟨288, 3, 5, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · norm_num [collapsedVolumeChi]
  · norm_num [collapsedVolumeChi]

private theorem exists_far_pole_data_not_near :
    ∃ D Lm : ℝ, 0 ≤ D ∧ 0 ≤ Lm ∧ 1 + Lm < collapsedVolumeChi * D ^ 2 ∧
      ¬ collapsedVolumeChi * D ^ 2 ≤ 1 + Lm := by
  refine ⟨288, 3, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [collapsedVolumeChi]
  · norm_num [collapsedVolumeChi]

private theorem exists_far_pole_data_not_bound :
    ∃ D Lm : ℝ, 0 ≤ D ∧ 0 ≤ Lm ∧ 1 + Lm < collapsedVolumeChi * D ^ 2 ∧
      ¬ collapsedVolumeChi * D ^ 2 - 1 ≤ Lm := by
  refine ⟨1000, 0, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [collapsedVolumeChi]
  · norm_num [collapsedVolumeChi]

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

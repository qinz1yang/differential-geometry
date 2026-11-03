module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence
public import DifferentialGeometry.Geometry.Metric.InjectivityRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompleteNoncollapseScope

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Riemannian
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

private abbrev StandardParabolicNoncollapse.E3 := EuclideanSpace ℝ (Fin 3)

def parabolicCapCurvatureBound : ℝ :=
  Classical.choose (DifferentialGeometry.RicciFlow.StandardCap.exists_pos_bound_iterCov_metricRm04 0)

def parabolicCapInjectivityBound : ℝ :=
  Classical.choose DifferentialGeometry.RicciFlow.StandardCap.exists_pos_le_intrinsicInjectivityRadius

def standardParabolicNoncollapseCoeff : ℝ :=
  boundedGeometryNoncollapseCoeff 3 1 parabolicCapCurvatureBound parabolicCapInjectivityBound

theorem standardParabolicNoncollapseCoeff_pos : 0 < standardParabolicNoncollapseCoeff := by
  have hK : 0 < parabolicCapCurvatureBound :=
    (Classical.choose_spec
      (DifferentialGeometry.RicciFlow.StandardCap.exists_pos_bound_iterCov_metricRm04 0)).1
  have hc : 0 < parabolicCapInjectivityBound :=
    (Classical.choose_spec
      DifferentialGeometry.RicciFlow.StandardCap.exists_pos_le_intrinsicInjectivityRadius).1
  exact boundedGeometryNoncollapseCoeff_pos 3 1 _ _ zero_lt_one hK hc

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem standard_uniform_parabolic_noncollapse :
    Nonempty StandardSolution ∧ 0 < standardParabolicNoncollapseCoeff ∧
      ∀ S : PartialStandardSolution,
        ∀ time : RealTimeInterval.FlowTime (lifetimeInterval S.lifetime S.lifetime_pos),
          (time : ℝ) < 1 → ∀ B : FlowMetricBall S.toSolutionOn time,
            B.radius ≤ 1 →
            Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ S.domain →
            (∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B.set,
              Real.sqrt (FlowMetricBall.rmNormSq S.toSolutionOn t z) ≤ (B.radius ^ 2)⁻¹) →
            B.IsKappaNoncollapsed standardParabolicNoncollapseCoeff := by
  let : NeZero (Module.finrank ℝ StandardParabolicNoncollapse.E3) := ⟨by simp⟩
  have hK : 0 < parabolicCapCurvatureBound :=
    (Classical.choose_spec
      (DifferentialGeometry.RicciFlow.StandardCap.exists_pos_bound_iterCov_metricRm04 0)).1
  have hc : 0 < parabolicCapInjectivityBound :=
    (Classical.choose_spec
      DifferentialGeometry.RicciFlow.StandardCap.exists_pos_le_intrinsicInjectivityRadius).1
  refine ⟨standard_solution_nonempty, standardParabolicNoncollapseCoeff_pos, ?_⟩
  intro S time htimeOne B hradius hslab hRm
  have htime := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos (time : ℝ)).mp
    time.property
  obtain ⟨T, htimeT, hT1, hTpos, hTlife⟩ :
      ∃ T : ℝ, (time : ℝ) < T ∧ T ≤ 1 ∧ 0 < T ∧ ENNReal.ofReal T < S.lifetime := by
    obtain ⟨r, _hr0, htr, hrl⟩ := ENNReal.lt_iff_exists_real_btwn.mp htime.2
    have htr' : (time : ℝ) < r :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg htime.1).mp htr
    refine ⟨min r 1, lt_min htr' htimeOne, min_le_right _ _, ?_, ?_⟩
    · exact lt_of_le_of_lt htime.1 (lt_min htr' htimeOne)
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hrl
  let D := lifetimeInterval (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hTpos)
  let S' := S.toSolutionOn.timeRestrict D
  have hS' : IsSolutionOn S' :=
    (isSolutionOn_lifetime_restrict (T := ENNReal.ofReal T) (T' := S.lifetime)
      (ENNReal.ofReal_pos.mpr hTpos) S.lifetime_pos hTlife.le
      S.toSolutionOn S.isSolutionOn).1
  have hcompleteT : ∀ t ∈ Ico (0 : ℝ) T,
      RiemannianMetricComplete (S'.base.metric t) := by
    intro t ht
    have htlife : ENNReal.ofReal t < S.lifetime :=
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mpr ht.2).trans hTlife
    exact S.complete t
      ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mpr ⟨ht.1, htlife⟩)
  have hboundedT : ∀ b ∈ Ico (0 : ℝ) T, ∃ Q : ℝ,
      ∀ t ∈ Icc (0 : ℝ) b, ∀ z : StandardParabolicNoncollapse.E3,
        Real.sqrt (FlowMetricBall.rmNormSq S' t z) ≤ Q := by
    obtain ⟨Q, _hQ, hbound⟩ := S.curvature_bound T hTpos.le hTlife
    intro b hb
    exact ⟨Q, fun t ht z => hbound t ⟨ht.1, ht.2.trans hb.2.le⟩ z⟩
  have hinitT : ∀ z : StandardParabolicNoncollapse.E3,
      Real.sqrt (FlowMetricBall.rmNormSq S' 0 z) ≤ parabolicCapCurvatureBound := by
    intro z
    change Real.sqrt (normSq0S (S.metric 0) z 4 (metricRm04 (S.metric 0) z)) ≤ _
    rw [S.initial]
    exact (Classical.choose_spec
      (DifferentialGeometry.RicciFlow.StandardCap.exists_pos_bound_iterCov_metricRm04 0)).2 z
  have hInjT : ∀ p : StandardParabolicNoncollapse.E3, ENNReal.ofReal parabolicCapInjectivityBound ≤
      intrinsicInjectivityRadiusOf (S'.base.metric 0)
        (hcompleteT 0 ⟨le_rfl, hTpos⟩) p := by
    intro p
    simpa only [S', D, SolutionOn.timeRestrict_base, parabolicCapInjectivityBound,
      intrinsicInjectivityRadiusOf_model_eq,
      PartialStandardSolution.toSolutionOn_metric, S.initial] using
        (Classical.choose_spec
          DifferentialGeometry.RicciFlow.StandardCap.exists_pos_le_intrinsicInjectivityRadius).2 p
  have hfixed := complete_bounded_geometry_noncollapsed_belowScale
    (E := StandardParabolicNoncollapse.E3) (F := StandardParabolicNoncollapse.E3) (M := StandardParabolicNoncollapse.E3) 1 1 parabolicCapCurvatureBound
    parabolicCapInjectivityBound zero_lt_one zero_lt_one hK hc T hTpos hT1
    S' hS' hcompleteT hboundedT hinitT hInjT
  let timeD : RealTimeInterval.FlowTime D :=
    ⟨(time : ℝ), (mem_lifetimeInterval_carrier (ENNReal.ofReal T)
      (ENNReal.ofReal_pos.mpr hTpos) (time : ℝ)).mpr
        ⟨htime.1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg htime.1).mpr htimeT⟩⟩
  let B' : FlowMetricBall S' timeD := ⟨B.center, B.radius, B.radius_pos⟩
  have hslabD : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier := by
    intro t ht
    have htS : t ∈ S.domain := hslab ht
    have ht0 : 0 ≤ t :=
      ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp htS).1
    have htT : t < T := lt_of_le_of_lt ht.2 htimeT
    exact (mem_lifetimeInterval_carrier (ENNReal.ofReal T)
      (ENNReal.ofReal_pos.mpr hTpos) t).mpr
        ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mpr htT⟩
  have hRmD : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B'.set,
      Real.sqrt (FlowMetricBall.rmNormSq S' t z) ≤ (B.radius ^ 2)⁻¹ := by
    intro t ht z hz
    exact hRm t ht z hz
  have hball := hfixed.2 timeD B' hradius hslabD hRmD
  change B.IsKappaNoncollapsed
    (boundedGeometryNoncollapseCoeff (Module.finrank ℝ StandardParabolicNoncollapse.E3) 1
      parabolicCapCurvatureBound parabolicCapInjectivityBound) at hball
  simpa only [standardParabolicNoncollapseCoeff, finrank_euclideanSpace, Fintype.card_fin]
    using hball


end DifferentialGeometry.RicciFlow

end

module

public import DifferentialGeometry.Analysis.Calculus.Variation.MomentumPrimitive
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.C1Representative
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Inverse

public section

section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

theorem mom_rep_cont_l1
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : ℝ → X)
    (hF : IntegrableOn F (Icc (0 : ℝ) T) volume)
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) = 0) :
    ∃ c : X,
      ((fun t ↦ (2 : ℝ) • A t (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ c + ∫ r in (0 : ℝ)..t, F r) ∧
      ContinuousOn (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Icc (0 : ℝ) T) := by
  obtain ⟨c, hc⟩ := Calculus.Variation.exists_primitive_of_weak_euler hT A hA C hC u F hF hEuler
  refine ⟨c, hc, continuousOn_const.add ?_⟩
  have hcont := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
    (f := F) (μ := volume) (by
      rw [uIcc_of_le hT.le]
      exact hF)
  rwa [uIcc_of_le hT.le] at hcont

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end

end

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff Interval

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

theorem exists_chartGramOp_ae_bound {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K) :
    ∃ (C : NNReal)
      (_ : AEStronglyMeasurable
        (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ r, u.toFun r)) (timeMeasure L)),
      ∀ᵐ r ∂timeMeasure L,
        ‖DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ r, u.toFun r)‖ ≤ (C : Real) := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hJreg : J ⊆ D.regular := by
    rintro t ⟨r, hr, rfl⟩
    exact hτregularity hr
  let A : Real → E →L[Real] E := fun r ↦
    DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ r, u.toFun r)
  have hpair : ContinuousOn (fun r ↦ (τ r, u.toFun r)) (Icc (0 : Real) L) :=
    hτc.prodMk u.continuousOn_toFun
  have hAcont : ContinuousOn A (Icc (0 : Real) L) := by
    exact (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_cont (I := I) hG hJreg alpha hKchart).comp hpair
      fun r hr ↦ ⟨⟨r, hr, rfl⟩, huK hr⟩
  have hA : AEStronglyMeasurable A (timeMeasure L) := by
    simpa only [timeMeasure] using hAcont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_bound (I := I) hG hJreg hJc alpha hKchart hKc
  refine ⟨C, hA, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact hC (τ r, u.toFun r) ⟨⟨r, hr, rfl⟩, huK hr⟩

theorem exists_continuous_velocity_representative_of_momentum {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (p : Real → E)
    (hp : (fun t ↦ (2 : Real) •
      DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t) (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : Real) L)] p)
    (hpcont : ContinuousOn p (Icc (0 : Real) L)) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJreg : J ⊆ D.regular := by
    rintro t ⟨r, hr, rfl⟩
    exact hτregularity hr
  have hpair : ContinuousOn (fun t ↦ (τ t, u.toFun t)) (Icc (0 : Real) L) :=
    hτc.prodMk u.continuousOn_toFun
  have hinv : ContinuousOn
      (fun t ↦ Ring.inverse (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)))
      (Icc (0 : Real) L) := by
    exact (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramInv_cont (I := I) hG hJreg alpha hKchart).comp hpair
      fun t ht ↦ ⟨⟨t, ht, rfl⟩, huK ht⟩
  let q : Real → E := fun t ↦ (1 / 2 : Real) •
    Ring.inverse (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)) (p t)
  refine ⟨q, (hinv.clm_apply hpcont).const_smul _, ?_⟩
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with t ht htime
  dsimp only [q]
  rw [← ht]
  rw [ContinuousLinearMap.map_smul, smul_smul]
  have hunit := DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_unit (I := I) hG hJreg alpha hKchart
    (τ t, u.toFun t) ⟨⟨t, ⟨htime.1.le, htime.2.le⟩, rfl⟩,
      huK ⟨htime.1.le, htime.2.le⟩⟩
  have hmul := congrArg (fun A : E →L[Real] E ↦ A (u.deriv t))
    (Ring.inverse_mul_cancel _ hunit)
  have hhalf : (1 / 2 : Real) * 2 = 1 := by norm_num
  rw [hhalf, one_smul]
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using hmul.symm

theorem exists_continuous_velocity_representative_of_weak_euler {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 < L) (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (hA : AEStronglyMeasurable
      (fun t ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)) (timeMeasure L))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure L,
      ‖DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)‖ ≤ (C : Real))
    (F : Real → E) (hF : IntegrableOn F (Icc (0 : Real) L) volume)
    (hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real
          (timeOp (fun t ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t))
            hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : Real) L, inner Real (F t) (v.toFun t) = 0) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
  obtain ⟨c, hmom, hcont⟩ := mom_rep_cont_l1 hL
    (fun t ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)) hA C hC u F hF hEuler
  exact exists_continuous_velocity_representative_of_momentum hG alpha τ hτc hτregularity hKchart u huK
    (fun t ↦ c + ∫ r in (0 : Real)..t, F r) hmom hcont

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff Interval

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

theorem exists_chartGramOp_ae_bound_of_carrier {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτcarrier : MapsTo τ (Icc (0 : Real) L) D.carrier)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K) :
    ∃ (C : NNReal)
      (_ : AEStronglyMeasurable
        (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ r, u.toFun r)) (timeMeasure L)),
      ∀ᵐ r ∂timeMeasure L,
        ‖DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ r, u.toFun r)‖ ≤ (C : Real) := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hJreg : J ⊆ D.carrier := by
    rintro t ⟨r, hr, rfl⟩
    exact hτcarrier hr
  let A : Real → E →L[Real] E := fun r ↦
    DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ r, u.toFun r)
  have hpair : ContinuousOn (fun r ↦ (τ r, u.toFun r)) (Icc (0 : Real) L) :=
    hτc.prodMk u.continuousOn_toFun
  have hAcont : ContinuousOn A (Icc (0 : Real) L) := by
    exact (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_continuousOn_of_carrier (I := I) hG hJreg alpha hKchart).comp hpair
      fun r hr ↦ ⟨⟨r, hr, rfl⟩, huK hr⟩
  have hA : AEStronglyMeasurable A (timeMeasure L) := by
    simpa only [timeMeasure] using hAcont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_bound_of_carrier (I := I) hG hJreg hJc alpha hKchart hKc
  refine ⟨C, hA, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact hC (τ r, u.toFun r) ⟨⟨r, hr, rfl⟩, huK hr⟩

theorem exists_continuous_velocity_representative_of_momentum_of_carrier {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτcarrier : MapsTo τ (Icc (0 : Real) L) D.carrier)
    {K : Set E} (hKchart : K ⊆ (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (p : Real → E)
    (hp : (fun t ↦ (2 : Real) •
      DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t) (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : Real) L)] p)
    (hpcont : ContinuousOn p (Icc (0 : Real) L)) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJreg : J ⊆ D.carrier := by
    rintro t ⟨r, hr, rfl⟩
    exact hτcarrier hr
  have hpair : ContinuousOn (fun t ↦ (τ t, u.toFun t)) (Icc (0 : Real) L) :=
    hτc.prodMk u.continuousOn_toFun
  have hinv : ContinuousOn
      (fun t ↦ Ring.inverse (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)))
      (Icc (0 : Real) L) := by
    exact (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramInv_continuousOn_of_carrier (I := I) hG hJreg alpha hKchart).comp hpair
      fun t ht ↦ ⟨⟨t, ht, rfl⟩, huK ht⟩
  let q : Real → E := fun t ↦ (1 / 2 : Real) •
    Ring.inverse (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)) (p t)
  refine ⟨q, (hinv.clm_apply hpcont).const_smul _, ?_⟩
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with t ht htime
  dsimp only [q]
  rw [← ht]
  rw [ContinuousLinearMap.map_smul, smul_smul]
  have hunit := DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_unit_of_carrier (I := I) hG hJreg alpha hKchart
    (τ t, u.toFun t) ⟨⟨t, ⟨htime.1.le, htime.2.le⟩, rfl⟩,
      huK ⟨htime.1.le, htime.2.le⟩⟩
  have hmul := congrArg (fun A : E →L[Real] E ↦ A (u.deriv t))
    (Ring.inverse_mul_cancel _ hunit)
  have hhalf : (1 / 2 : Real) * 2 = 1 := by norm_num
  rw [hhalf, one_smul]
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using hmul.symm

theorem exists_continuous_velocity_representative_of_weak_euler_of_carrier {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 < L) (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτcarrier : MapsTo τ (Icc (0 : Real) L) D.carrier)
    {K : Set E} (hKchart : K ⊆ (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (hA : AEStronglyMeasurable
      (fun t ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)) (timeMeasure L))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure L,
      ‖DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)‖ ≤ (C : Real))
    (F : Real → E) (hF : IntegrableOn F (Icc (0 : Real) L) volume)
    (hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real
          (timeOp (fun t ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t))
            hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : Real) L, inner Real (F t) (v.toFun t) = 0) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
  obtain ⟨c, hmom, hcont⟩ := mom_rep_cont_l1 hL
    (fun t ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)) hA C hC u F hF hEuler
  exact exists_continuous_velocity_representative_of_momentum_of_carrier hG alpha τ hτc hτcarrier hKchart u huK
    (fun t ↦ c + ∫ r in (0 : Real)..t, F r) hmom hcont

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff Interval
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]


theorem exists_contDiffOn_one_of_weak_euler_of_carrier
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 < L) (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτcarrier : MapsTo τ (Icc (0 : Real) L) D.carrier)
    {K : Set E} (hKchart : K ⊆ (extChartAt I alpha).target)
    (u : timeH1 E L) (huK : MapsTo u.toFun (Icc (0 : Real) L) K)
    (hA : AEStronglyMeasurable
      (fun t ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)) (timeMeasure L))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure L,
      ‖DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha (τ t, u.toFun t)‖ ≤ (C : Real))
    (F : Real → E) (hF : IntegrableOn F (Icc (0 : Real) L) volume)
    (hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real (timeOp (fun t ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) G alpha
        (τ t, u.toFun t)) hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : Real) L, inner Real (F t) (v.toFun t) = 0) :
    ∃ q : Real → E, ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[timeMeasure L] q ∧
      ContDiffOn Real 1 u.toFun (Icc (0 : Real) L) ∧
      EqOn (derivWithin u.toFun (Icc (0 : Real) L)) q (Icc (0 : Real) L) := by
  obtain ⟨q, hq, hqae⟩ := exists_continuous_velocity_representative_of_weak_euler_of_carrier
    hG alpha hL τ hτc hτcarrier hKchart u huK hA C hC F hF hEuler
  have hqtime : u.deriv =ᵐ[timeMeasure L] q := by
    simpa only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc] using hqae
  obtain ⟨hc1, hderiv⟩ := toFun_c1_of_rep hL u q hq hqtime
  exact ⟨q, hq, hqtime, hc1, hderiv⟩

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end

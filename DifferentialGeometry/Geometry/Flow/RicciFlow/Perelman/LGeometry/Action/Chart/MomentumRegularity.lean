module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.C1Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.ForceRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.VelocityRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.MetricFamily.C1Velocity

public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff Interval

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem lChartAction_minimizer_momentum_contDiffOn_one
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hmin : IsLocalMinOn (lChartAction S D T a p) (Analysis.Calculus.Variation.EulerLagrange.sameTimeEnds u) u) :
    ∃ q P : Real → E,
      ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[timeMeasure L] q ∧
      ContDiffOn Real 1 u.toFun (Icc (0 : Real) L) ∧
      EqOn (derivWithin u.toFun (Icc (0 : Real) L)) q
        (Icc (0 : Real) L) ∧
      ContDiffOn Real 1 P (Icc (0 : Real) L) ∧
      EqOn P
        (fun r ↦ (2 : Real) •
          DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
            (T - (a + r) ^ 2, u.toFun r) (q r))
        (Icc (0 : Real) L) ∧
      EqOn (derivWithin P (Icc (0 : Real) L))
        (fun r ↦ (2 : Real) •
          lChartForceRepresentative (I := I) S D T a p u q r)
        (Icc (0 : Real) L) := by
  let τ : Real → Real := fun r ↦ T - (a + r) ^ 2
  let K : Set E := u.toFun '' Icc (0 : Real) L
  have hτc : ContinuousOn τ (Icc (0 : Real) L) := by
    exact (continuous_const.sub
      ((continuous_const.add continuous_id).pow 2)).continuousOn
  have hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular := hreg
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn u.continuousOn_toFun
  have hKchart : K ⊆ interior (extChartAt I p).target := by
    rintro x ⟨r, hr, rfl⟩
    exact hchart hr
  have huK : MapsTo u.toFun (Icc (0 : Real) L) K := by
    intro r hr
    exact ⟨r, hr, rfl⟩
  obtain ⟨C, hA, hC⟩ := exists_chartGramOp_ae_bound hS.smoothMetric p τ hτc hτregularity
    hKc hKchart u huK
  obtain ⟨q, hq, hqae, huc1, huderiv⟩ :=
    lChartAction_minimizer_contDiffOn_one (I := I) S hS T a p hL u hreg hchart hmin
  obtain ⟨hForce, hWeak⟩ :=
    lChartAction_weak_euler_lagrange_of_isLocalMinOn (I := I) S hS T a p hL u hreg hchart hmin
  have hForceRep : ContinuousOn
      (lChartForceRepresentative (I := I) S D T a p u q) (Icc (0 : Real) L) :=
    continuousOn_lChartForceRepresentative (I := I) S hS T a p u q hreg hchart hq
  have hForceAE : lChartForce (I := I) S D T a p u =ᵐ[timeMeasure L]
      lChartForceRepresentative (I := I) S D T a p u q :=
    lChartForce_ae_eq_lChartForceRepresentative (I := I) S hS T a p u q hreg hchart hqae
  let F : Real → E := fun r ↦
    (2 : Real) • lChartForceRepresentative (I := I) S D T a p u q r
  have hF : ContinuousOn F (Icc (0 : Real) L) := by
    exact (hForceRep.const_smul (2 : Real)).congr fun _ _ ↦ rfl
  have hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real
          (timeOp (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
            (τ r, u.toFun r)) hA C hC u.deriv) v.deriv +
        ∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r) = 0 := by
    intro v hv0 hvL
    have hvmeas : AEStronglyMeasurable v.toFun
        (volume.restrict (Icc (0 : Real) L)) :=
      v.continuousOn_toFun.aestronglyMeasurable measurableSet_Icc
    obtain ⟨V, hV⟩ := IsCompact.exists_bound_of_continuousOn
      isCompact_Icc v.continuousOn_toFun
    have hForcePair : IntegrableOn
        (fun r ↦ inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r))
        (Icc (0 : Real) L) volume := by
      refine Integrable.mono' (hForce.norm.const_mul V)
        (hForce.aestronglyMeasurable.inner hvmeas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      calc
        ‖inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r)‖
            ≤ ‖lChartForce (I := I) S D T a p u r‖ * ‖v.toFun r‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖lChartForce (I := I) S D T a p u r‖ * V :=
          mul_le_mul_of_nonneg_left (hV r hr) (norm_nonneg _)
        _ = V * ‖lChartForce (I := I) S D T a p u r‖ := mul_comm _ _
    have hForcePairI : IntervalIntegrable
        (fun r ↦ inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r))
        volume 0 L := by
      apply IntegrableOn.intervalIntegrable
      simpa only [uIcc_of_le hL.le] using hForcePair
    have hMomPairI : IntervalIntegrable
        (fun r ↦ inner Real
          (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r) (u.deriv r))
          (v.deriv r)) volume 0 L := by
      have hMom : Integrable
          (fun r ↦ inner Real
            (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
              (τ r, u.toFun r) (u.deriv r)) (v.deriv r))
          (timeMeasure L) := by
        refine (L2.integrable_inner
          (timeOp (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
            (τ r, u.toFun r)) hA C hC u.deriv) v.deriv).congr ?_
        filter_upwards [timeOp_apply_ae
          (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r))
          hA C hC u.deriv] with r hr
        rw [hr]
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL.le]
      change Integrable
        (fun r ↦ inner Real
          (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r) (u.deriv r))
          (v.deriv r)) (volume.restrict (Icc (0 : Real) L))
      simpa only [timeMeasure] using hMom
    have hWeak' := hWeak v hv0 hvL
    rw [intervalIntegral.integral_add hForcePairI hMomPairI] at hWeak'
    have hMomEq :
        inner Real
            (timeOp (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
              (τ r, u.toFun r)) hA C hC u.deriv) v.deriv =
          ∫ r in (0 : Real)..L,
            inner Real
              (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
                (τ r, u.toFun r) (u.deriv r)) (v.deriv r) := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hL.le,
        ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [timeOp_apply_ae
        (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r))
        hA C hC u.deriv] with r hr
      rw [hr]
    have hForceEq :
        (∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r)) =
          2 * ∫ r in (0 : Real)..L,
            inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) := by
      calc
        (∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r)) =
            ∫ r in Icc (0 : Real) L,
              2 * inner Real
                (lChartForce (I := I) S D T a p u r) (v.toFun r) := by
          apply integral_congr_ae
          have hForceAE' : lChartForce (I := I) S D T a p u
              =ᵐ[volume.restrict (Icc (0 : Real) L)]
                lChartForceRepresentative (I := I) S D T a p u q := by
            simpa only [timeMeasure] using hForceAE
          filter_upwards [hForceAE'] with r hr
          change inner Real
            ((2 : Real) • lChartForceRepresentative (I := I) S D T a p u q r)
              (v.toFun r) = _
          rw [← hr, real_inner_smul_left]
        _ = 2 * ∫ r in Icc (0 : Real) L,
              inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) := by
          rw [integral_const_mul]
        _ = 2 * ∫ r in (0 : Real)..L,
              inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) := by
          rw [intervalIntegral.integral_of_le hL.le,
            integral_Icc_eq_integral_Ioc]
    rw [hMomEq, hForceEq]
    linarith
  obtain ⟨c, hMomAE, hPc1, hPderiv⟩ := mom_rep_c1 hL
    (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r))
    hA C hC u F hF hEuler
  let P : Real → E := fun r ↦ c + ∫ s in (0 : Real)..r, F s
  let momQ : Real → E := fun r ↦ (2 : Real) •
    DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r) (q r)
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJreg : J ⊆ D.regular := by
    rintro t ⟨r, hr, rfl⟩
    exact hτregularity hr
  have hpair : ContinuousOn (fun r ↦ (τ r, u.toFun r))
      (Icc (0 : Real) L) := hτc.prodMk u.continuousOn_toFun
  have hAcont : ContinuousOn
      (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r))
      (Icc (0 : Real) L) :=
    (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_cont (I := I) hS.smoothMetric hJreg p hKchart).comp
      hpair fun r hr ↦ ⟨⟨r, hr, rfl⟩, huK hr⟩
  have hMomQcont : ContinuousOn momQ (Icc (0 : Real) L) := by
    exact ((hAcont.clm_apply hq).const_smul (2 : Real)).congr fun _ _ ↦ rfl
  have hqIoo : u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
    simpa only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc]
      using hqae
  have hPMomIoo : P =ᵐ[volume.restrict (Ioo (0 : Real) L)] momQ := by
    filter_upwards [hMomAE, hqIoo] with r hrP hrq
    change c + ∫ s in (0 : Real)..r, F s =
      (2 : Real) •
        DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r) (q r)
    rw [← hrq]
    exact hrP.symm
  have hPMomIcc : P =ᵐ[volume.restrict (Icc (0 : Real) L)] momQ := by
    simpa only [Measure.restrict_congr_set Ioo_ae_eq_Icc] using hPMomIoo
  have hPeq : EqOn P momQ (Icc (0 : Real) L) :=
    MeasureTheory.Measure.eqOn_Icc_of_ae_eq
      (volume : Measure Real) hL.ne hPMomIcc hPc1.continuousOn hMomQcont
  refine ⟨q, P, hq, hqae, huc1, huderiv, ?_, ?_, ?_⟩
  · simpa only [P] using hPc1
  · simpa only [momQ, τ] using hPeq
  · simpa only [P, F] using hPderiv

end DifferentialGeometry.RicciFlow.Perelman

end

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff Interval

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem lChartAction_minimizer_momentum_contDiffOn_one_of_spatial_derivatives
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    {J : Set Real} (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hreg : ∀ r ∈ Ioo (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hmin : IsLocalMinOn (lChartAction S D T a p) (Analysis.Calculus.Variation.EulerLagrange.sameTimeEnds u) u) :
    ∃ q P : Real → E,
      ContinuousOn q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[timeMeasure L] q ∧
      ContDiffOn Real 1 u.toFun (Icc (0 : Real) L) ∧
      EqOn (derivWithin u.toFun (Icc (0 : Real) L)) q
        (Icc (0 : Real) L) ∧
      ContDiffOn Real 1 P (Icc (0 : Real) L) ∧
      EqOn P
        (fun r ↦ (2 : Real) •
          DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
            (T - (a + r) ^ 2, u.toFun r) (q r))
        (Icc (0 : Real) L) ∧
      EqOn (derivWithin P (Icc (0 : Real) L))
        (fun r ↦ (2 : Real) •
          lChartSpatialForceRepresentative (I := I) S D T a p u q r)
        (Icc (0 : Real) L) := by
  let τ : Real → Real := fun r ↦ T - (a + r) ^ 2
  let K : Set E := u.toFun '' Icc (0 : Real) L
  have hτc : ContinuousOn τ (Icc (0 : Real) L) := by
    exact (continuous_const.sub
      ((continuous_const.add continuous_id).pow 2)).continuousOn
  have hτcarrier : MapsTo τ (Icc (0 : Real) L) D.carrier :=
    fun r hr => hJ (htime r hr)
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn u.continuousOn_toFun
  have hKchart : K ⊆ (extChartAt I p).target := by
    rintro x ⟨r, hr, rfl⟩
    exact interior_subset (hchart hr)
  have huK : MapsTo u.toFun (Icc (0 : Real) L) K := by
    intro r hr
    exact ⟨r, hr, rfl⟩
  obtain ⟨C, hA, hC⟩ := exists_chartGramOp_ae_bound_of_carrier hS.smoothMetric p τ hτc hτcarrier
    hKc hKchart u huK
  obtain ⟨q, hq, hqae, huc1, huderiv⟩ :=
    lChartAction_minimizer_contDiffOn_one_of_spatial_derivatives (I := I) S hS T a p hL u hJ htime hreg hGramFd hScalFd hchart hmin
  obtain ⟨hForce, hWeak⟩ :=
    lChartAction_weak_euler_lagrange_of_spatial_derivatives (I := I) S hS T a p hL u hJ htime hreg hGramFd hScalFd hchart hmin
  have hForceRep : ContinuousOn
      (lChartSpatialForceRepresentative (I := I) S D T a p u q) (Icc (0 : Real) L) :=
    continuousOn_lChartSpatialForceRepresentative (I := I) S T a p u q htime hGramFd hScalFd hchart hq
  have hForceAE : lChartForce (I := I) S D T a p u =ᵐ[timeMeasure L]
      lChartSpatialForceRepresentative (I := I) S D T a p u q :=
    lChartForce_ae_eq_lChartSpatialForceRepresentative (I := I) S hS T a p u q hreg hchart hqae
  let F : Real → E := fun r ↦
    (2 : Real) • lChartSpatialForceRepresentative (I := I) S D T a p u q r
  have hF : ContinuousOn F (Icc (0 : Real) L) := by
    exact (hForceRep.const_smul (2 : Real)).congr fun _ _ ↦ rfl
  have hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real
          (timeOp (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
            (τ r, u.toFun r)) hA C hC u.deriv) v.deriv +
        ∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r) = 0 := by
    intro v hv0 hvL
    have hvmeas : AEStronglyMeasurable v.toFun
        (volume.restrict (Icc (0 : Real) L)) :=
      v.continuousOn_toFun.aestronglyMeasurable measurableSet_Icc
    obtain ⟨V, hV⟩ := IsCompact.exists_bound_of_continuousOn
      isCompact_Icc v.continuousOn_toFun
    have hForcePair : IntegrableOn
        (fun r ↦ inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r))
        (Icc (0 : Real) L) volume := by
      refine Integrable.mono' (hForce.norm.const_mul V)
        (hForce.aestronglyMeasurable.inner hvmeas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      calc
        ‖inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r)‖
            ≤ ‖lChartForce (I := I) S D T a p u r‖ * ‖v.toFun r‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖lChartForce (I := I) S D T a p u r‖ * V :=
          mul_le_mul_of_nonneg_left (hV r hr) (norm_nonneg _)
        _ = V * ‖lChartForce (I := I) S D T a p u r‖ := mul_comm _ _
    have hForcePairI : IntervalIntegrable
        (fun r ↦ inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r))
        volume 0 L := by
      apply IntegrableOn.intervalIntegrable
      simpa only [uIcc_of_le hL.le] using hForcePair
    have hMomPairI : IntervalIntegrable
        (fun r ↦ inner Real
          (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r) (u.deriv r))
          (v.deriv r)) volume 0 L := by
      have hMom : Integrable
          (fun r ↦ inner Real
            (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
              (τ r, u.toFun r) (u.deriv r)) (v.deriv r))
          (timeMeasure L) := by
        refine (L2.integrable_inner
          (timeOp (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
            (τ r, u.toFun r)) hA C hC u.deriv) v.deriv).congr ?_
        filter_upwards [timeOp_apply_ae
          (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r))
          hA C hC u.deriv] with r hr
        rw [hr]
      apply IntegrableOn.intervalIntegrable
      simpa only [IntegrableOn, timeMeasure, uIcc_of_le hL.le] using hMom
    have hWeak' := hWeak v hv0 hvL
    rw [intervalIntegral.integral_add hForcePairI hMomPairI] at hWeak'
    have hMomEq :
        inner Real
            (timeOp (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
              (τ r, u.toFun r)) hA C hC u.deriv) v.deriv =
          ∫ r in (0 : Real)..L,
            inner Real
              (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
                (τ r, u.toFun r) (u.deriv r)) (v.deriv r) := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hL.le,
        ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [timeOp_apply_ae
        (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r))
        hA C hC u.deriv] with r hr
      rw [hr]
    have hForceEq :
        (∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r)) =
          2 * ∫ r in (0 : Real)..L,
            inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) := by
      calc
        (∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r)) =
            ∫ r in Icc (0 : Real) L,
              2 * inner Real
                (lChartForce (I := I) S D T a p u r) (v.toFun r) := by
          apply integral_congr_ae
          have hForceAE' : lChartForce (I := I) S D T a p u
              =ᵐ[volume.restrict (Icc (0 : Real) L)]
                lChartSpatialForceRepresentative (I := I) S D T a p u q := by
            simpa only [timeMeasure] using hForceAE
          filter_upwards [hForceAE'] with r hr
          change inner Real
            ((2 : Real) • lChartSpatialForceRepresentative (I := I) S D T a p u q r)
              (v.toFun r) = _
          rw [← hr, real_inner_smul_left]
        _ = 2 * ∫ r in Icc (0 : Real) L,
              inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) := by
          rw [integral_const_mul]
        _ = 2 * ∫ r in (0 : Real)..L,
              inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) := by
          rw [intervalIntegral.integral_of_le hL.le,
            integral_Icc_eq_integral_Ioc]
    rw [hMomEq, hForceEq]
    linarith
  obtain ⟨c, hMomAE, hPc1, hPderiv⟩ := mom_rep_c1 hL
    (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r))
    hA C hC u F hF hEuler
  let P : Real → E := fun r ↦ c + ∫ s in (0 : Real)..r, F s
  let momQ : Real → E := fun r ↦ (2 : Real) •
    DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r) (q r)
  let Jtime : Set Real := τ '' Icc (0 : Real) L
  have hJtime : Jtime ⊆ D.carrier := by
    rintro t ⟨r, hr, rfl⟩
    exact hτcarrier hr
  have hpair : ContinuousOn (fun r ↦ (τ r, u.toFun r))
      (Icc (0 : Real) L) := hτc.prodMk u.continuousOn_toFun
  have hAcont : ContinuousOn
      (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r))
      (Icc (0 : Real) L) :=
    (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_continuousOn_of_carrier (I := I) hS.smoothMetric hJtime p hKchart).comp
      hpair fun r hr ↦ ⟨⟨r, hr, rfl⟩, huK hr⟩
  have hMomQcont : ContinuousOn momQ (Icc (0 : Real) L) := by
    exact ((hAcont.clm_apply hq).const_smul (2 : Real)).congr fun _ _ ↦ rfl
  have hqIoo : u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q := by
    simpa only [timeMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc]
      using hqae
  have hPMomIoo : P =ᵐ[volume.restrict (Ioo (0 : Real) L)] momQ := by
    filter_upwards [hMomAE, hqIoo] with r hrP hrq
    change c + ∫ s in (0 : Real)..r, F s =
      (2 : Real) •
        DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, u.toFun r) (q r)
    rw [← hrq]
    exact hrP.symm
  have hPMomIcc : P =ᵐ[volume.restrict (Icc (0 : Real) L)] momQ := by
    simpa only [Measure.restrict_congr_set Ioo_ae_eq_Icc] using hPMomIoo
  have hPeq : EqOn P momQ (Icc (0 : Real) L) :=
    MeasureTheory.Measure.eqOn_Icc_of_ae_eq
      (volume : Measure Real) hL.ne hPMomIcc hPc1.continuousOn hMomQcont
  refine ⟨q, P, hq, hqae, huc1, huderiv, ?_, ?_, ?_⟩
  · simpa only [P] using hPc1
  · simpa only [momQ, τ] using hPeq
  · simpa only [P, F] using hPderiv

end DifferentialGeometry.RicciFlow.Perelman

end

section VelocityC1
set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem lChartAction_minimizer_velocity_contDiffOn_one
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (q0 : Real → E) (hq0 : ContinuousOn q0 (Icc (0 : Real) L))
    (hq0ae : u.deriv =ᵐ[timeMeasure L] q0)
    (hEuler : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      (∫ r in (0 : Real)..L,
        inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) +
          inner Real
            (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
              (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
            (v.deriv r)) = 0) :
    ∃ q : Real → E,
      ContDiffOn Real 1 q (Icc (0 : Real) L) ∧
      u.deriv =ᵐ[volume.restrict (Ioo (0 : Real) L)] q ∧
      EqOn (derivWithin u.toFun (Icc (0 : Real) L)) q
        (Icc (0 : Real) L) := by
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let K : Set E := u.toFun '' Icc (0 : Real) L
  have htau1 : ContDiffOn Real 1 tau (Icc (0 : Real) L) := by
    exact (contDiff_const.sub ((contDiff_const.add contDiff_id).pow 2)).contDiffOn
  have htaureg : MapsTo tau (Icc (0 : Real) L) D.regular := hreg
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn u.continuousOn_toFun
  have hKchart : K ⊆ interior (extChartAt I p).target := by
    rintro x ⟨r, hr, rfl⟩
    exact hchart hr
  have huK : MapsTo u.toFun (Icc (0 : Real) L) K :=
    fun r hr ↦ ⟨r, hr, rfl⟩
  obtain ⟨C, hA, hC⟩ := exists_chartGramOp_ae_bound hS.smoothMetric p tau
    htau1.continuousOn htaureg hKc hKchart u huK
  let F0 : Real → E := lChartForceRepresentative (I := I) S D T a p u q0
  let F : Real → E := fun r ↦ (2 : Real) • F0 r
  have hF0 : ContinuousOn F0 (Icc (0 : Real) L) := by
    simpa only [F0] using
      continuousOn_lChartForceRepresentative (I := I) S hS T a p u q0 hreg hchart hq0
  have hF : ContinuousOn F (Icc (0 : Real) L) :=
    hF0.const_smul (2 : Real)
  have hraw : lChartForce (I := I) S D T a p u =ᵐ[timeMeasure L] F0 := by
    simpa only [F0] using
      lChartForce_ae_eq_lChartForceRepresentative (I := I) S hS T a p u q0 hreg hchart hq0ae
  have hEuler' : ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
      2 * inner Real
          (timeOp (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
            (tau r, u.toFun r)) hA C hC u.deriv) v.deriv +
        ∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r) = 0 := by
    intro v hv0 hvL
    have he := hEuler v hv0 hvL
    have hmom : inner Real
        (timeOp (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
          (tau r, u.toFun r)) hA C hC u.deriv) v.deriv =
        ∫ r in Icc (0 : Real) L,
          inner Real
            (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
              (tau r, u.toFun r) (u.deriv r)) (v.deriv r) := by
      rw [L2.inner_def]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [timeOp_apply_ae
        (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
          (tau r, u.toFun r)) hA C hC u.deriv] with r hr
      rw [hr]
    have hkin : IntegrableOn
        (fun r ↦ inner Real
          (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
            (tau r, u.toFun r) (u.deriv r)) (v.deriv r))
        (Icc (0 : Real) L) volume := by
      change Integrable
        (fun r ↦ inner Real
          (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
            (tau r, u.toFun r) (u.deriv r)) (v.deriv r))
        (timeMeasure L)
      refine (L2.integrable_inner
        (timeOp (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
          (tau r, u.toFun r)) hA C hC u.deriv) v.deriv).congr ?_
      filter_upwards [timeOp_apply_ae
        (fun r ↦ DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
          (tau r, u.toFun r)) hA C hC u.deriv] with r hr
      rw [hr]
    have hforce : IntegrableOn
        (fun r ↦ inner Real (F0 r) (v.toFun r))
        (Icc (0 : Real) L) volume :=
      (hF0.inner v.continuousOn_toFun).integrableOn_compact isCompact_Icc
    have hFscale :
        (∫ r in Icc (0 : Real) L, inner Real (F r) (v.toFun r)) =
          2 * ∫ r in Icc (0 : Real) L,
            inner Real (F0 r) (v.toFun r) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with r
      simp only [F, real_inner_smul_left]
    have hsum :
        (∫ r in Icc (0 : Real) L,
          inner Real
              (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r) +
            inner Real (F0 r) (v.toFun r)) =
          ∫ r in Icc (0 : Real) L,
            inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) +
              inner Real
                (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
                  (tau r, u.toFun r) (u.deriv r)) (v.deriv r) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hraw] with r hr
      rw [hr]
      ring
    have he' :
        (∫ r in Icc (0 : Real) L,
          inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) +
            inner Real
              (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r)) = 0 := by
      simpa only [tau, intervalIntegral.integral_of_le hL.le,
        ← integral_Icc_eq_integral_Ioc] using he
    rw [hmom, hFscale]
    calc
      2 * (∫ r in Icc (0 : Real) L,
          inner Real
            (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
              (tau r, u.toFun r) (u.deriv r)) (v.deriv r)) +
          2 * ∫ r in Icc (0 : Real) L,
            inner Real (F0 r) (v.toFun r) =
          2 * ((∫ r in Icc (0 : Real) L,
            inner Real
              (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r)) +
              ∫ r in Icc (0 : Real) L,
                inner Real (F0 r) (v.toFun r)) := by ring
      _ = 2 * ∫ r in Icc (0 : Real) L,
          (inner Real
              (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r) +
            inner Real (F0 r) (v.toFun r)) := by
          rw [MeasureTheory.integral_add hkin hforce]
      _ = 2 * ∫ r in Icc (0 : Real) L,
          (inner Real (lChartForce (I := I) S D T a p u r) (v.toFun r) +
            inner Real
              (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p
                (tau r, u.toFun r) (u.deriv r)) (v.deriv r)) := by
          rw [hsum]
      _ = 0 := by rw [he', mul_zero]
  exact exists_contDiffOn_one_velocity_representative_of_weak_euler hS.smoothMetric p hL tau htau1 htaureg
    hKchart u huK hA C hC F hF hEuler'

end DifferentialGeometry.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem lChartAction_minimizer_contDiffOn_two_of_spatial_derivatives
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    {J : Set Real} (hJ : J ⊆ D.carrier)
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hreg : ∀ r ∈ Ioo (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hmin : IsLocalMinOn (lChartAction S D T a p) (Analysis.Calculus.Variation.EulerLagrange.sameTimeEnds u) u) :
    ContDiffOn Real 2 u.toFun (Ioo (0 : Real) L) := by
  obtain ⟨q, P, _, _, hu1, huder, hP1, hPeq, _⟩ :=
    lChartAction_minimizer_momentum_contDiffOn_one_of_spatial_derivatives S hS T a p hL u
      hJ htime hreg hGramFd hScalFd hchart hmin
  have htau : ContDiffOn Real 1 (fun r : Real => T - (a + r) ^ 2)
      (Ioo (0 : Real) L) :=
    (contDiff_const.sub ((contDiff_const.add contDiff_id).pow 2)).contDiffOn
  have hq1 : ContDiffOn Real 1 q (Ioo (0 : Real) L) := by
    exact DifferentialGeometry.Geometry.Operator.Family.Gram.contDiffOn_chart_velocity_of_momentum hS.smoothMetric p
      (fun r : Real => T - (a + r) ^ 2) u.toFun q P htau (hu1.mono Ioo_subset_Icc_self) (hP1.mono Ioo_subset_Icc_self) hreg
      (fun r hr => hchart ⟨hr.1.le, hr.2.le⟩)
      (fun r hr => hPeq ⟨hr.1.le, hr.2.le⟩)
  have hderiv : ContDiffOn Real 1 (deriv u.toFun) (Ioo (0 : Real) L) := by
    apply hq1.congr
    intro r hr
    have hIcc : Icc (0 : Real) L ∈ nhds r :=
      mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self
    rw [← derivWithin_of_mem_nhds hIcc]
    exact huder ⟨hr.1.le, hr.2.le⟩
  change ContDiffOn Real ((1 : ℕ∞ω) + 1) u.toFun (Ioo (0 : Real) L)
  exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
    ⟨(hu1.mono Ioo_subset_Icc_self).differentiableOn (by norm_num), by simp, hderiv⟩

end DifferentialGeometry.RicciFlow.Perelman

end

end
end VelocityC1

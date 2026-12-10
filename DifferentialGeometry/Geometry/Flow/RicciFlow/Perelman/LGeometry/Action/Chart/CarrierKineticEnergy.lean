module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.Basic
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Carrier
public import DifferentialGeometry.Geometry.Operator.Family.Gram.KineticEnergy
public import DifferentialGeometry.Geometry.Metric.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Function MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology Interval

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem intervalIntegrable_lKinetic_of_chartH1_of_carrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (T : Real) (alpha : Real → M) (p : M)
    (a b : Real) (hab : a ≤ b) (us : timeH1 E (b - a))
    (hsrc : MapsTo alpha (Icc a b) (chartAt H p).source)
    (hslice : EqOn us.toFun
      (fun r ↦ extChartAt I p (alpha (a + r))) (Icc (0 : Real) (b - a)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier) :
    IntervalIntegrable (fun s ↦ (1 / 2 : Real) *
      (S.metric (T - s ^ 2)).inner (alpha s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s))
      volume a b := by
  let L : Real := b - a
  let τ : Real → Real := fun r ↦ T - (a + r) ^ 2
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hτc : ContinuousOn τ (Icc (0 : Real) L) := by
    exact continuousOn_const.sub ((continuousOn_const.add continuousOn_id).pow 2)
  let J : Set Real := τ '' Icc (0 : Real) L
  let K : Set E := us.toFun '' Icc (0 : Real) L
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn us.continuousOn_toFun
  have hJreg : J ⊆ D.carrier := by
    rintro t ⟨r, hr, rfl⟩
    apply hreg (a + r)
    exact ⟨le_add_of_nonneg_right hr.1, by dsimp only [L] at hr; linarith [hr.2]⟩
  have hKchart : K ⊆ (extChartAt I p).target := by
    rintro z ⟨r, hr, rfl⟩
    rw [hslice hr]
    exact (extChartAt I p).map_source (by
      rw [extChartAt_source]
      exact hsrc ⟨le_add_of_nonneg_right hr.1,
        by dsimp only [L] at hr; linarith [hr.2]⟩)
  let A : Real → E →L[Real] E := fun r ↦
    (1 / 2 : Real) • DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (τ r, us.toFun r)
  have hpair : ContinuousOn (fun r ↦ (τ r, us.toFun r)) (Icc (0 : Real) L) :=
    hτc.prodMk us.continuousOn_toFun
  have hAcont : ContinuousOn A (Icc (0 : Real) L) := by
    dsimp only [A]
    exact ((DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_continuousOn_of_carrier (I := I) hS hJreg p hKchart).comp hpair
      fun r hr ↦ ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩).const_smul (1 / 2 : Real)
  have hA : AEStronglyMeasurable A (timeMeasure L) := by
    simpa only [timeMeasure] using
      hAcont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hCraw⟩ := DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_bound_of_carrier (I := I) hS hJreg hJc p hKchart hKc
  have hC : ∀ᵐ r ∂timeMeasure L, ‖A r‖ ≤ (C : Real) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    dsimp only [A]
    rw [norm_smul]
    have hb := hCraw (τ r, us.toFun r) ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩
    have hhalf : ‖(1 / 2 : Real)‖ = (1 / 2 : Real) := by norm_num
    rw [hhalf]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by
      have hC0 := NNReal.coe_nonneg C
      linarith)
  have hquad := timeQuad_int A hA C hC hL us.deriv
  have hpoint := DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_inner_deriv_ae_of_timeH1 (S.family D)
    (fun s => T - s ^ 2) alpha p a b us hsrc hslice
  have hpoint' :
      (fun r ↦ (1 / 2 : Real) *
        (S.metric (T - (r + a) ^ 2)).inner (alpha (r + a))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (r + a))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (r + a))) =ᵐ[volume.restrict (Ι (0 : Real) L)]
        fun r ↦ inner Real (A r (us.deriv r)) (us.deriv r) := by
    rw [uIoc_of_le hL, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hpoint] with r hr
    rw [add_comm r a]
    simpa only [A, τ, DifferentialGeometry.Geometry.Metric.Defs.lVelocity, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, smul_apply,
      real_inner_smul_left] using
        congrArg (fun x : ℝ => (1 / 2 : ℝ) * x) hr.symm
  have hshift : IntervalIntegrable (fun r ↦ (1 / 2 : Real) *
      (S.metric (T - (r + a) ^ 2)).inner (alpha (r + a))
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (r + a))
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (r + a))) volume 0 L :=
    hquad.congr_ae hpoint'.symm
  have horig := (IntervalIntegrable.comp_add_right_iff
    (f := fun s ↦ (1 / 2 : Real) *
      (S.metric (T - s ^ 2)).inner (alpha s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s))
    (a := 0) (b := L) (c := a)).mp hshift
  simpa only [zero_add, L, sub_add_cancel] using horig

end DifferentialGeometry.RicciFlow.Perelman

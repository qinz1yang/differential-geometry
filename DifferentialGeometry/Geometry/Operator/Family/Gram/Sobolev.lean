module

public import DifferentialGeometry.Analysis.Calculus.Manifold.AbsolutelyContinuous
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Carrier
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Curve
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.CoerciveEnergy

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Manifold ContDiff Interval Topology

namespace DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_timeH1_extChartAt
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (p : M) {L : ℝ} (gamma : ℝ → M) (tau : ℝ → ℝ)
    (hAC : AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ gamma) 0 L)
    (hsrc : MapsTo gamma (uIcc 0 L) (chartAt H p).source)
    (hchart : MapsTo ((extChartAt I p) ∘ gamma) (Icc 0 L)
      (interior (extChartAt I p).target))
    (htau : ContinuousOn tau (Icc 0 L))
    (hreg : MapsTo tau (Icc 0 L) D.regular)
    (hInt : Integrable (fun r ↦ (G.metric (tau r)).inner (gamma r)
      ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))) (timeMeasure L)) :
    ∃ u : timeH1 E L,
      EqOn u.toFun ((extChartAt I p) ∘ gamma) (Icc 0 L) ∧
        u.deriv =ᵐ[timeMeasure L] deriv ((extChartAt I p) ∘ gamma) := by
  let f := (extChartAt I p) ∘ gamma
  have hmdiff : ∀ᵐ r ∂timeMeasure L, MDifferentiableAt 𝓘(ℝ, ℝ) I gamma r :=
    ae_mono (Measure.restrict_mono Icc_subset_uIcc le_rfl)
      (hAC.ae_mdifferentiableAt_of_extChartAt p hsrc)
  obtain ⟨c, hc, hcLower⟩ := Operator.Family.Gram.chartGramOp_lower hG (mapsTo_iff_image_subset.mp hreg)
    (isCompact_Icc.image_of_continuousOn htau) p (mapsTo_iff_image_subset.mp hchart)
    (isCompact_Icc.image_of_continuousOn (hAC.continuousOn.mono Icc_subset_uIcc))
  have hcoer : ∀ᵐ r ∂timeMeasure L, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ inner ℝ (Operator.Family.Gram.chartGramOp G p (tau r, f r) v) v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hcLower (tau r, f r) ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩
  have hIntChart : Integrable (fun r ↦ inner ℝ
      (Operator.Family.Gram.chartGramOp G p (tau r, f r) (deriv f r)) (deriv f r))
      (timeMeasure L) := by
    refine hInt.congr ?_
    filter_upwards [hmdiff, ae_restrict_mem measurableSet_Icc] with r hmd hr
    exact (Operator.Family.Gram.chartGramOp_inner_deriv G p (tau r) hmd (hsrc (Icc_subset_uIcc hr))).symm
  exact timeH1.exists_of_absolutelyContinuousOnInterval_of_integrable_coercive_energy
    (f := f) (A := fun r ↦ Operator.Family.Gram.chartGramOp G p (tau r, f r)) hc hAC hcoer hIntChart

end DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn

end

noncomputable section

open Filter Function MeasureTheory Set
open scoped Manifold ContDiff Interval Topology

namespace DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_timeH1_extChartAt_of_carrier
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (p : M) {L : ℝ} (gamma : ℝ → M) (tau : ℝ → ℝ)
    (hAC : AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ gamma) 0 L)
    (hsrc : MapsTo gamma (uIcc 0 L) (chartAt H p).source)
    (htau : ContinuousOn tau (Icc 0 L))
    (hreg : MapsTo tau (Icc 0 L) D.carrier)
    (hInt : Integrable (fun r ↦ (G.metric (tau r)).inner (gamma r)
      ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I gamma r : ℝ →L[ℝ] _) (1 : ℝ))) (timeMeasure L)) :
    ∃ u : timeH1 E L,
      EqOn u.toFun ((extChartAt I p) ∘ gamma) (Icc 0 L) ∧
        u.deriv =ᵐ[timeMeasure L] deriv ((extChartAt I p) ∘ gamma) := by
  let f := (extChartAt I p) ∘ gamma
  have hmdiff : ∀ᵐ r ∂timeMeasure L, MDifferentiableAt 𝓘(ℝ, ℝ) I gamma r :=
    ae_mono (Measure.restrict_mono Icc_subset_uIcc le_rfl)
      (hAC.ae_mdifferentiableAt_of_extChartAt p hsrc)
  have hchart : MapsTo ((extChartAt I p) ∘ gamma) (Icc 0 L) (extChartAt I p).target := by
    intro r hr
    exact (extChartAt I p).map_source (by
      simpa only [extChartAt_source] using hsrc (Icc_subset_uIcc hr))
  obtain ⟨c, hc, hcLower⟩ := Operator.Family.Gram.chartGramOp_lower_of_carrier hG (mapsTo_iff_image_subset.mp hreg)
    (isCompact_Icc.image_of_continuousOn htau) p (mapsTo_iff_image_subset.mp hchart)
    (isCompact_Icc.image_of_continuousOn (hAC.continuousOn.mono Icc_subset_uIcc))
  have hcoer : ∀ᵐ r ∂timeMeasure L, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ inner ℝ (Operator.Family.Gram.chartGramOp G p (tau r, f r) v) v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hcLower (tau r, f r) ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩
  have hIntChart : Integrable (fun r ↦ inner ℝ
      (Operator.Family.Gram.chartGramOp G p (tau r, f r) (deriv f r)) (deriv f r))
      (timeMeasure L) := by
    refine hInt.congr ?_
    filter_upwards [hmdiff, ae_restrict_mem measurableSet_Icc] with r hmd hr
    exact (Operator.Family.Gram.chartGramOp_inner_deriv G p (tau r) hmd (hsrc (Icc_subset_uIcc hr))).symm
  exact timeH1.exists_of_absolutelyContinuousOnInterval_of_integrable_coercive_energy
    (f := f) (A := fun r ↦ Operator.Family.Gram.chartGramOp G p (tau r, f r)) hc hAC hcoer hIntChart

end DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn

module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Compactness.Lindelof
public import DifferentialGeometry.Geometry.Metric.Coordinates.OpenChartTimeJets
public import DifferentialGeometry.Analysis.Matrix.Continuity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle Manifold Set MeasureTheory TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance openRestrictionVolumeModelMeasurable : MeasurableSpace E := borel E
private local instance openRestrictionVolumeModelBorel : BorelSpace E := ⟨rfl⟩
local instance openRestrictionVolumeMeasurable : MeasurableSpace M := borel M
private local instance openRestrictionVolumeBorel : BorelSpace M := ⟨rfl⟩
local instance openRestrictionVolumeSubtypeMeasurable (U : Opens M) :
    MeasurableSpace U := borel U
private local instance openRestrictionVolumeSubtypeBorel (U : Opens M) :
    BorelSpace U := ⟨rfl⟩

private theorem openRestrictionVolume_lintegral_eq_chart
    (g : SmoothRiemannianMetric I M) (a : M)
    {F : M → ℝ≥0∞} (hF : Measurable F)
    (hvanish : ∀ x, x ∉ (chartAt H a).source → F x = 0) :
    ∫⁻ x, F x ∂riemannianVolumeMeasure (I := I) (M := M) g =
      ∫⁻ x, F x ∂Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g a := by
  classical
  let rho := chartAtlasPOU I M
  let S : Set M := {b | (Function.support (rho b)).Nonempty}
  let _ : Countable S := (countable_nonempty_support_of_pou rho).to_subtype
  have hsum (x : M) : ∑' b : S, ENNReal.ofReal (rho b.val x) = 1 := by
    have hsub :
        ∑' b : M, ENNReal.ofReal (rho b x) =
          ∑' b : S, ENNReal.ofReal (rho b.val x) := by
      apply DifferentialGeometry.Analysis.Integration.Measure.Riemannian.tsum_subtype_eq_of_support_subset
      intro b hb
      refine ⟨x, ?_⟩
      intro hzero
      exact hb (by
        change ENNReal.ofReal (rho b x) = 0
        rw [hzero, ENNReal.ofReal_zero])
    rw [← hsub, tsum_ofReal_pou_eq_one]
  change (∫⁻ x, F x ∂riemannianMeasure (I := I) g rho) = _
  rw [riemannianMeasure_lintegral_eq g rho hF,
    tsum_integral_pou_eq_subtype rho (Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g) F]
  calc
    (∑' b : S, ∫⁻ x, ENNReal.ofReal (rho b.val x) * F x
        ∂Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g b.val) =
        ∑' b : S, ∫⁻ x, ENNReal.ofReal (rho b.val x) * F x
          ∂Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g a := by
      refine tsum_congr fun b => ?_
      apply chartLocalMeasure_lintegral_eq_of_support_in_overlap g b.val a
      · exact (measurable_ofReal_pou_weight rho b.val).mul hF
      · intro x hx
        by_cases hb : x ∈ (chartAt H b.val).source
        · have ha : x ∉ (chartAt H a).source := fun ha => hx ⟨hb, ha⟩
          rw [hvanish x ha, mul_zero]
        · have hzero : rho b.val x = 0 :=
            image_eq_zero_of_notMem_tsupport
              (fun hs => hb ((chartAtlasPOU_isSubordinate I M) b.val hs))
          rw [hzero, ENNReal.ofReal_zero, zero_mul]
    _ = ∫⁻ x, ∑' b : S, ENNReal.ofReal (rho b.val x) * F x
        ∂Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g a := by
      symm
      exact lintegral_tsum fun b =>
        ((measurable_ofReal_pou_weight rho b.val).mul hF).aemeasurable
    _ = ∫⁻ x, F x ∂Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g a := by
      apply lintegral_congr
      intro x
      rw [ENNReal.tsum_mul_right, hsum x, one_mul]

theorem riemannianVolumeMeasure_restrict_chartSource
    (g : SmoothRiemannianMetric I M) (a : M) :
    (riemannianVolumeMeasure (I := I) (M := M) g).restrict (chartAt H a).source =
      (Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g a).restrict (chartAt H a).source := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hs : MeasurableSet (chartAt H a).source := (chartAt H a).open_source.measurableSet
  have h := openRestrictionVolume_lintegral_eq_chart g a (hF.indicator hs)
    (fun x hx => Set.indicator_of_notMem hx F)
  simpa only [lintegral_indicator hs] using h

end DifferentialGeometry.Geometry.Metric

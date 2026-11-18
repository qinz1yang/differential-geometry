module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
public import DifferentialGeometry.Geometry.Curvature.Sections.Trace
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Metric.Volume.ChartTraceFrame

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow
namespace Evolution
namespace Volume

open MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric.Volume
open scoped BigOperators Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem traceTimeDerivMetricAt_eq_neg_two_scalar_of_metricDeriv
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : DifferentialGeometry.RicciFlow.RicciTensorField (I := I) (M := M) Real)
    (scalar : Real → M → Real)
    {t : Real}
    (hEq : DifferentialGeometry.RicciFlow.MetricVariationEquationDerivAt (I := I) G Ric t)
    (hScalar : DifferentialGeometry.Geometry.Curvature.scalarRealizesRicciTraceInFrame (I := I)
      (scalar t) (Ric t)
      (volumeTraceInvMetricComponents (I := I) (M := M) (G.metric t))
      (volumeTraceFrame (I := I) (M := M)))
    (x : M) :
    traceTimeDerivMetricAt (I := I) G t x = (-2 : Real) * scalar t x := by
  exact traceTimeDerivMetricAt_eq_neg_two_scalar (I := I) G Ric scalar
    (fun X Y => (hEq x X Y).deriv)
    (DifferentialGeometry.Geometry.Curvature.scalar_eq_trace
      (I := I) (M := M) (scalar t) (Ric t)
      (volumeTraceInvMetricComponents (I := I) (M := M) (G.metric t))
      (volumeTraceFrame (I := I) (M := M)) hScalar x)

theorem volume_variation_ricciFlow_at_of_metricDeriv
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : DifferentialGeometry.RicciFlow.RicciTensorField (I := I) (M := M) Real)
    (scalar : Real → M → Real)
    {f : Real → M → Real} {t₀ : Real}
    (hEq : DifferentialGeometry.RicciFlow.MetricVariationEquationDerivAt (I := I) G Ric
      t₀)
    (hScalar : DifferentialGeometry.Geometry.Curvature.scalarRealizesRicciTraceInFrame (I := I)
      (scalar t₀) (Ric t₀)
      (volumeTraceInvMetricComponents (I := I) (M := M) (G.metric t₀))
      (volumeTraceFrame (I := I) (M := M)))
    (hg : MetricFamilyRegularAt (I := I)
      (metricFamilyForMeasure (I := I) (M := M) G) t₀)
    (hf : FunctionRegularAt f t₀) :
    HasDerivAt
      (fun s : Real => ∫ x, f s x ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x, (deriv (fun s : Real => f s x) t₀ - scalar t₀ x * f t₀ x)
          ∂(volumeMeasureFamily (I := I) (M := M) G t₀))
      t₀ := by
  refine hasDerivAt_integral_volumeMeasureFamily_of_traceTimeDerivMetricAt (I := I) (M := M) G scalar hg hf ?_
  intro x
  exact traceTimeDerivMetricAt_eq_neg_two_scalar_of_metricDeriv
    (I := I) (M := M) G Ric scalar hEq hScalar x

theorem volume_variation_ricciFlow_at_of_metricDeriv_canonicalScalar
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : DifferentialGeometry.RicciFlow.RicciTensorField (I := I) (M := M) Real)
    {f : Real → M → Real} {t₀ : Real}
    (hEq : DifferentialGeometry.RicciFlow.MetricVariationEquationDerivAt (I := I) G Ric
      t₀)
    (hg : MetricFamilyRegularAt (I := I)
      (metricFamilyForMeasure (I := I) (M := M) G) t₀)
    (hf : FunctionRegularAt f t₀) :
    HasDerivAt
      (fun s : Real => ∫ x, f s x ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x, (deriv (fun s : Real => f s x) t₀ -
            scalarCurvatureFromRicciInVolumeFrame (I := I) (M := M) G Ric t₀ x * f t₀ x)
          ∂(volumeMeasureFamily (I := I) (M := M) G t₀))
      t₀ :=
  volume_variation_ricciFlow_at_of_metricDeriv
    (I := I) (M := M) G Ric
    (scalarCurvatureFromRicciInVolumeFrame (I := I) (M := M) G Ric)
    hEq
    (DifferentialGeometry.Geometry.Curvature.scalarCurvatureFromRicciTraceInFrame_realizes
      (I := I) (M := M) (Ric t₀)
      (volumeTraceInvMetricComponents (I := I) (M := M) (G.metric t₀))
      (volumeTraceFrame (I := I) (M := M)))
    hg hf

theorem total_volume_variation_ricciFlow_at_of_metricDeriv
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : DifferentialGeometry.RicciFlow.RicciTensorField (I := I) (M := M) Real)
    {t₀ : Real}
    (hEq : DifferentialGeometry.RicciFlow.MetricVariationEquationDerivAt (I := I) G Ric
      t₀)
    (hg : MetricFamilyRegularAt (I := I)
      (metricFamilyForMeasure (I := I) (M := M) G) t₀) :
    HasDerivAt
      (fun s : Real => ∫ _x, (1 : Real) ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x, - scalarCurvatureFromRicciInVolumeFrame (I := I) (M := M) G Ric t₀ x
          ∂(volumeMeasureFamily (I := I) (M := M) G t₀))
      t₀ := by
  simpa [deriv_const] using
    (volume_variation_ricciFlow_at_of_metricDeriv_canonicalScalar
      (I := I) (M := M) G Ric (f := fun _ : Real => fun _ : M => (1 : Real))
      hEq hg (FunctionRegularAt_one (M := M) t₀))

end Volume
end Evolution
end DifferentialGeometry.RicciFlow

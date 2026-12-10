module

public import DifferentialGeometry.Geometry.Operator.Scalar.ConnectionTraceDivergence
public import DifferentialGeometry.Geometry.Operator.Scalar.WeightedVariationTerms

@[expose] public section

open DifferentialGeometry.Analysis.Integration

open DifferentialGeometry.Geometry.Connection.MetricTrace


set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Geometry.Operator

noncomputable section

open Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates
open scoped _root_.Manifold ContDiff

variable {M : Type*}

section GeometricFirstVariationFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance Scalar.instMeasurableSpace_differentialGeometry : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem first_variation_integral_eq_pre_integration_by_parts
    [T2Space M] [SigmaCompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {scalarCurvaturePath gradPotentialNormSqPath potentialPath :
      Real -> M -> Real}
    {s0 : Real}
    {scalarCurvature lapPotential gradPotentialNormSq potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      weightedDivergenceTrace shiftedTrace scalarCurvatureVariation
      gradPotentialNormSqVariation : M -> Real}
    (hscalar0 : scalarCurvaturePath s0 = scalarCurvature)
    (hgrad0 : gradPotentialNormSqPath s0 = gradPotentialNormSq)
    (hpotential0 : potentialPath s0 = potential)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)))
    (hvariation :
      ∀ x : M,
        fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation x =
          -metricVariationRicciHess x +
            weightedDivergenceTrace x + shiftedTrace x +
            (lapPotential x - gradPotentialNormSq x) *
              expWeightedMeasureVariationFactor potentialVariation
                metricVariationTrace x) :
    (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0)) =
      ∫ x,
        fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
          potentialVariation metricVariationTrace
          metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
            potential) := by
  calc
    (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0))
        =
      ∫ x,
        expNegPotentialDensity potential x *
          fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
            potentialVariation metricVariationTrace
            metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)) := by
      simp only [Analysis.Integration.Measure.Family.volumeMeasureFamily, Analysis.Integration.Measure.Family.metricFamilyForMeasure,
        Analysis.Integration.Measure.Family.riemannianMeasureFamily, hscalar0, hgrad0, hpotential0]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (expWeightedIntegralVariationIntegrand_eq_preIntegrationByParts (M := M)
          (hvariation := hvariation))
    _ =
      ∫ x,
        fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
          potentialVariation metricVariationTrace
          metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
            potential) := by
      exact (expNegPotentialWeightedMeasure_integral_eq_base
        (mu := riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
        (potential := potential)
        (integrand :=
          fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
            potentialVariation metricVariationTrace
            metricVariationRicciHess weightedDivergenceTrace shiftedTrace)
        hmeas).symm

theorem closed_integral_eq_pre_integration_by_parts
    [T2Space M] [SigmaCompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {s0 : Real}
    {scalarCurvature lapPotential potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      weightedDivergenceTrace shiftedTrace closedBracketVariation : M -> Real}
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)))
    (hvariation :
      ∀ x : M,
        closedBracketVariation x =
          -metricVariationRicciHess x +
            weightedDivergenceTrace x + shiftedTrace x) :
    (∫ x,
        expWeightedIntegralVariationIntegrand potential potentialVariation
          metricVariationTrace
          (fFunctionalClosedBracket scalarCurvature lapPotential)
          closedBracketVariation x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0)) =
      ∫ x,
        fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
          potentialVariation metricVariationTrace
          metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
            potential) := by
  calc
    (∫ x,
        expWeightedIntegralVariationIntegrand potential potentialVariation
          metricVariationTrace
          (fFunctionalClosedBracket scalarCurvature lapPotential)
          closedBracketVariation x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0))
        =
      ∫ x,
        expNegPotentialDensity potential x *
          fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
            potentialVariation metricVariationTrace
            metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)) := by
      simp only [Analysis.Integration.Measure.Family.volumeMeasureFamily, Analysis.Integration.Measure.Family.metricFamilyForMeasure,
        Analysis.Integration.Measure.Family.riemannianMeasureFamily]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (expWeightedClosedVariationIntegrand_eq_preIntegrationByParts (M := M)
          (hvariation := hvariation))
    _ =
      ∫ x,
        fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
          potentialVariation metricVariationTrace
          metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
            potential) := by
      exact (expNegPotentialWeightedMeasure_integral_eq_base
        (mu := riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
        (potential := potential)
        (integrand :=
          fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
            potentialVariation metricVariationTrace
            metricVariationRicciHess weightedDivergenceTrace shiftedTrace)
        hmeas).symm

theorem first_variation_eq_pre_integration_by_parts_of_closed_bracket
    [T2Space M] [SigmaCompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {scalarCurvaturePath gradPotentialNormSqPath potentialPath :
      Real -> M -> Real}
    {s0 : Real}
    {scalarCurvature lapPotential potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      weightedDivergenceTrace shiftedTrace scalarCurvatureVariation
      gradPotentialNormSqVariation closedBracketVariation : M -> Real}
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)))
    (hclosed_compare :
      (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0)) =
      ∫ x,
        expWeightedIntegralVariationIntegrand potential potentialVariation
          metricVariationTrace
          (fFunctionalClosedBracket scalarCurvature lapPotential)
          closedBracketVariation x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0))
    (hclosed_variation :
      ∀ x : M,
        closedBracketVariation x =
          -metricVariationRicciHess x +
            weightedDivergenceTrace x + shiftedTrace x) :
    (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0)) =
      ∫ x,
        fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
          potentialVariation metricVariationTrace
          metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
            potential) := by
  rw [hclosed_compare]
  exact closed_integral_eq_pre_integration_by_parts (I := I) (M := M) G hmeas hclosed_variation

theorem bracketClosed_eventually
    {muPath : Real -> Measure M}
    {scalarCurvaturePath lapPotentialPath gradPotentialNormSqPath
      potentialPath : Real -> M -> Real}
    {s0 : Real}
    (hmeas :
      ∀ᶠ s in nhds s0,
        AEMeasurable
          (fun x : M =>
            ENNReal.ofReal (expNegPotentialDensity (potentialPath s) x))
          (muPath s))
    (hibp :
      ∀ᶠ s in nhds s0,
        (∫ x,
          fFunctionalBracket (scalarCurvaturePath s)
            (gradPotentialNormSqPath s) x
          ∂(expNegPotentialWeightedMeasure (muPath s)
              (potentialPath s))) =
        ∫ x,
          fFunctionalClosedBracket (scalarCurvaturePath s)
            (lapPotentialPath s) x
          ∂(expNegPotentialWeightedMeasure (muPath s)
              (potentialPath s))) :
    (fun s : Real =>
      ∫ x,
        expNegPotentialDensity (potentialPath s) x *
          fFunctionalBracket (scalarCurvaturePath s)
            (gradPotentialNormSqPath s) x
        ∂(muPath s)) =ᶠ[nhds s0]
      fun s : Real =>
        ∫ x,
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalClosedBracket (scalarCurvaturePath s)
              (lapPotentialPath s) x
          ∂(muPath s) := by
  filter_upwards [hmeas, hibp] with s hmeas_s hibp_s
  calc
    (∫ x,
      expNegPotentialDensity (potentialPath s) x *
        fFunctionalBracket (scalarCurvaturePath s)
          (gradPotentialNormSqPath s) x
      ∂(muPath s))
        =
      ∫ x,
        fFunctionalBracket (scalarCurvaturePath s)
          (gradPotentialNormSqPath s) x
        ∂(expNegPotentialWeightedMeasure (muPath s)
            (potentialPath s)) := by
        exact (expNegPotentialWeightedMeasure_integral_eq_base
          (mu := muPath s) (potential := potentialPath s)
          (integrand :=
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s)) hmeas_s).symm
    _ =
      ∫ x,
        fFunctionalClosedBracket (scalarCurvaturePath s)
          (lapPotentialPath s) x
        ∂(expNegPotentialWeightedMeasure (muPath s)
            (potentialPath s)) := hibp_s
    _ =
      ∫ x,
        expNegPotentialDensity (potentialPath s) x *
          fFunctionalClosedBracket (scalarCurvaturePath s)
            (lapPotentialPath s) x
        ∂(muPath s) := by
        exact expNegPotentialWeightedMeasure_integral_eq_base
          (mu := muPath s) (potential := potentialPath s)
          (integrand :=
            fFunctionalClosedBracket (scalarCurvaturePath s)
              (lapPotentialPath s)) hmeas_s

theorem closedCompare
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {scalarCurvaturePath lapPotentialPath gradPotentialNormSqPath
      potentialPath : Real -> M -> Real}
    {s0 : Real}
    {scalarCurvature lapPotential potential
      scalarCurvatureVariation lapPotentialVariation
      gradPotentialNormSqVariation potentialVariation metricVariationTrace :
      M -> Real}
    (hbase_eq :
      (fun s : Real =>
        ∫ x,
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x
          ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s)) =ᶠ[nhds s0]
        fun s : Real =>
          ∫ x,
            expNegPotentialDensity (potentialPath s) x *
              fFunctionalClosedBracket (scalarCurvaturePath s)
                (lapPotentialPath s) x
            ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s))
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (hlap_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => lapPotentialPath s x)
          (lapPotentialVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (htrace :
      ∀ x : M,
        Analysis.Integration.Measure.Family.traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      Analysis.Integration.Measure.Family.MetricFamilyRegularAt (I := I)
        (Analysis.Integration.Measure.Family.metricFamilyForMeasure (I := I) (M := M) G))
    (horig_regularity :
      Analysis.Integration.Measure.Family.FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x))
    (hclosed_regularity :
      Analysis.Integration.Measure.Family.FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalClosedBracket (scalarCurvaturePath s)
              (lapPotentialPath s) x))
    (hpotential0 : potentialPath s0 = potential)
    (hscalar0 : scalarCurvaturePath s0 = scalarCurvature)
    (hlap0 : lapPotentialPath s0 = lapPotential) :
    (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0)) =
      ∫ x,
        expWeightedIntegralVariationIntegrand potential potentialVariation
          metricVariationTrace
          (fFunctionalClosedBracket scalarCurvature lapPotential)
          (fFunctionalClosedBracketVariation scalarCurvatureVariation
            lapPotentialVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0) := by
  have horig :=
    fFunctionalBaseIntegral_hasDerivAt_at (I := I) (M := M) G
      hscalar_deriv hgrad_deriv hpotential_deriv htrace hmetric_regularity horig_regularity
  have hclosed :=
    closedBase_deriv (I := I) (M := M) G
      hscalar_deriv hlap_deriv hpotential_deriv htrace hmetric_regularity
      hclosed_regularity
  have hclosed_orig :
      HasDerivAt
        (fun s : Real =>
          ∫ x,
            expNegPotentialDensity (potentialPath s) x *
              fFunctionalBracket (scalarCurvaturePath s)
                (gradPotentialNormSqPath s) x
            ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s))
        (∫ x,
          expWeightedIntegralVariationIntegrand
            (potentialPath s0) potentialVariation metricVariationTrace
            (fFunctionalClosedBracket (scalarCurvaturePath s0)
              (lapPotentialPath s0))
            (fFunctionalClosedBracketVariation scalarCurvatureVariation
              lapPotentialVariation) x
          ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0))
        s0 :=
    hclosed.congr_of_eventuallyEq hbase_eq
  have hderiv_eq := horig.unique hclosed_orig
  calc
    (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0))
        =
      ∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalClosedBracket (scalarCurvaturePath s0)
            (lapPotentialPath s0))
          (fFunctionalClosedBracketVariation scalarCurvatureVariation
            lapPotentialVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0) := hderiv_eq
    _ =
      ∫ x,
        expWeightedIntegralVariationIntegrand potential potentialVariation
          metricVariationTrace
          (fFunctionalClosedBracket scalarCurvature lapPotential)
          (fFunctionalClosedBracketVariation scalarCurvatureVariation
            lapPotentialVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0) := by
        simp [hpotential0, hscalar0, hlap0]

theorem first_variation_eq_pre_integration_by_parts_of_weighted_divergence
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {scalarCurvaturePath lapPotentialPath gradPotentialNormSqPath
      potentialPath : Real -> M -> Real}
    {s0 : Real}
    {scalarCurvature lapPotential potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      weightedDivergenceTrace shiftedTrace scalarCurvatureVariation
      lapPotentialVariation gradPotentialNormSqVariation : M -> Real}
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)))
    (hbase_eq :
      (fun s : Real =>
        ∫ x,
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x
          ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s)) =ᶠ[nhds s0]
        fun s : Real =>
          ∫ x,
            expNegPotentialDensity (potentialPath s) x *
              fFunctionalClosedBracket (scalarCurvaturePath s)
                (lapPotentialPath s) x
            ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s))
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (hlap_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => lapPotentialPath s x)
          (lapPotentialVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (htrace :
      ∀ x : M,
        Analysis.Integration.Measure.Family.traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      Analysis.Integration.Measure.Family.MetricFamilyRegularAt (I := I)
        (Analysis.Integration.Measure.Family.metricFamilyForMeasure (I := I) (M := M) G))
    (horig_regularity :
      Analysis.Integration.Measure.Family.FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x))
    (hclosed_regularity :
      Analysis.Integration.Measure.Family.FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalClosedBracket (scalarCurvaturePath s)
              (lapPotentialPath s) x))
    (hpotential0 : potentialPath s0 = potential)
    (hscalar0 : scalarCurvaturePath s0 = scalarCurvature)
    (hlap0 : lapPotentialPath s0 = lapPotential)
    (hclosed_variation :
      ∀ x : M,
        fFunctionalClosedBracketVariation scalarCurvatureVariation
            lapPotentialVariation x =
          -metricVariationRicciHess x +
            weightedDivergenceTrace x + shiftedTrace x) :
    (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0)) =
      ∫ x,
        fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
          potentialVariation metricVariationTrace
          metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
            potential) := by
  apply first_variation_eq_pre_integration_by_parts_of_closed_bracket (I := I) (M := M) G hmeas
  · exact closedCompare (I := I) (M := M) G hbase_eq
      hscalar_deriv hgrad_deriv hlap_deriv hpotential_deriv htrace
      hmetric_regularity horig_regularity hclosed_regularity hpotential0 hscalar0 hlap0
  · exact hclosed_variation

theorem first_variation_eq_pre_integration_by_parts
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {scalarCurvaturePath lapPotentialPath gradPotentialNormSqPath
      potentialPath : Real -> M -> Real}
    {s0 : Real}
    {scalarCurvature lapPotential potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      weightedDivergenceTrace shiftedTrace scalarCurvatureVariation
      lapPotentialVariation gradPotentialNormSqVariation : M -> Real}
    (hmeas0 :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)))
    (hmeas_near :
      ∀ᶠ s in nhds s0,
        AEMeasurable
          (fun x : M =>
            ENNReal.ofReal (expNegPotentialDensity (potentialPath s) x))
          (Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s))
    (hibp_near :
      ∀ᶠ s in nhds s0,
        (∫ x,
          fFunctionalBracket (scalarCurvaturePath s)
            (gradPotentialNormSqPath s) x
          ∂(expNegPotentialWeightedMeasure
              (Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s)
              (potentialPath s))) =
        ∫ x,
          fFunctionalClosedBracket (scalarCurvaturePath s)
            (lapPotentialPath s) x
          ∂(expNegPotentialWeightedMeasure
              (Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s)
              (potentialPath s)))
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (hlap_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => lapPotentialPath s x)
          (lapPotentialVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (htrace :
      ∀ x : M,
        Analysis.Integration.Measure.Family.traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      Analysis.Integration.Measure.Family.MetricFamilyRegularAt (I := I)
        (Analysis.Integration.Measure.Family.metricFamilyForMeasure (I := I) (M := M) G))
    (horig_regularity :
      Analysis.Integration.Measure.Family.FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x))
    (hclosed_regularity :
      Analysis.Integration.Measure.Family.FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalClosedBracket (scalarCurvaturePath s)
              (lapPotentialPath s) x))
    (hpotential0 : potentialPath s0 = potential)
    (hscalar0 : scalarCurvaturePath s0 = scalarCurvature)
    (hlap0 : lapPotentialPath s0 = lapPotential)
    (hclosed_variation :
      ∀ x : M,
        fFunctionalClosedBracketVariation scalarCurvatureVariation
            lapPotentialVariation x =
          -metricVariationRicciHess x +
            weightedDivergenceTrace x + shiftedTrace x) :
    (∫ x,
        expWeightedIntegralVariationIntegrand
          (potentialPath s0) potentialVariation metricVariationTrace
          (fFunctionalBracket (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0))
          (fFunctionalBracketVariation scalarCurvatureVariation
            gradPotentialNormSqVariation) x
        ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0)) =
      ∫ x,
        fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
          potentialVariation metricVariationTrace
          metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
            potential) := by
  apply first_variation_eq_pre_integration_by_parts_of_weighted_divergence (I := I) (M := M) G hmeas0
  · exact bracketClosed_eventually
      (M := M)
      (muPath := Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G)
      (scalarCurvaturePath := scalarCurvaturePath)
      (lapPotentialPath := lapPotentialPath)
      (gradPotentialNormSqPath := gradPotentialNormSqPath)
      (potentialPath := potentialPath)
      (s0 := s0)
      hmeas_near hibp_near
  · exact hscalar_deriv
  · exact hgrad_deriv
  · exact hlap_deriv
  · exact hpotential_deriv
  · exact htrace
  · exact hmetric_regularity
  · exact horig_regularity
  · exact hclosed_regularity
  · exact hpotential0
  · exact hscalar0
  · exact hlap0
  · exact hclosed_variation

theorem fFunctionalFirstVariationFormula_of_trace_vector
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {firstVariation : Real}
    {scalarCurvature lapPotential gradPotentialNormSq potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      weightedDivergenceTrace shiftedTrace rawTrace actionTrace q : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (hq : ContMDiff I 𝓘(Real, Real) ∞ q)
    (traceVec : Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hfirst :
      firstVariation =
        ∫ x,
          fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
            potentialVariation metricVariationTrace
            metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
          ∂(expNegPotentialWeightedMeasure
              (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hfinal_int :
      Integrable
        (fFunctionalFirstVariationIntegrand scalarCurvature lapPotential
          gradPotentialNormSq potentialVariation metricVariationTrace
          metricVariationRicciHess)
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hdiv_int :
      Integrable weightedDivergenceTrace
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hshift_int :
      Integrable shiftedTrace
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hcorr_int :
      Integrable
        (fun x : M =>
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x *
            (lapPotential x - gradPotentialNormSq x))
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hdivTrace :
      ∀ x : M,
        DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula.divergenceG
            (I := I) g traceVec x =
          rawTrace x)
    (hactionTrace :
      ∀ x : M,
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction
            (I := I) traceVec potential x =
          actionTrace x)
    (hweighted :
      ∀ x : M,
        weightedDivergenceTrace x = rawTrace x - actionTrace x)
    (hlap :
      ∀ x : M,
        lapPotential x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hpotential⟩ x)
    (hgradSq :
      ∀ x : M,
        gradPotentialNormSq x =
          g.inner x
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x)
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x))
    (hshift :
      ∀ x : M,
        shiftedTrace x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hq⟩ x)
    (hqeq :
      ∀ x : M,
        q x = potentialVariation x - metricVariationTrace x / 2) :
    FFunctionalFirstVariationFormula
      (expNegPotentialWeightedMeasure
        (riemannianVolumeMeasure (I := I) (M := M) g) potential)
      firstVariation scalarCurvature lapPotential gradPotentialNormSq
      potentialVariation metricVariationTrace metricVariationRicciHess := by
  have hdiv_zero :
      ∫ x, weightedDivergenceTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) = 0 :=
    weightedDivZero_of_connTrace (I := I) g hpotential traceVec hmeas
      hdivTrace hactionTrace hweighted
  have hshift_eq :
      ∫ x, shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) =
        ∫ x,
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x *
            (DifferentialGeometry.Geometry.Operator.ΔG
                (I := I) g ⟨_, hpotential⟩ x -
              g.inner x
                ((DifferentialGeometry.Geometry.Operator.gradG
                  (I := I) g ⟨_, hpotential⟩ :
                  Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x)
                ((DifferentialGeometry.Geometry.Operator.gradG
                  (I := I) g ⟨_, hpotential⟩ :
                  Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x))
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) :=
    shiftIntEq (I := I) g hpotential hq hmeas hshift hqeq
  have hshift_final :
      ∫ x, shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) =
        ∫ x,
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x *
            (lapPotential x - gradPotentialNormSq x)
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) := by
    calc
      ∫ x, shiftedTrace x
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) =
        ∫ x,
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x *
            (DifferentialGeometry.Geometry.Operator.ΔG
                (I := I) g ⟨_, hpotential⟩ x -
              g.inner x
                ((DifferentialGeometry.Geometry.Operator.gradG
                  (I := I) g ⟨_, hpotential⟩ :
                  Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x)
                ((DifferentialGeometry.Geometry.Operator.gradG
                  (I := I) g ⟨_, hpotential⟩ :
                  Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x))
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) := hshift_eq
      _ = ∫ x,
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x *
            (lapPotential x - gradPotentialNormSq x)
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) potential) := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall ?_
        intro x
        simp [hlap x, hgradSq x]
  exact fFunctionalFirstVariationFormula_of_integration_by_parts
    (weightedMeasure :=
      expNegPotentialWeightedMeasure
        (riemannianVolumeMeasure (I := I) (M := M) g) potential)
    hfirst hfinal_int hdiv_int hshift_int hcorr_int hdiv_zero hshift_final

theorem fFunctionalFirstVariationFormula_of_connection_trace_field
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 2)
    {firstVariation : Real}
    {scalarCurvature lapPotential gradPotentialNormSq potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      weightedDivergenceTrace shiftedTrace rawTrace actionTrace q : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (hq : ContMDiff I 𝓘(Real, Real) ∞ q)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hfirst :
      firstVariation =
        ∫ x,
          fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
            potentialVariation metricVariationTrace
            metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
          ∂(expNegPotentialWeightedMeasure
              (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hfinal_int :
      Integrable
        (fFunctionalFirstVariationIntegrand scalarCurvature lapPotential
          gradPotentialNormSq potentialVariation metricVariationTrace
          metricVariationRicciHess)
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hdiv_int :
      Integrable weightedDivergenceTrace
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hshift_int :
      Integrable shiftedTrace
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hcorr_int :
      Integrable
        (fun x : M =>
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x *
            (lapPotential x - gradPotentialNormSq x))
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hdivTrace :
      ∀ x : M,
        DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula.divergenceG
            (I := I) g (connTraceField (I := I) g A) x =
          rawTrace x)
    (hactionTrace :
      ∀ x : M,
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction
            (I := I) (connTraceField (I := I) g A) potential x =
          actionTrace x)
    (hweighted :
      ∀ x : M,
        weightedDivergenceTrace x = rawTrace x - actionTrace x)
    (hlap :
      ∀ x : M,
        lapPotential x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hpotential⟩ x)
    (hgradSq :
      ∀ x : M,
        gradPotentialNormSq x =
          g.inner x
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x)
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x))
    (hshift :
      ∀ x : M,
        shiftedTrace x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hq⟩ x)
    (hqeq :
      ∀ x : M,
        q x = potentialVariation x - metricVariationTrace x / 2) :
    FFunctionalFirstVariationFormula
      (expNegPotentialWeightedMeasure
        (riemannianVolumeMeasure (I := I) (M := M) g) potential)
      firstVariation scalarCurvature lapPotential gradPotentialNormSq
      potentialVariation metricVariationTrace metricVariationRicciHess :=
  fFunctionalFirstVariationFormula_of_trace_vector (I := I) g hpotential hq
    (connTraceField (I := I) g A)
    hmeas hfirst hfinal_int hdiv_int hshift_int hcorr_int
    hdivTrace hactionTrace hweighted hlap hgradSq hshift hqeq

theorem fFunctionalFirstVariationFormula_of_connection_trace_components
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 2)
    {firstVariation : Real}
    {scalarCurvature lapPotential gradPotentialNormSq potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      weightedDivergenceTrace shiftedTrace q : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (hq : ContMDiff I 𝓘(Real, Real) ∞ q)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hfirst :
      firstVariation =
        ∫ x,
          fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
            potentialVariation metricVariationTrace
            metricVariationRicciHess weightedDivergenceTrace shiftedTrace x
          ∂(expNegPotentialWeightedMeasure
              (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hfinal_int :
      Integrable
        (fFunctionalFirstVariationIntegrand scalarCurvature lapPotential
          gradPotentialNormSq potentialVariation metricVariationTrace
          metricVariationRicciHess)
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hdiv_int :
      Integrable weightedDivergenceTrace
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hshift_int :
      Integrable shiftedTrace
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hcorr_int :
      Integrable
        (fun x : M =>
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x *
            (lapPotential x - gradPotentialNormSq x))
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hweighted :
      ∀ x : M,
        weightedDivergenceTrace x =
          connTraceRawDiv (I := I) g A x -
            connTraceAction (I := I) g A potential x)
    (hlap :
      ∀ x : M,
        lapPotential x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hpotential⟩ x)
    (hgradSq :
      ∀ x : M,
        gradPotentialNormSq x =
          g.inner x
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x)
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x))
    (hshift :
      ∀ x : M,
        shiftedTrace x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hq⟩ x)
    (hqeq :
      ∀ x : M,
        q x = potentialVariation x - metricVariationTrace x / 2) :
    FFunctionalFirstVariationFormula
      (expNegPotentialWeightedMeasure
        (riemannianVolumeMeasure (I := I) (M := M) g) potential)
      firstVariation scalarCurvature lapPotential gradPotentialNormSq
      potentialVariation metricVariationTrace metricVariationRicciHess := by
  exact fFunctionalFirstVariationFormula_of_connection_trace_field (I := I) g A hpotential hq hmeas
    hfirst hfinal_int hdiv_int hshift_int hcorr_int
    (rawTrace := connTraceRawDiv (I := I) g A)
    (actionTrace := connTraceAction (I := I) g A potential)
    (fun x => rfl)
    (connTraceAction_eq (I := I) g A potential)
    hweighted hlap hgradSq hshift hqeq

theorem fFunctionalFirstVariationFormula_of_christoffel_variation_components
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 2)
    (nablaChristoffelVariation :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (christoffelVariation :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (gradPotential : M -> CoordinateIdx (𝕜 := Real) E -> Real)
    {firstVariation : Real}
    {scalarCurvature lapPotential gradPotentialNormSq potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      shiftedTrace q : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (hq : ContMDiff I 𝓘(Real, Real) ∞ q)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hfirst :
      firstVariation =
        ∫ x,
          fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
            potentialVariation metricVariationTrace
            metricVariationRicciHess
            (christoffelWeightedDivergenceTrace (I := I) g
              nablaChristoffelVariation christoffelVariation gradPotential)
            shiftedTrace x
          ∂(expNegPotentialWeightedMeasure
              (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hfinal_int :
      Integrable
        (fFunctionalFirstVariationIntegrand scalarCurvature lapPotential
          gradPotentialNormSq potentialVariation metricVariationTrace
          metricVariationRicciHess)
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hdiv_int :
      Integrable
        (christoffelWeightedDivergenceTrace (I := I) g
          nablaChristoffelVariation christoffelVariation gradPotential)
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hshift_int :
      Integrable shiftedTrace
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hcorr_int :
      Integrable
        (fun x : M =>
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x *
            (lapPotential x - gradPotentialNormSq x))
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) potential))
    (hA :
      ∀ x : M, ∀ p i j : CoordinateIdx (𝕜 := Real) E,
        componentRS (I := I)
            (coordinateFrameAtBasis (I := I) x (coordinateFrameAt_mem (I := I) x))
            (A x) (fun _ : Fin 1 => p)
            (fun q : Fin 2 => if q = 0 then i else j) =
          christoffelVariation x p i j)
    (hgrad :
      ∀ x : M, ∀ p : CoordinateIdx (𝕜 := Real) E,
        mvfderiv (I := I) potential x (coordinateFrameAt (I := I) x p x) =
          gradPotential x p)
    (hzero : ∀ x : M, ∀ d i j : CoordinateIdx (𝕜 := Real) E,
      MetricCompatibility.inverseMetricCovDerivForMetricCompInFrame
        (I := I)
        (fun y : M => fun a b : CoordinateIdx (𝕜 := Real) E =>
          MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x a b
            (extChartAt I x y))
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (coordinateFrameAt (I := I) x)
        (coordinateFrameAt_isLocalFrame_one (I := I) x)
        x d i j = 0)
    (hNabla : ∀ x : M, ∀ d k i j : CoordinateIdx (𝕜 := Real) E,
      nablaChristoffelVariation x d k i j =
        mvfderiv (I := I) (compFun (I := I) A x k i j) x
            (coordinateFrameAt (I := I) x d x) +
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelSymbolInFrame
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x d a k *
              componentRS (I := I)
                (coordinateFrameAtBasis (I := I) x
                  (coordinateFrameAt_mem (I := I) x))
                (A x) (fun _ : Fin 1 => a)
                (fun q : Fin 2 => if q = 0 then i else j)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelSymbolInFrame
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x d i a *
              componentRS (I := I)
                (coordinateFrameAtBasis (I := I) x
                  (coordinateFrameAt_mem (I := I) x))
                (A x) (fun _ : Fin 1 => k)
                (fun q : Fin 2 => if q = 0 then a else j)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelSymbolInFrame
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x d j a *
              componentRS (I := I)
                (coordinateFrameAtBasis (I := I) x
                  (coordinateFrameAt_mem (I := I) x))
                (A x) (fun _ : Fin 1 => k)
                (fun q : Fin 2 => if q = 0 then i else a)))
    (hGamma : ∀ x : M, ∀ d a k : CoordinateIdx (𝕜 := Real) E,
      Connection.christoffelSymbolInFrame (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (coordinateFrameAt (I := I) x)
        (coordinateFrameAt_isLocalFrame_one (I := I) x) x d a k =
      Connection.christoffelSymbolInFrame (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (coordinateFrameAt (I := I) x)
        (coordinateFrameAt_isLocalFrame_one (I := I) x) x a d k)
    (hlap :
      ∀ x : M,
        lapPotential x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hpotential⟩ x)
    (hgradSq :
      ∀ x : M,
        gradPotentialNormSq x =
          g.inner x
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x)
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) g ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x))
    (hshift :
      ∀ x : M,
        shiftedTrace x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) g ⟨_, hq⟩ x)
    (hqeq :
      ∀ x : M,
        q x = potentialVariation x - metricVariationTrace x / 2) :
    FFunctionalFirstVariationFormula
      (expNegPotentialWeightedMeasure
        (riemannianVolumeMeasure (I := I) (M := M) g) potential)
      firstVariation scalarCurvature lapPotential gradPotentialNormSq
      potentialVariation metricVariationTrace metricVariationRicciHess := by
  have hraw :
      ∀ x : M,
        connTraceRawDiv (I := I) g A x =
          gammaRawDivergenceTrace (I := I) g nablaChristoffelVariation x :=
    connTraceRaw_of_components (I := I)
      (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) g rfl A
      nablaChristoffelVariation hzero hNabla hGamma
  have hweighted :
      ∀ x : M,
        christoffelWeightedDivergenceTrace (I := I) g
            nablaChristoffelVariation christoffelVariation gradPotential x =
          connTraceRawDiv (I := I) g A x -
            connTraceAction (I := I) g A potential x :=
    christoffelWeightedDivergenceTrace_eq_connTrace_sub_action (I := I) g A potential nablaChristoffelVariation
      christoffelVariation gradPotential hraw hA hgrad
  exact fFunctionalFirstVariationFormula_of_connection_trace_components (I := I) g A
    (weightedDivergenceTrace :=
      christoffelWeightedDivergenceTrace (I := I) g
        nablaChristoffelVariation christoffelVariation gradPotential)
    hpotential hq hmeas hfirst hfinal_int hdiv_int hshift_int hcorr_int
    hweighted hlap hgradSq hshift hqeq

theorem fFunctionalFirstVariationFormula_of_metric_connection_family
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily
      (I := I) (M := M) Real)
    {s0 : Real}
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 2)
    (nablaChristoffelVariation :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (christoffelVariation :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (gradPotential : M -> CoordinateIdx (𝕜 := Real) E -> Real)
    {scalarCurvaturePath lapPotentialPath gradPotentialNormSqPath
      potentialPath : Real -> M -> Real}
    {firstVariation : Real}
    {scalarCurvature lapPotential gradPotentialNormSq potential
      potentialVariation metricVariationTrace metricVariationRicciHess
      shiftedTrace q scalarCurvatureVariation lapPotentialVariation
      gradPotentialNormSqVariation : M -> Real}
    (hpotential : ContMDiff I 𝓘(Real, Real) ∞ potential)
    (hq : ContMDiff I 𝓘(Real, Real) ∞ q)
    (hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity potential x))
        (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)))
    (hfirstVariation :
      firstVariation =
        ∫ x,
          expWeightedIntegralVariationIntegrand
            (potentialPath s0) potentialVariation metricVariationTrace
            (fFunctionalBracket (scalarCurvaturePath s0)
              (gradPotentialNormSqPath s0))
            (fFunctionalBracketVariation scalarCurvatureVariation
              gradPotentialNormSqVariation) x
          ∂(Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s0))
    (hmeas_near :
      ∀ᶠ s in nhds s0,
        AEMeasurable
          (fun x : M =>
            ENNReal.ofReal (expNegPotentialDensity (potentialPath s) x))
          (Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s))
    (hibp_near :
      ∀ᶠ s in nhds s0,
        (∫ x,
          fFunctionalBracket (scalarCurvaturePath s)
            (gradPotentialNormSqPath s) x
          ∂(expNegPotentialWeightedMeasure
              (Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s)
              (potentialPath s))) =
        ∫ x,
          fFunctionalClosedBracket (scalarCurvaturePath s)
            (lapPotentialPath s) x
          ∂(expNegPotentialWeightedMeasure
              (Analysis.Integration.Measure.Family.volumeMeasureFamily (I := I) (M := M) G s)
              (potentialPath s)))
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (hlap_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => lapPotentialPath s x)
          (lapPotentialVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (htrace :
      ∀ x : M,
        Analysis.Integration.Measure.Family.traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      Analysis.Integration.Measure.Family.MetricFamilyRegularAt (I := I)
        (Analysis.Integration.Measure.Family.metricFamilyForMeasure (I := I) (M := M) G))
    (horig_regularity :
      Analysis.Integration.Measure.Family.FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalBracket (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) x))
    (hclosed_regularity :
      Analysis.Integration.Measure.Family.FunctionRegularAt
        (fun s : Real => fun x : M =>
          expNegPotentialDensity (potentialPath s) x *
            fFunctionalClosedBracket (scalarCurvaturePath s)
              (lapPotentialPath s) x))
    (hpotential0 : potentialPath s0 = potential)
    (hscalar0 : scalarCurvaturePath s0 = scalarCurvature)
    (hlap0 : lapPotentialPath s0 = lapPotential)
    (hclosed_variation :
      ∀ x : M,
        fFunctionalClosedBracketVariation scalarCurvatureVariation
            lapPotentialVariation x =
          -metricVariationRicciHess x +
            christoffelWeightedDivergenceTrace (I := I) (G.metric s0)
              nablaChristoffelVariation christoffelVariation gradPotential x +
            shiftedTrace x)
    (hfinal_int :
      Integrable
        (fFunctionalFirstVariationIntegrand scalarCurvature lapPotential
          gradPotentialNormSq potentialVariation metricVariationTrace
          metricVariationRicciHess)
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)) potential))
    (hdiv_int :
      Integrable
        (christoffelWeightedDivergenceTrace (I := I) (G.metric s0)
          nablaChristoffelVariation christoffelVariation gradPotential)
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)) potential))
    (hshift_int :
      Integrable shiftedTrace
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)) potential))
    (hcorr_int :
      Integrable
        (fun x : M =>
          expWeightedMeasureVariationFactor potentialVariation
            metricVariationTrace x *
            (lapPotential x - gradPotentialNormSq x))
        (expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)) potential))
    (hA :
      ∀ x : M, ∀ p i j : CoordinateIdx (𝕜 := Real) E,
        componentRS (I := I)
            (coordinateFrameAtBasis (I := I) x (coordinateFrameAt_mem (I := I) x))
            (A x) (fun _ : Fin 1 => p)
            (fun q : Fin 2 => if q = 0 then i else j) =
          christoffelVariation x p i j)
    (hgrad :
      ∀ x : M, ∀ p : CoordinateIdx (𝕜 := Real) E,
        mvfderiv (I := I) potential x (coordinateFrameAt (I := I) x p x) =
          gradPotential x p)
    (hzero : ∀ x : M, ∀ d i j : CoordinateIdx (𝕜 := Real) E,
      MetricCompatibility.inverseMetricCovDerivForMetricCompInFrame
        (I := I)
        (fun y : M => fun a b : CoordinateIdx (𝕜 := Real) E =>
          MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) (G.metric s0) x a b
            (extChartAt I x y))
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (G.metric s0))
        (coordinateFrameAt (I := I) x)
        (coordinateFrameAt_isLocalFrame_one (I := I) x)
        x d i j = 0)
    (hNabla : ∀ x : M, ∀ d k i j : CoordinateIdx (𝕜 := Real) E,
      nablaChristoffelVariation x d k i j =
        mvfderiv (I := I) (compFun (I := I) A x k i j) x
            (coordinateFrameAt (I := I) x d x) +
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelSymbolInFrame
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (G.metric s0))
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x d a k *
              componentRS (I := I)
                (coordinateFrameAtBasis (I := I) x
                  (coordinateFrameAt_mem (I := I) x))
                (A x) (fun _ : Fin 1 => a)
                (fun q : Fin 2 => if q = 0 then i else j)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelSymbolInFrame
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (G.metric s0))
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x d i a *
              componentRS (I := I)
                (coordinateFrameAtBasis (I := I) x
                  (coordinateFrameAt_mem (I := I) x))
                (A x) (fun _ : Fin 1 => k)
                (fun q : Fin 2 => if q = 0 then a else j)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelSymbolInFrame
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (G.metric s0))
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x d j a *
              componentRS (I := I)
                (coordinateFrameAtBasis (I := I) x
                  (coordinateFrameAt_mem (I := I) x))
                (A x) (fun _ : Fin 1 => k)
                (fun q : Fin 2 => if q = 0 then i else a)))
    (hGamma : ∀ x : M, ∀ d a k : CoordinateIdx (𝕜 := Real) E,
      Connection.christoffelSymbolInFrame
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (G.metric s0))
        (coordinateFrameAt (I := I) x)
        (coordinateFrameAt_isLocalFrame_one (I := I) x) x d a k =
      Connection.christoffelSymbolInFrame
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (G.metric s0))
        (coordinateFrameAt (I := I) x)
        (coordinateFrameAt_isLocalFrame_one (I := I) x) x a d k)
    (hlap :
      ∀ x : M,
        lapPotential x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) (G.metric s0) ⟨_, hpotential⟩ x)
    (hgradSq :
      ∀ x : M,
        gradPotentialNormSq x =
          (G.metric s0).inner x
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) (G.metric s0) ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x)
            ((DifferentialGeometry.Geometry.Operator.gradG
              (I := I) (G.metric s0) ⟨_, hpotential⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M -> Type _)⟯) x))
    (hshift :
      ∀ x : M,
        shiftedTrace x =
          DifferentialGeometry.Geometry.Operator.ΔG
            (I := I) (G.metric s0) ⟨_, hq⟩ x)
    (hqeq :
      ∀ x : M,
        q x = potentialVariation x - metricVariationTrace x / 2) :
    FFunctionalFirstVariationFormula
      (expNegPotentialWeightedMeasure
        (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0)) potential)
      firstVariation scalarCurvature lapPotential gradPotentialNormSq
      potentialVariation metricVariationTrace metricVariationRicciHess := by
  have hfirst_pre :
      firstVariation =
        ∫ x,
          fFunctionalPreIntegrationByPartsIntegrand scalarCurvature lapPotential
            potentialVariation metricVariationTrace
            metricVariationRicciHess
            (christoffelWeightedDivergenceTrace (I := I) (G.metric s0)
              nablaChristoffelVariation christoffelVariation gradPotential)
            shiftedTrace x
          ∂(expNegPotentialWeightedMeasure
              (riemannianVolumeMeasure (I := I) (M := M) (G.metric s0))
              potential) := by
    refine hfirstVariation.trans ?_
    exact first_variation_eq_pre_integration_by_parts (I := I) (M := M) G hmeas hmeas_near
      hibp_near hscalar_deriv hgrad_deriv hlap_deriv hpotential_deriv
      htrace hmetric_regularity horig_regularity hclosed_regularity hpotential0 hscalar0 hlap0
      hclosed_variation
  exact fFunctionalFirstVariationFormula_of_christoffel_variation_components (I := I) (G.metric s0) A
    nablaChristoffelVariation christoffelVariation gradPotential
    hpotential hq hmeas hfirst_pre
    hfinal_int hdiv_int hshift_int hcorr_int hA hgrad
    hzero hNabla hGamma hlap hgradSq hshift hqeq

end GeometricFirstVariationFormula

end

end DifferentialGeometry.Geometry.Operator

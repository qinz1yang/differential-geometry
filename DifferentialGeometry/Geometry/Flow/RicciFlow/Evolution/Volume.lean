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

private theorem chartGramMatrix_inv_symm
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank Real E)) :
    ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x)⁻¹) j i =
      ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x)⁻¹) i j := by
  have hHerm :
      ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x)⁻¹).IsHermitian :=
    (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian (I := I) g x x).inv
  simpa [star_trivial] using hHerm.apply i j

theorem traceTimeDerivMetricAt_eq_neg_two_scalar
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : DifferentialGeometry.RicciFlow.RicciTensorField (I := I) (M := M) Real)
    (scalar : Real → M → Real)
    {t : Real} {x : M}
    (hEq : ∀ X Y : TangentSpace I x,
      deriv (fun s : Real => (G.metric s).inner x X Y) t = (-2 : Real) * Ric t x X Y)
    (hScalar :
      scalar t x =
        ∑ i : Fin (Module.finrank Real E),
          ∑ j : Fin (Module.finrank Real E),
            ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric t) x x)⁻¹) i j *
              Ric t x
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) :
    traceTimeDerivMetricAt (I := I) G t x = (-2 : Real) * scalar t x := by
  classical
  let Gmat : Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric t) x x
  let dG : Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
    Matrix.of fun i j =>
      deriv (fun s : Real =>
        (G.metric s).inner x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) t
  have htrace :
      traceTimeDerivMetricAt (I := I) G t x =
        Matrix.trace (Gmat⁻¹ * dG) := by
    simp [traceTimeDerivMetric_eq, metricFamilyForMeasure,
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, Gmat, dG]
  have hdG :
      dG =
        Matrix.of fun i j : Fin (Module.finrank Real E) =>
          (-2 : Real) *
            Ric t x
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x) := by
    ext i j
    simpa [dG] using
      hEq
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)
  have hInvSymm :
      ∀ i j : Fin (Module.finrank Real E), Gmat⁻¹ j i = Gmat⁻¹ i j := by
    intro i j
    simpa [Gmat] using
      chartGramMatrix_inv_symm (I := I) (M := M) (G.metric t) x i j
  rw [htrace, hdG]
  calc
    Matrix.trace
        (Gmat⁻¹ *
          Matrix.of fun i j : Fin (Module.finrank Real E) =>
            (-2 : Real) *
              Ric t x
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x))
        =
        Matrix.trace
          ((Matrix.of fun i j : Fin (Module.finrank Real E) =>
            (-2 : Real) *
              Ric t x
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) * Gmat⁻¹) := by
          rw [Matrix.trace_mul_comm]
    _ =
        ∑ i : Fin (Module.finrank Real E),
          ∑ j : Fin (Module.finrank Real E),
            ((-2 : Real) *
              Ric t x
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) * Gmat⁻¹ j i := by
          simp [Matrix.trace, Matrix.mul_apply]
    _ =
        (-2 : Real) *
          (∑ i : Fin (Module.finrank Real E),
            ∑ j : Fin (Module.finrank Real E),
              Gmat⁻¹ i j *
                Ric t x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) := by
          simp_rw [hInvSymm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
    _ = (-2 : Real) * scalar t x := by
          rw [hScalar]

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

theorem volume_variation_ricciFlow_at
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (scalar : Real → M → Real)
    {f : Real → M → Real} {t₀ : Real}
    (hg : MetricFamilyRegularAt (I := I)
      (metricFamilyForMeasure (I := I) (M := M) G) t₀)
    (hf : FunctionRegularAt f t₀)
    (htrace :
      ∀ x : M, traceTimeDerivMetricAt (I := I) G t₀ x =
        (-2 : Real) * scalar t₀ x) :
    HasDerivAt
      (fun s : Real => ∫ x, f s x ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x, (deriv (fun s : Real => f s x) t₀ - scalar t₀ x * f t₀ x)
          ∂(volumeMeasureFamily (I := I) (M := M) G t₀))
      t₀ := by
  have hclean :=
    volume_variation_formula_at (I := I) (M := M) G (f := f) (t₀ := t₀) hg hf
  refine hclean.congr_deriv ?_
  apply integral_congr_ae
  filter_upwards with x
  have hx := htrace x
  calc
    deriv (fun s : Real => f s x) t₀ +
        (1 / 2 : Real) * traceTimeDerivMetricAt (I := I) G t₀ x * f t₀ x
        =
        deriv (fun s : Real => f s x) t₀ +
          ((1 / 2 : Real) * ((-2 : Real) * scalar t₀ x)) * f t₀ x := by
          rw [hx]
    _ = deriv (fun s : Real => f s x) t₀ - scalar t₀ x * f t₀ x := by
          ring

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
  refine volume_variation_ricciFlow_at (I := I) (M := M) G scalar hg hf ?_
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

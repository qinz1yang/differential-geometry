module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Metric
public import DifferentialGeometry.Geometry.Metric.Family.Defs

@[expose] public section


set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Integration.Measure.Family

noncomputable section

open MeasureTheory
open scoped Manifold _root_.Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance VolumeVariation.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev metricFamilyForMeasure
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real) :
    Real → SmoothRiemannianMetric I M :=
  fun t => G.metric t

abbrev metricFamilyForMeasureOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D) :
    Real → SmoothRiemannianMetric I M :=
  fun t => G.metric t

abbrev volumeMeasureFamily [T2Space M] [SigmaCompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real) :
    Real → MeasureTheory.Measure M :=
  riemannianMeasureFamily (I := I) (M := M) (metricFamilyForMeasure (I := I) (M := M) G)

abbrev volumeMeasureFamilyOn [T2Space M] [SigmaCompactSpace M]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D) :
    Real → MeasureTheory.Measure M :=
  riemannianMeasureFamily (I := I) (M := M) (metricFamilyForMeasureOn (I := I) (M := M) G)

abbrev traceTimeDerivMetricAt
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
      (t : Real) (x : M) :
    Real :=
  traceTimeDerivMetric (I := I) (metricFamilyForMeasure (I := I) (M := M) G) t x

@[simp]
theorem traceTimeDerivMetricAt_eq
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
      (t : Real) (x : M) :
    traceTimeDerivMetricAt (I := I) G t x =
      traceTimeDerivMetric (I := I) (metricFamilyForMeasure (I := I) (M := M) G) t x := rfl

abbrev traceTimeDerivMetricOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D)
      (t : Real) (x : M) :
    Real :=
  traceTimeDerivMetric (I := I) (metricFamilyForMeasureOn (I := I) (M := M) G) t x

theorem volume_variation_formula
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {f : ℝ → M → ℝ} {t₀ : ℝ}
    (hg : MetricFamilyRegularAt (I := I) g_fam)
    (hf : FunctionRegularAt f) :
    HasDerivAt
      (fun s : ℝ => ∫ x, f s x ∂(riemannianMeasureFamily (I := I) (M := M) g_fam s))
      (∫ x, (deriv (fun s : ℝ => f s x) t₀
              + (1/2) * traceTimeDerivMetric (I := I) g_fam t₀ x * f t₀ x)
          ∂(riemannianMeasureFamily (I := I) (M := M) g_fam t₀))
      t₀ := by
  exact first_variation_of_volume (I := I) (M := M) hg hf

theorem volume_variation_formula_at
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {f : Real → M → Real} {t₀ : Real}
    (hg : MetricFamilyRegularAt (I := I) (metricFamilyForMeasure (I := I) (M := M) G))
    (hf : FunctionRegularAt f) :
    HasDerivAt
      (fun s : Real => ∫ x, f s x ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x, (deriv (fun s : Real => f s x) t₀
            + (1 / 2 : Real) * traceTimeDerivMetricAt (I := I) G t₀ x * f t₀ x)
          ∂(volumeMeasureFamily (I := I) (M := M) G t₀))
      t₀ := by
  simpa [volumeMeasureFamily, traceTimeDerivMetricAt] using
    (volume_variation_formula (I := I) (M := M)
      (g_fam := metricFamilyForMeasure (I := I) (M := M) G)
      (f := f) (t₀ := t₀) hg hf)

private theorem chartGramMatrix_inv_symm
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank Real E)) :
    ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x)⁻¹) j i =
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x)⁻¹) i j := by
  have hHerm :
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x)⁻¹).IsHermitian :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_isHermitian (I := I) g x x).inv
  simpa [star_trivial] using hHerm.apply i j

theorem traceTimeDerivMetricAt_eq_neg_two_scalar
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : DifferentialGeometry.Geometry.Metric.Family.RicciTensorField (I := I) (M := M) Real)
    (scalar : Real → M → Real)
    {t : Real} {x : M}
    (hEq : ∀ X Y : TangentSpace I x,
      deriv (fun s : Real => (G.metric s).inner x X Y) t = (-2 : Real) * Ric t x X Y)
    (hScalar :
      scalar t x =
        ∑ i : Fin (Module.finrank Real E),
          ∑ j : Fin (Module.finrank Real E),
            ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (G.metric t) x x)⁻¹) i j *
              Ric t x
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)) :
    traceTimeDerivMetricAt (I := I) G t x = (-2 : Real) * scalar t x := by
  classical
  let Gmat : Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (G.metric t) x x
  let dG : Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
    Matrix.of fun i j =>
      deriv (fun s : Real =>
        (G.metric s).inner x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)) t
  have htrace :
      traceTimeDerivMetricAt (I := I) G t x =
        Matrix.trace (Gmat⁻¹ * dG) := by
    simp [traceTimeDerivMetric_eq, metricFamilyForMeasure,
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, Gmat, dG]
  have hdG :
      dG =
        Matrix.of fun i j : Fin (Module.finrank Real E) =>
          (-2 : Real) *
            Ric t x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x) := by
    ext i j
    simpa [dG] using
      hEq
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)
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
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x))
        =
        Matrix.trace
          ((Matrix.of fun i j : Fin (Module.finrank Real E) =>
            (-2 : Real) *
              Ric t x
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)) * Gmat⁻¹) := by
          rw [Matrix.trace_mul_comm]
    _ =
        ∑ i : Fin (Module.finrank Real E),
          ∑ j : Fin (Module.finrank Real E),
            ((-2 : Real) *
              Ric t x
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)) * Gmat⁻¹ j i := by
          simp [Matrix.trace, Matrix.mul_apply]
    _ =
        (-2 : Real) *
          (∑ i : Fin (Module.finrank Real E),
            ∑ j : Fin (Module.finrank Real E),
              Gmat⁻¹ i j *
                Ric t x
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)) := by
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

end

end DifferentialGeometry.Analysis.Integration.Measure.Family

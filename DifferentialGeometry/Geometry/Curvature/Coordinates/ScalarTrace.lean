module

public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Operator.MetricTraceTimeDerivative
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Integral.Measure

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metricScalar_chartTrace_eq
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    metricScalarAt (I := I) g x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α i j (extChartAt I α x) *
          ricciTensor (I := I) g x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hxsrc : x ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
  have hgram : ∀ k l : Fin (Module.finrank ℝ E),
      g.inner x (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hbase k) (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hbase l)
        = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x k l := by
    intro k l
    rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
    exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply (I := I) g α x k l).symm
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) g x
      (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hbase)
      (fun k l => chartInvGramMatrix (I := I) g α x k l) := by
    intro i j
    refine ⟨?_, ?_⟩
    · simp only [hgram]
      rw [← Matrix.mul_apply, chartInvGramMatrix_mul_chartGramMatrix (I := I) g α hbase,
        Matrix.one_apply]
    · simp only [hgram]
      rw [← Matrix.mul_apply, chartGramMatrix_mul_chartInvGramMatrix (I := I) g α hbase,
        Matrix.one_apply]
  have htrace := DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis
    (I := I) g (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hbase)
    (fun k l => chartInvGramMatrix (I := I) g α x k l) hinv (metricRicciAt (I := I) g x)
  unfold metricScalarAt
  rw [htrace]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [chartInvGramOnE_def, (extChartAt I α).left_inv hxsrc, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply,
    DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  congr 1
  exact metricRicciAt_apply_eq_ricciTensor (I := I) g x
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem scalar_hasDerivWithinAt_of_ricci_deriv
    {g : ℝ → SmoothRiemannianMetric I M} {x : M} {t : ℝ} {J : Set ℝ}
    (B : DifferentialGeometry.Tensor0SBundle.Tensor0SSpace (I := I) 2 x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (I := I) (g t) x (vec2 v w)) J t)
    (hRic : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivWithinAt (fun r => metricRicciAt (I := I) (g r) x v)
        (- (1 / 2 : ℝ) * B v) J t) :
    HasDerivWithinAt (fun r => metricScalarAt (I := I) (g r) x)
      (2 * normSq0S (I := I) (g t) x 2 (metricRicciAt (I := I) (g t) x) -
        (1 / 2 : ℝ) * metricTracePair0SAt (I := I) (g t) B) J t := by
  have hh := hasDerivWithinAt_metricTracePair0SAt (I := I) (M := M) (g := g)
    ((-2 : ℝ) • metricRicciAt (I := I) (g t) x)
    (fun r => metricRicciAt (I := I) (g r) x) ((-(1 / 2 : ℝ)) • B)
    (by
      intro v w
      simpa only [smul_apply, smul_eq_mul] using hg v w)
    (by
      intro v
      simpa only [smul_apply, smul_eq_mul] using hRic v)
  change HasDerivWithinAt (fun r => metricScalarAt (I := I) (g r) x) _ J t at hh
  convert hh using 1
  rw [_root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left, metricTracePair0SAt_smul]
  change 2 * normSq0S (I := I) (g t) x 2 (metricRicciAt (I := I) (g t) x) -
      1 / 2 * metricTracePair0SAt (I := I) (g t) B =
    - (-2 * normSq0S (I := I) (g t) x 2 (metricRicciAt (I := I) (g t) x)) +
      -(1 / 2) * metricTracePair0SAt (I := I) (g t) B
  ring

end DifferentialGeometry.Geometry.Curvature

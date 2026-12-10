module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldComponents
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.Regularity
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.TensorField.Field
public import DifferentialGeometry.Geometry.TensorField.SlabNormBound
public import DifferentialGeometry.Geometry.Metric.Comparison
public import DifferentialGeometry.Geometry.Metric.Family.MetricDifference
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointGramRegularity
public import DifferentialGeometry.Topology.Compactness.Finite

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold _root_.Topology ContDiff BigOperators

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Coordinates

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [I.Boundaryless]

theorem crossRm1Chart_jointContMDiffWithinAt
    (gL gC gD : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (x₀ : M)
    (hgramL : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gL p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramD : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gD p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 5 → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricNabla0S (I := I) (gD p.1)
          (CovariantDerivative.rm04Section (I := I) (gL p.1)
            (metricCov (I := I) (gC p.1))
            (metricCov_smooth (I := I) (gC p.1))) p.2
          (fun a : Fin 5 =>
            Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  apply DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
    (I := I) gD
    (fun r => CovariantDerivative.rm04Section (I := I) (gL r)
      (metricCov (I := I) (gC r)) (metricCov_smooth (I := I) (gC r)))
    x₀ hgramD
  · intro L r hr
    simpa only [CovariantDerivative.rm04Section_apply] using
      (ChartCurvature.riemann04_chart_jointContMDiffOn (I := I) gL gC x₀ hgramL hgramC L hr)
  · exact ht

theorem crossRm2Chart_jointContMDiffWithinAt
    (gL gC gD : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (x₀ : M)
    (hgramL : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gL p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramD : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gD p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 6 → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricNabla0S (I := I) (gD p.1)
          (metricNabla0S (I := I) (gD p.1)
            (CovariantDerivative.rm04Section (I := I) (gL p.1)
              (metricCov (I := I) (gC p.1))
              (metricCov_smooth (I := I) (gC p.1)))) p.2
          (fun a : Fin 6 =>
            Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  apply DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
    (I := I) gD
    (fun r => metricNabla0S (I := I) (gD r)
      (CovariantDerivative.rm04Section (I := I) (gL r)
        (metricCov (I := I) (gC r)) (metricCov_smooth (I := I) (gC r))))
    x₀ hgramD
  · intro L r hr
    exact crossRm1Chart_jointContMDiffWithinAt (I := I) gL gC gD x₀
      hgramL hgramC hgramD L hr
  · exact ht

end DifferentialGeometry.Geometry.Metric.Family

namespace DifferentialGeometry.Geometry.Metric.Family

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra (metricDiffSq)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [CompactSpace M] [I.Boundaryless]
variable [NeZero (Module.finrank Real E)]

variable {a c : Real}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
theorem metricDiffSq_slabSup (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (hgram₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ B : Real, 0 ≤ B ∧ ∀ t ∈ Icc a c, ∀ x : M,
      metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ B := by
  obtain ⟨B, hB0, hB⟩ := DifferentialGeometry.Topology.exists_abs_bound_on_compact_slab (M := M)
    (fun t x => metricDiffSq (I := I) (g₁ t) (g₂ t) x)
    ((metricDiffSq_jointContMDiffOn (I := I) g₁ g₂ hgram₁ hgram₂).continuousOn)
  exact ⟨B, hB0, fun t ht x => (le_abs_self _).trans (hB t ht x)⟩


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
theorem metricNormSq_slabSup (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (hgram₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ B : Real, 0 ≤ B ∧ ∀ t ∈ Icc a c, ∀ x : M,
      normSq0S (I := I) (g₁ t) x 2 (MetricCompatibility.Tensor.metricTensorField (I := I) (g₂ t) x) ≤ B :=
  DifferentialGeometry.Geometry.exists_normSq_bound_on_slab_of_chart (I := I) g₁ (fun t x => MetricCompatibility.Tensor.metricTensorField (I := I) (g₂ t) x) hgram₁
    (fun x₀ K _ ht => DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.metricChart_jointContMDiffWithinAt (I := I) g₂ x₀ (hgram₂ x₀) K ht)


omit [NeZero (Module.finrank ℝ E)] in
theorem rm04_slabSup (gN gL gC : Real → SmoothRiemannianMetric I M)
    (hgramN : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gN p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramL : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gL p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ B : Real, 0 ≤ B ∧ ∀ t ∈ Icc a c, ∀ x : M,
      normSq0S (I := I) (gN t) x 4
        (CovariantDerivative.riemannCurvature04At (I := I) (gL t) (metricCov (I := I) (gC t))
          (metricCov_smooth (I := I) (gC t)) x) ≤ B :=
  DifferentialGeometry.Geometry.exists_normSq_bound_on_slab_of_chart (I := I) gN
    (fun t x => CovariantDerivative.riemannCurvature04At (I := I) (gL t)
      (metricCov (I := I) (gC t)) (metricCov_smooth (I := I) (gC t)) x) hgramN
    (fun x₀ K _ ht => DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.riemann04_chart_jointContMDiffOn (I := I) gL gC x₀ (hgramL x₀) (hgramC x₀) K ht)


omit [NeZero (Module.finrank ℝ E)] in
theorem ricciNormSq_slabSup (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (hgram₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ B : Real, 0 ≤ B ∧ ∀ t ∈ Icc a c, ∀ x : M,
      normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ B := by
  obtain ⟨B, hB0, hB⟩ := DifferentialGeometry.Geometry.Metric.Family.rm04_slabSup (I := I) g₁ g₁ g₂ hgram₁ hgram₁ hgram₂
  have hpow : (0 : Real) ≤ (Module.finrank Real E : Real) ^ 4 := by positivity
  refine ⟨(Module.finrank Real E : Real) ^ 4 * B, mul_nonneg hpow hB0, fun t ht x => ?_⟩
  exact (ricciSq_le_riemannCurvature04At (I := I) (g₁ t) (g₂ t) x).trans
    (mul_le_mul_of_nonneg_left (hB t ht x) hpow)


omit [NeZero (Module.finrank ℝ E)] in
theorem nablaRic_slabSup (gN gC : Real → SmoothRiemannianMetric I M)
    (hgramN : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gN p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ B : Real, 0 ≤ B ∧ ∀ t ∈ Icc a c, ∀ x : M,
      normSq0S (I := I) (gN t) x 3
        (metricNabla0S (I := I) (gC t)
          (CovariantDerivative.ricciSection (I := I)
            (metricCov (I := I) (gC t)) (metricCov_smooth (I := I) (gC t))) x) ≤ B :=
  DifferentialGeometry.Geometry.exists_normSq_bound_on_slab_of_chart (I := I) gN
    (fun t x =>
      metricNabla0S (I := I) (gC t)
        (CovariantDerivative.ricciSection (I := I)
          (metricCov (I := I) (gC t)) (metricCov_smooth (I := I) (gC t))) x)
    hgramN
    (fun x₀ K _ ht => DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.nablaRic_chart_jointContMDiffOn (I := I) gC x₀ (hgramC x₀) K ht)


omit [NeZero (Module.finrank ℝ E)] in
theorem crossRm1_slabSup
    (gN gL gC gD : Real → SmoothRiemannianMetric I M)
    (hgramN : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gN p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramL : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gL p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramD : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gD p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ B : Real, 0 ≤ B ∧ ∀ t ∈ Icc a c, ∀ x : M,
      normSq0S (I := I) (gN t) x 5
        (metricNabla0S (I := I) (gD t)
          (CovariantDerivative.rm04Section (I := I) (gL t)
            (metricCov (I := I) (gC t))
            (metricCov_smooth (I := I) (gC t))) x) ≤ B :=
  DifferentialGeometry.Geometry.exists_normSq_bound_on_slab_of_chart (I := I) gN
    (fun t =>
      metricNabla0S (I := I) (gD t)
        (CovariantDerivative.rm04Section (I := I) (gL t)
          (metricCov (I := I) (gC t))
          (metricCov_smooth (I := I) (gC t))))
    hgramN
    (fun x₀ K _ ht =>
      DifferentialGeometry.Geometry.Metric.Family.crossRm1Chart_jointContMDiffWithinAt (I := I) gL gC gD x₀
        (hgramL x₀) (hgramC x₀) (hgramD x₀) K ht)


omit [NeZero (Module.finrank ℝ E)] in
theorem crossRm2_slabSup
    (gN gL gC gD : Real → SmoothRiemannianMetric I M)
    (hgramN : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gN p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramL : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gL p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramD : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gD p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ B : Real, 0 ≤ B ∧ ∀ t ∈ Icc a c, ∀ x : M,
      normSq0S (I := I) (gN t) x 6
        (metricNabla0S (I := I) (gD t)
          (metricNabla0S (I := I) (gD t)
            (CovariantDerivative.rm04Section (I := I) (gL t)
              (metricCov (I := I) (gC t))
              (metricCov_smooth (I := I) (gC t)))) x) ≤ B :=
  DifferentialGeometry.Geometry.exists_normSq_bound_on_slab_of_chart (I := I) gN
    (fun t =>
      metricNabla0S (I := I) (gD t)
        (metricNabla0S (I := I) (gD t)
          (CovariantDerivative.rm04Section (I := I) (gL t)
            (metricCov (I := I) (gC t))
            (metricCov_smooth (I := I) (gC t)))))
    hgramN
    (fun x₀ K _ ht =>
      DifferentialGeometry.Geometry.Metric.Family.crossRm2Chart_jointContMDiffWithinAt (I := I) gL gC gD x₀
        (hgramL x₀) (hgramC x₀) (hgramD x₀) K ht)


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
theorem exists_metric_le_mul_on_compact_time (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (hgram₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ Λ : Real, 0 ≤ Λ ∧ ∀ t ∈ Icc a c, ∀ (x : M) (v : TangentSpace I x),
      (g₁ t).inner x v v ≤ Λ * (g₂ t).inner x v v := by
  obtain ⟨B, hB0, hB⟩ := metricNormSq_slabSup (I := I) g₂ g₁ hgram₂ hgram₁
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, fun t ht x v => ?_⟩
  have hvv : (0 : Real) ≤ (g₂ t).inner x v v := by
    rcases eq_or_ne v 0 with hv0 | hv0
    · rw [hv0]; simp
    · exact ((g₂ t).pos x v hv0).le
  refine (DifferentialGeometry.Geometry.inner_le_sqrt_normSq_metricTensor_mul (I := I) (g₁ t) (g₂ t) x v).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB t ht x)) hvv


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
theorem exists_metric_equiv_on_compact_time (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (hgram₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ C : Real, 1 ≤ C ∧ ∀ t ∈ Icc a c, ∀ (x : M) (v : TangentSpace I x),
      C⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ C * (g₁ t).inner x v v := by
  obtain ⟨Λ₁₂, hΛ₁₂0, hΛ₁₂⟩ := exists_metric_le_mul_on_compact_time (I := I) g₁ g₂ hgram₁ hgram₂
  obtain ⟨Λ₂₁, hΛ₂₁0, hΛ₂₁⟩ := exists_metric_le_mul_on_compact_time (I := I) g₂ g₁ hgram₂ hgram₁
  let C : Real := 1 + Λ₁₂ + Λ₂₁
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith
  have hΛ₁₂C : Λ₁₂ ≤ C := by
    dsimp [C]
    linarith
  have hΛ₂₁C : Λ₂₁ ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, fun t ht x v => ?_⟩
  have hv₁ : 0 ≤ (g₁ t).inner x v v := by
    rcases eq_or_ne v 0 with hv | hv
    · rw [hv]
      simp
    · exact ((g₁ t).pos x v hv).le
  have hv₂ : 0 ≤ (g₂ t).inner x v v := by
    rcases eq_or_ne v 0 with hv | hv
    · rw [hv]
      simp
    · exact ((g₂ t).pos x v hv).le
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have h₁₂ : (g₁ t).inner x v v ≤ C * (g₂ t).inner x v v :=
    (hΛ₁₂ t ht x v).trans (mul_le_mul_of_nonneg_right hΛ₁₂C hv₂)
  constructor
  · calc
      C⁻¹ * (g₁ t).inner x v v ≤ C⁻¹ * (C * (g₂ t).inner x v v) :=
        mul_le_mul_of_nonneg_left h₁₂ (inv_nonneg.mpr hCpos.le)
      _ = (g₂ t).inner x v v := by field_simp [hCpos.ne']
  · exact (hΛ₂₁ t ht x v).trans
      (mul_le_mul_of_nonneg_right hΛ₂₁C hv₁)


omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem traceTimeDerivMetric_slabSup (g₁ : Real → SmoothRiemannianMetric I M) {B : Real}
    (htr : ∀ t ∈ Ioo a c, ∀ x : M, traceTimeDerivMetric (I := I) g₁ t x =
      (-2 : Real) * metricTracePair0SAt (I := I) (g₁ t) (metricRicciAt (I := I) (g₁ t) x))
    (hric : ∀ t ∈ Ioo a c, ∀ x : M,
      normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x) ≤ B) :
    ∃ C_V : Real, 0 ≤ C_V ∧ ∀ t ∈ Ioo a c, ∀ x : M,
      (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V := by
  refine ⟨Real.sqrt ((Module.finrank Real E : Real) * B), Real.sqrt_nonneg _,
    fun t ht x => ?_⟩
  set S : Real := metricTracePair0SAt (I := I) (g₁ t) (metricRicciAt (I := I) (g₁ t) x) with hS
  have hsq : S ^ 2 ≤ (Module.finrank Real E : Real) * B := by
    refine (metricTracePair0SAt_sq_le (I := I) (g₁ t) x (metricRicciAt (I := I) (g₁ t) x)).trans ?_
    exact mul_le_mul_of_nonneg_left (hric t ht x) (by positivity)
  have habs : |S| ≤ Real.sqrt ((Module.finrank Real E : Real) * B) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hneg : -S ≤ Real.sqrt ((Module.finrank Real E : Real) * B) :=
    (neg_le_abs S).trans habs
  rw [htr t ht x]
  linarith


end DifferentialGeometry.Geometry.Metric.Family

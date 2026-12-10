module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Analysis.Integration.Measure.NormalizedHausdorffMeasure
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace DifferentialGeometry.Geometry.Metric.Approximation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem dimH_univ_le_finrank_of_riemannian_distance
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) :
    dimH (univ : Set M) ≤ Module.finrank ℝ E := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : IsRiemannianManifold I M := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  have hEnorm : IsMetricNorm (I := I) g := isMetricNorm_of_riemannianBundle g
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hmeasure := normalizedHausdorffMeasure_eq_riemannianVolumeMeasure g hEnorm
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) g
  have hdim (j : ℕ) : dimH (compactCovering M j) ≤ Module.finrank ℝ E := by
    have hne : (normalizedHausdorffMeasure (Module.finrank ℝ E) : Measure M)
        (compactCovering M j) ≠ ⊤ := by
      rw [hmeasure]
      exact (isCompact_compactCovering M j).measure_lt_top.ne
    have hμ : μH[(Module.finrank ℝ E : ℝ)] (compactCovering M j) ≠ ⊤ := by
      intro htop
      apply hne
      simp only [normalizedHausdorffMeasure, smul_apply]
      rw [htop]
      exact ENNReal.mul_top (by exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin _))) _).ne')
    have hd := dimH_le_of_hausdorffMeasure_ne_top (d := (Module.finrank ℝ E : NNReal))
      (s := compactCovering M j) (by simpa only [NNReal.coe_natCast] using hμ)
    simpa only [ENNReal.coe_natCast] using hd
  rw [← iUnion_compactCovering M, dimH_iUnion]
  exact iSup_le hdim

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem dimH_univ_le_finrank_of_sigmaCompact (g : SmoothRiemannianMetric I M) :
    letI := inducedMetricSpace g
    dimH (univ : Set M) ≤ Module.finrank ℝ E := by
  let _ := inducedMetricSpace g
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hRM, hEnorm, hcont⟩ := inducedMetricSpace_riemannian g
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have h := normalizedHausdorffMeasure_eq_riemannianVolumeMeasure g hEnorm
  have _ := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasureOnCompacts
    (I := I) g
  have hK : ∀ k, dimH (compactCovering M k) ≤ Module.finrank ℝ E := by
    intro k
    have hne : (normalizedHausdorffMeasure (Module.finrank ℝ E) : Measure M)
        (compactCovering M k) ≠ ⊤ := by
      rw [h]
      exact (isCompact_compactCovering M k).measure_lt_top.ne
    have hμ : μH[(Module.finrank ℝ E : ℝ)] (compactCovering M k) ≠ ⊤ := by
      intro htop
      apply hne
      simp only [normalizedHausdorffMeasure, smul_apply]
      rw [htop]
      exact ENNReal.mul_top (by exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin _))) _).ne')
    have hd := dimH_le_of_hausdorffMeasure_ne_top (d := (Module.finrank ℝ E : NNReal))
      (s := compactCovering M k) (by simpa only [NNReal.coe_natCast] using hμ)
    simpa only [ENNReal.coe_natCast] using hd
  rw [← iUnion_compactCovering M, dimH_iUnion]
  exact iSup_le hK

end DifferentialGeometry.Geometry.Metric.Approximation

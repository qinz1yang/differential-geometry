module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
public import DifferentialGeometry.Geometry.Curvature.RicciPullback
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [FiniteDimensional ℝ F] in
theorem boundaryless_transContinuousLinearEquiv (e : E ≃L[ℝ] F) :
    (I.transContinuousLinearEquiv e).Boundaryless := by
  refine ⟨?_⟩
  rw [ModelWithCorners.transContinuousLinearEquiv_range, ModelWithCorners.range_eq_univ,
    image_univ, e.surjective.range_eq]

theorem bishopGromov_of_continuousLinearEquiv [ConnectedSpace M] (e : E ≃L[ℝ] F)
    (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hRic : BonnetMyers.RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K)) (p : M) :
    (∀ {s R : ℝ}, 0 < s → s ≤ R → ENNReal.ofReal R ≤ bishopGromovRadius K ⊤ →
      DifferentialGeometry.Geometry.Measure.ballVolume g p R * ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) s) ≤
        ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) R) * DifferentialGeometry.Geometry.Measure.ballVolume g p s) ∧
    (∀ {R : ℝ}, 0 < R → ENNReal.ofReal R ≤ bishopGromovRadius K ⊤ →
      DifferentialGeometry.Geometry.Measure.ballVolume g p R ≤ ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) R)) := by
  let I' : ModelWithCorners ℝ F H := I.transContinuousLinearEquiv e
  let : I'.Boundaryless := boundaryless_transContinuousLinearEquiv e
  let Φ : M ≃ₘ⟮I', I⟯ M := (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm
  let g' : SmoothRiemannianMetric I' M := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ
  have hdist (x y : M) : riemannianEDistOf (I := I') g' x y = riemannianEDistOf (I := I) g x y :=
    riemannianEDistOf_pullbackMetricCross g Φ x y
  have hvol : riemannianVolumeMeasure I' M g' = riemannianVolumeMeasure I M g := by
    rw [Analysis.Integration.Measure.riemannianVolumeMeasure_pullback_cross]
    exact Measure.map_id
  have hball (r : ℝ) : DifferentialGeometry.Geometry.Measure.ballVolume g' p r = DifferentialGeometry.Geometry.Measure.ballVolume g p r := by
    simp only [DifferentialGeometry.Geometry.Measure.ballVolume, riemannianBallOf, hdist, hvol]
  have hfin : Module.finrank ℝ F = Module.finrank ℝ E := e.finrank_eq.symm
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hfin]; exact NeZero.ne _⟩
  have hRic' : BonnetMyers.RicciBoundedBelow g' (((Module.finrank ℝ F - 1 : ℕ) : ℝ) * K) := by
    intro x v
    rw [ricciTensor_pullbackMetricCross, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hfin]
    exact hRic (Φ x) _
  let : EMetricSpace M := inducedEMetricSpace g'
  let : RiemannianBundle (fun x : M => TangentSpace I' x) := ⟨g'.toRiemannianMetric⟩
  let : IsRiemannianManifold I' M := inferInstance
  let : IsContinuousRiemannianBundle F (fun x : M => TangentSpace I' x) :=
    Bundle.instIsContinuousRiemannianBundle (g'.toContinuousRiemannianMetric)
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I') (M := M) g' := isMetricNorm_of_smoothRiemannianMetric g'
  let : CompleteSpace M := by let := inducedEMetricSpace g'; exact complete_of_compact
  let R₀ : Set.Ioi (0 : ℝ≥0∞) := ⟨⊤, ENNReal.zero_lt_top⟩
  have hRicOn := BonnetMyers.ricciBoundedBelowOn_of_global
    (s := {y : M | riemannianEDist I' p y < R₀.1}) hRic'
  refine ⟨fun {s R} hs hsR hR => ?_, fun {R} hRpos hR => ?_⟩
  · have h := localBishopGromov_cross g' hEnorm p K R₀ hRicOn hs hsR hR
    rw [← collapseBallVolume_eq_comparison g' hEnorm, ← collapseBallVolume_eq_comparison g' hEnorm,
      hball, hball, hfin] at h
    exact h
  · have h := localBishopGromov_absolute_upper g' hEnorm p K R₀ hRicOn hRpos hR
    rw [← collapseBallVolume_eq_comparison g' hEnorm, hball, hfin] at h
    exact h

end DifferentialGeometry.Geometry.Comparison.Volume

module

public import DifferentialGeometry.Geometry.Metric.Pullback.CrossBall
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossVolumeNaturality
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Volume

open MeasureTheory Set _root_.Bundle _root_.Manifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance pullbackBallVolumeMeasurableM : MeasurableSpace M := borel M
private local instance pullbackBallVolumeBorelM : BorelSpace M := ⟨rfl⟩
private local instance pullbackBallVolumeMeasurableN : MeasurableSpace N := borel N
private local instance pullbackBallVolumeBorelN : BorelSpace N := ⟨rfl⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem riemannianBallOf_volume_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (x : M) (r : ℝ) :
    riemannianVolumeMeasure (I := I) (M := M)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi)
        (riemannianBallOf (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r) =
      riemannianVolumeMeasure (I := J) (M := N) g
        (riemannianBallOf (I := J) g (Phi x) r) := by
  have hPhi : MeasurableEmbedding (Phi : M → N) :=
    Phi.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hvolume :=
    (Metric.Pullback.volumeMeasurePreserving_pullbackMetricCross
      g Phi).measure_preimage_emb hPhi
      (riemannianBallOf (I := J) g (Phi x) r)
  rw [DifferentialGeometry.Geometry.Metric.preimage_riemannianBallOf_pullbackMetricCross] at hvolume
  exact hvolume


end DifferentialGeometry.Geometry.Comparison.Volume

end

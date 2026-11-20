module

public import DifferentialGeometry.Geometry.Neck.NormalizedDatum.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
public import DifferentialGeometry.Geometry.Metric.PullbackScaling

@[expose] public section

noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum

abbrev Model := (𝓡 2).prod 𝓘(ℝ)
variable {E F H H' M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace V] [ChartedSpace H' V] [IsManifold J ∞ V] [T2Space V]
  {g : SmoothRiemannianMetric I M} {δ : ℝ} {k : ℕ} {x₀ : M}

theorem pullback_normalized_metric
    (d : normalizedDatum g x₀ δ k)
    (f : V → M) (hf : IsLocalDiffeomorph J I ∞ f)
    (Phi : bufferedCylinder δ → V) (hPhi : IsLocalDiffeomorph Model J ∞ Phi)
    (hmap : f ∘ Phi = d.map) :
    localPullMetric (scaleMetric (metricScalarAt g x₀) d.scalar_pos (localPullMetric g f hf)) Phi hPhi = d.normalizedMetric := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ E := by
    rw [show Module.finrank ℝ E = 3 from Fact.out]
    simp
  have hd : IsLocalDiffeomorph Model I ∞ d.map :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      d.map d.smooth d.immersion hdim
  have hd' : IsLocalDiffeomorph Model I ∞ (f ∘ Phi) := by
    rw [hmap]
    exact hd
  rw [localPullMetric_scaleMetric, localPullMetric_comp g f Phi hf hPhi hd']
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner, localPullMetric_inner, normalizedDatum.normalizedMetric_inner, hmap]

end DifferentialGeometry.Geometry.Neck.normalizedDatum

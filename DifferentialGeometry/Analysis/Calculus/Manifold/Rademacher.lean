module

public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import DifferentialGeometry.Geometry.Measure.ManifoldRademacher

@[expose] public section

noncomputable section

open Filter Set Manifold MeasureTheory
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Calculus
namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem locallyLipschitzOn_slice
    {P X F : Type*} [PseudoEMetricSpace P] [PseudoEMetricSpace X] [PseudoEMetricSpace F]
    {S : Set P} {T : Set X} {f : P × X → F}
    (hf : LocallyLipschitzOn (S ×ˢ T) f) {t : P} (ht : t ∈ S) :
    LocallyLipschitzOn T (fun x => f (t, x)) := by
  intro x hx
  obtain ⟨K, V, hV, hK⟩ := hf (show (t, x) ∈ S ×ˢ T from ⟨ht, hx⟩)
  have hpair : Tendsto (fun y : X => (t, y)) (𝓝[T] x) (𝓝[S ×ˢ T] (t, x)) := by
    apply (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
    exact fun _ hy => ⟨ht, hy⟩
  refine ⟨K, (fun y : X => (t, y)) ⁻¹' V, hpair hV, ?_⟩
  intro y hy z hz
  simpa only [Prod.edist_eq, edist_self, zero_max] using hK hy hz

theorem ae_mdifferentiableAt_slice_of_chart_locallyLipschitzOn
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {P : Type*} [PseudoEMetricSpace P]
    (g : P → SmoothRiemannianMetric I M) {S : Set P} {ψ : P × M → ℝ}
    (hψ : ∀ alpha : M, LocallyLipschitzOn (S ×ˢ (extChartAt I alpha).target)
      (fun z : P × E => ψ (z.1, (extChartAt I alpha).symm z.2)))
    {t : P} (ht : t ∈ S) :
    ∀ᵐ x ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) (g t),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => ψ (t, x)) x := by
  apply ae_iff.mpr
  apply DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_nondiff_null
  intro alpha
  exact locallyLipschitzOn_slice (hψ alpha) ht

end Manifold
end Calculus
end Analysis
end DifferentialGeometry

end

module

public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGramExtensionality

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem eq_of_continuousOn_chartGram_of_eqOn_Ico
    (g₁ g₂ : Real → SmoothRiemannianMetric I M) {a b c d : Real}
    (hd : d ∈ Ioo a b) (hcd : c < d)
    (hcont₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcont₂ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (heq : ∀ t ∈ Ico c d, g₁ t = g₂ t) :
    g₁ d = g₂ d := by
  apply eq_of_chartGramMatrix_eq
  intro x i j
  let f₁ : Real → Real := fun t =>
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ t) x x i j
  let f₂ : Real → Real := fun t =>
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ t) x x i j
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hf₁ : ContinuousOn f₁ (Ico a b) :=
    (hcont₁ x i j).comp' (f := fun y : ℝ => (y, x)) (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy, hx⟩)
  have hf₂ : ContinuousOn f₂ (Ico a b) :=
    (hcont₂ x i j).comp' (f := fun y : ℝ => (y, x)) (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy, hx⟩)
  have hdmem : d ∈ Ico a b := ⟨hd.1.le, hd.2⟩
  have hdnhds : Ico a b ∈ 𝓝 d := Ico_mem_nhds hd.1 hd.2
  have hf₁d : ContinuousAt f₁ d := (hf₁ d hdmem).continuousAt hdnhds
  have hf₂d : ContinuousAt f₂ d := (hf₂ d hdmem).continuousAt hdnhds
  have hclos : d ∈ closure (Ico c d) := by
    rw [closure_Ico (ne_of_lt hcd)]
    exact ⟨hcd.le, le_rfl⟩
  have hcluster : (𝓝[Ico c d] d).NeBot := by
    rw [mem_closure_iff_clusterPt] at hclos
    exact hclos
  have hlim₁ : Tendsto f₁ (𝓝[Ico c d] d) (𝓝 (f₁ d)) :=
    hf₁d.tendsto.mono_left inf_le_left
  have hlim₂ : Tendsto f₂ (𝓝[Ico c d] d) (𝓝 (f₂ d)) :=
    hf₂d.tendsto.mono_left inf_le_left
  have heqGram : EqOn f₁ f₂ (Ico c d) := by
    intro t ht
    simp only [f₁, f₂]
    rw [heq t ht]
  have hlim₁' : Tendsto f₁ (𝓝[Ico c d] d) (𝓝 (f₂ d)) :=
    hlim₂.congr' (heqGram.eventuallyEq_of_mem self_mem_nhdsWithin).symm
  exact tendsto_nhds_unique hlim₁ hlim₁'

end DifferentialGeometry.Geometry.Metric

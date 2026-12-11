module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_clipped_path_of_edist_lt (g : SmoothRiemannianMetric I M) {x y : M}
    {r : ℝ≥0∞} (h : riemannianEDistOf g x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧
      (∀ s, γ s = γ (projIcc 0 1 zero_le_one s)) ∧
      metricPathELength g γ 0 1 < r := by
  obtain ⟨β, hβ0, hβ1, hβ, hlen⟩ := exists_lt_of_edistOf_lt g h
  let γ := β ∘ Real.smoothTransition
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := by
    rw [← contMDiffOn_univ]
    apply hβ.comp
    · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      fun_prop
    · intro s _
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨γ, by simpa [γ] using hβ0, by simpa [γ] using hβ1, hγ, ?_, ?_⟩
  · intro s
    simp only [γ, Function.comp_apply, Real.smoothTransition.projIcc]
  · have heq : metricPathELength g γ 0 1 = metricPathELength g β 0 1 := by
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      change pathELength I (β ∘ Real.smoothTransition) 0 1 = pathELength I β 0 1
      rw [pathELength_comp_of_monotoneOn zero_le_one
        (Real.smoothTransition.monotone.monotoneOn _)]
      · simp only [Real.smoothTransition.zero, Real.smoothTransition.one]
      · exact (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).contDiffOn.differentiableOn
          (by norm_num)
      · simpa only [Real.smoothTransition.zero, Real.smoothTransition.one] using
          hβ.mdifferentiableOn (by norm_num)
    exact heq.trans_lt hlen

end DifferentialGeometry

module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FirstVariation

public section

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompleteSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

private theorem inner_nonpos_of_minimizingDirection_of_nearest
    {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} {x y : M} (hnearest : ∀ z ∈ S, dist x y ≤ dist z y)
    (hxy : x ∉ ({y} : Set M))
    {u : TangentSpace I x} (hu : u ∈ g.finiteMinimizingDirectionsTo {y} x)
    {c : ℝ → M} {v : TangentSpace I x} (hc0 : c 0 = x)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hcS : ∀ᶠ s in 𝓝 0, c s ∈ S) :
    g.inner x u v ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hev := g.eventually_infDist_sub_le_finite_of_eq hr hnorm (S := {y})
    isClosed_singleton (singleton_nonempty y) hc0 hc hxy hu (c := -(g.inner x u v) / 2)
    (by linarith)
  obtain ⟨t, ht, htS⟩ := ((hev.and self_mem_nhdsWithin).and
    (hcS.filter_mono nhdsWithin_le_nhds)).exists
  rw [infDist_singleton, infDist_singleton] at ht
  have hge : dist x y ≤ dist (c t) y := hnearest (c t) htS
  nlinarith [ht.2]

theorem inner_eq_zero_of_minimizingDirection_of_nearest
    {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} {x y : M} (hxy : x ≠ y)
    (hnearest : ∀ z ∈ S, dist x y ≤ dist z y)
    {u : TangentSpace I x} (hu : u ∈ g.finiteMinimizingDirectionsTo {y} x)
    {c : ℝ → M} {v : TangentSpace I x} (hc0 : c 0 = x)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hcS : ∀ᶠ s in 𝓝 0, c s ∈ S) :
    g.inner x u v = 0 := by
  have hxy' : x ∉ ({y} : Set M) := by
    simp only [mem_singleton_iff]
    exact hxy
  have h1 : g.inner x u v ≤ 0 :=
    inner_nonpos_of_minimizingDirection_of_nearest g hr hnorm hnearest hxy' hu hc0 hc hcS
  have h2 : g.inner x u (-v) ≤ 0 := by
    refine inner_nonpos_of_minimizingDirection_of_nearest g hr hnorm hnearest hxy' hu
      (c := fun s => c (-s)) (by simpa using hc0) ?_ ?_
    · exact Bundle.ContMDiffRiemannianMetric.hasMFDerivAt_comp_neg hc
    · have hneg : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).neg
      exact hneg.eventually hcS
  rw [map_neg] at h2
  linarith

end DifferentialGeometry.Geometry.Metric

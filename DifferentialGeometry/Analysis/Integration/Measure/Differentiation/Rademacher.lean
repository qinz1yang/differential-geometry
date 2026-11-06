module

public import Mathlib.Analysis.Calculus.Rademacher
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.NullSets
public import DifferentialGeometry.Analysis.Calculus.Rademacher

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry
namespace Integral
namespace Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem local_diff_ae
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {f : E → F} {s : Set E} (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂(modelHaar (E := E)),
      x ∈ s → DifferentiableWithinAt ℝ f s x :=
  LocallyLipschitzOn.ae_differentiableWithinAt_of_mem hf

theorem chart_nondiff_null
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x₀ : M) (C : ℝ≥0)
    (hf : LipschitzOnWith C (f ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀).target) :
    riemannianVolumeMeasure (I := I) (M := M) g
      ((chartAt H x₀).source ∩
        {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x}) = 0 := by
  let N : Set E := {y : E | ¬ DifferentiableWithinAt ℝ
    (f ∘ (extChartAt I x₀).symm) (Set.range I) y}
  have hN : modelHaar (E := E) (N ∩ (extChartAt I x₀).target) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hf.ae_differentiableWithinAt_of_mem] with y hy
    intro hyN
    exact hyN.1 ((hy hyN.2).congr_nhds
      (nhdsWithin_extChartAt_target_eq_of_mem hyN.2))
  have hpull := chart_model_null (I := I) (M := M) g x₀ hN
  have hset :
      (chartAt H x₀).source ∩
          {x : M | (extChartAt I x₀) x ∈ N} =
        (chartAt H x₀).source ∩
          {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, N]
    refine and_congr_right_iff.mpr fun hx ↦ ?_
    rw [mdifferentiableAt_iff_source_of_mem_source hx,
      mdifferentiableWithinAt_iff_differentiableWithinAt]
  rwa [hset] at hpull

theorem chart_local_null
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x₀ : M)
    (hf : LocallyLipschitzOn (extChartAt I x₀).target
      (f ∘ (extChartAt I x₀).symm)) :
    riemannianVolumeMeasure (I := I) (M := M) g
      ((chartAt H x₀).source ∩
        {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x}) = 0 := by
  let N : Set E := {y : E | ¬ DifferentiableWithinAt ℝ
    (f ∘ (extChartAt I x₀).symm) (Set.range I) y}
  have hN : modelHaar (E := E) (N ∩ (extChartAt I x₀).target) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [local_diff_ae hf] with y hy
    intro hyN
    exact hyN.1 ((hy hyN.2).congr_nhds
      (nhdsWithin_extChartAt_target_eq_of_mem hyN.2))
  have hpull := chart_model_null (I := I) (M := M) g x₀ hN
  have hset :
      (chartAt H x₀).source ∩
          {x : M | (extChartAt I x₀) x ∈ N} =
        (chartAt H x₀).source ∩
          {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, N]
    refine and_congr_right_iff.mpr fun hx ↦ ?_
    rw [mdifferentiableAt_iff_source_of_mem_source hx,
      mdifferentiableWithinAt_iff_differentiableWithinAt]
  rwa [hset] at hpull

theorem nondiff_null
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ∀ x₀ : M, LocallyLipschitzOn (extChartAt I x₀).target
      (f ∘ (extChartAt I x₀).symm)) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} = 0 := by
  classical
  obtain ⟨s, hs⟩ := finite_chart_cover (H := H) (M := M)
  let A : Set M := {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x}
  change riemannianVolumeMeasure (I := I) (M := M) g A = 0
  have hzero : riemannianVolumeMeasure (I := I) (M := M) g
      (⋃ x ∈ (s : Set M), (A ∩ (chartAt H x).source)) = 0 := by
    rw [measure_biUnion_null_iff
      (s := fun x : M => A ∩ (chartAt H x).source)
      (I := (s : Set M)) s.finite_toSet.countable]
    intro x _
    rw [Set.inter_comm]
    exact chart_local_null (I := I) (M := M) g f x (hf x)
  refine measure_mono_null ?_ hzero
  intro x hx
  have hxu : x ∈ ⋃ y ∈ s, (chartAt H y).source := by
    simpa only [hs] using (Set.mem_univ x)
  rcases Set.mem_iUnion.mp hxu with ⟨y, hy⟩
  rcases Set.mem_iUnion.mp hy with ⟨hys, hyx⟩
  exact Set.mem_iUnion.mpr
    ⟨y, Set.mem_iUnion.mpr ⟨hys, ⟨hx, hyx⟩⟩⟩

end Measure
end Integral
end DifferentialGeometry

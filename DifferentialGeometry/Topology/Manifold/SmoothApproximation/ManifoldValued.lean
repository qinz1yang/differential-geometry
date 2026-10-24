import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteComposition
import DifferentialGeometry.Topology.Manifold.SmoothApproximation.EuclideanValued
import DifferentialGeometry.Topology.Manifold.SmoothApproximation.NoncompactTarget

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold.SmoothApproximation

open DifferentialGeometry.CheegerGromovCompactness

private theorem eventually_mem_of_tendstoUniformly {α X : Type*} [PseudoMetricSpace X]
    {fs : ℕ → α → X} {f : α → X} (hu : TendstoUniformly fs f atTop) {C V : Set X}
    (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∀ᶠ j in atTop, ∀ x, f x ∈ C → fs j x ∈ V := by
  obtain ⟨δ, hδ, hsub⟩ := hC.exists_thickening_subset_open hV hCV
  filter_upwards [Metric.tendstoUniformly_iff.mp hu δ hδ] with j hj x hx
  exact hsub (Metric.mem_thickening_iff.mpr ⟨f x, hx, by rw [dist_comm]; exact hj x⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  [T2Space A] [CompactSpace A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]

theorem exists_smooth_seq_chart_tendsto [T2Space B] [CompactSpace B]
    (k : ℕ) {h : A → B} (hh : ContMDiff I J k h) :
    ∃ hs : ℕ → A → B, (∀ j, ContMDiff I J ∞ (hs j)) ∧
      ∀ (p : A) (q : B) (K : Set E), IsCompact K → K ⊆ (extChartAt I p).target →
        MapsTo (fun y => h ((extChartAt I p).symm y)) K (extChartAt J q).source →
        (∀ᶠ j in atTop, MapsTo (fun y => hs j ((extChartAt I p).symm y)) K
            (extChartAt J q).source) ∧
          MapCPConvergenceOn K k (fun j y => extChartAt J q (hs j ((extChartAt I p).symm y)))
            (fun y => extChartAt J q (h ((extChartAt I p).symm y))) := by
  exact exists_smooth_seq_chart_tendsto_noncompact k hh

end DifferentialGeometry.Topology.Manifold.SmoothApproximation

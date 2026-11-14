module

public import DifferentialGeometry.Topology.PiecewiseLinear.FreeFaceArc

@[expose] public section

open Set Topology
open scoped Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology

theorem exists_preconnected_local_interior_of_injOn_stdSimplex {n : ℕ} {F : Type*}
    [NormedAddCommGroup F]
    {g : (Fin (n + 2) → ℝ) → F}
    (hg : ContinuousOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))))
    (hgi : InjOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))))
    {y : F} (hy : y ∈ g '' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)))
    {O : Set F} (hO : O ∈ 𝓝 y) :
    ∃ L : Set F, L ⊆ O ∧ L ⊆ g '' Analysis.Convex.openSimplex (stdVertices n) ∧ IsPreconnected L ∧
      y ∈ closure L ∧ ∃ O' ∈ 𝓝 y, O' ∩ g '' Analysis.Convex.openSimplex (stdVertices n) ⊆ L := by
  obtain ⟨β, hβ, rfl⟩ := hy
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp ((hg β hβ).preimage_mem_nhdsWithin hO)
  obtain ⟨T, hT, hTeq⟩ := exists_isOpen_inter_image_eq_of_isCompact
    (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin (n + 2))) hg hgi
    (Metric.isOpen_ball (x := β) (ε := r))
  have hsubΔ : Metric.ball β r ∩ Analysis.Convex.openSimplex (stdVertices n) ⊆
      Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
    inter_subset_right.trans openSimplex_stdVertices_subset_stdSimplex
  refine ⟨g '' (Metric.ball β r ∩ Analysis.Convex.openSimplex (stdVertices n)), ?_, image_mono inter_subset_right,
    ?_, ?_, T, hT.mem_nhds ?_, ?_⟩
  · rintro _ ⟨z, ⟨hzr, hzo⟩, rfl⟩
    exact hball ⟨hzr, openSimplex_stdVertices_subset_stdSimplex hzo⟩
  · exact ((convex_ball β r).inter (convex_openSimplex _)).isPreconnected.image g
      (hg.mono hsubΔ)
  · have hβcl : β ∈ closure (Metric.ball β r ∩ Analysis.Convex.openSimplex (stdVertices n)) :=
      Metric.isOpen_ball.inter_closure
        ⟨Metric.mem_ball_self hr, stdSimplex_subset_closure_openSimplex n hβ⟩
    have hsub : closure (Metric.ball β r ∩ Analysis.Convex.openSimplex (stdVertices n)) ⊆
        Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
      closure_minimal hsubΔ (Convexity.StdSimplex.isCompact_coordinateSet ℝ _).isClosed
    exact (hg.mono hsub).image_closure ⟨β, hβcl, rfl⟩
  · have hmem : g β ∈ g '' (Metric.ball β r ∩
        Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) :=
      ⟨β, ⟨Metric.mem_ball_self hr, hβ⟩, rfl⟩
    rw [← hTeq] at hmem
    exact hmem.1
  · rintro _ ⟨hyT, z, hzo, rfl⟩
    have hzΔ : z ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
      openSimplex_stdVertices_subset_stdSimplex hzo
    have hmem : g z ∈ T ∩ g '' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
      ⟨hyT, z, hzΔ, rfl⟩
    rw [hTeq] at hmem
    obtain ⟨w, ⟨hwr, hwΔ⟩, hwz⟩ := hmem
    have hwz' : w = z := hgi hwΔ hzΔ hwz
    rw [hwz'] at hwr
    exact ⟨z, ⟨hwr, hzo⟩, rfl⟩

end DifferentialGeometry.Topology

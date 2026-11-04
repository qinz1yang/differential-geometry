module

public import DifferentialGeometry.Topology.Manifold.InteriorBoundary
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Manifold ContDiff Topology

namespace ModelWithCorners

private theorem connected_of_dense_local_inter {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {U : Set X} (hU : Dense U) (hne : U.Nonempty)
    (hloc : ∀ p : X, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ IsPreconnected (V ∩ U)) :
    IsConnected U := by
  obtain ⟨x, hx⟩ := hne
  let C := connectedComponentIn U x
  have hCU : C ⊆ U := connectedComponentIn_subset U x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCo : IsOpen (closure C) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨V, hVo, hyV, hVU⟩ := hloc y
    obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hy V hVo hyV
    have hVC : V ∩ U ⊆ C := by
      have hz : V ∩ U ⊆ connectedComponentIn U z :=
        hVU.subset_connectedComponentIn ⟨hzV, hCU hzC⟩ inter_subset_right
      rwa [← connectedComponentIn_eq hzC] at hz
    exact mem_of_superset (hVo.mem_nhds hyV)
      ((hU.open_subset_closure_inter hVo).trans (closure_mono hVC))
  have hCall : closure C = univ :=
    (show IsClopen (closure C) from ⟨isClosed_closure, hCo⟩).eq_univ
      ⟨x, subset_closure hxC⟩
  have hclosed : IsClosed ((Subtype.val : U → X) ⁻¹' C) := by
    simp only [C, connectedComponentIn_eq_image hx,
      Set.preimage_image_eq _ Subtype.val_injective]
    exact isClosed_connectedComponent
  have hUC : U ⊆ C := by
    have hh := isClosed_preimage_val.mp hclosed
    simpa only [inter_eq_right.mpr hCU, hCall, inter_univ] using hh
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [← subset_antisymm hCU hUC]
  exact isPreconnected_connectedComponentIn

private theorem chart_inverse_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (p : M) {v : E} (hv : v ∈ interior (extChartAt I p).target) :
    (extChartAt I p).symm v ∈ I.interior M := by
  have hvt : v ∈ (extChartAt I p).target := interior_subset hv
  have hy : (extChartAt I p).symm v ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using (extChartAt I p).map_target hvt
  apply (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H p) hy).mpr
  change (extChartAt I p) ((extChartAt I p).symm v) ∈ interior (extChartAt I p).target
  simpa only [(extChartAt I p).right_inv hvt] using hv

private theorem locally_preconnected_inter_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (p : M) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ IsPreconnected (V ∩ I.interior M) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (extChartAt_target_union_compl_range_mem_nhds_of_mem (mem_extChartAt_target (I := I) p))
  have hsub : Metric.ball (extChartAt I p p) r ∩ range I ⊆ (extChartAt I p).target := by
    intro v hv
    rcases hball hv.1 with h | h
    · exact h
    · exact False.elim (h hv.2)
  let V : Set M := (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' Metric.ball (extChartAt I p p) r
  have hVo : IsOpen V := (chartAt H p).isOpen_extend_preimage' Metric.isOpen_ball
  have hpV : p ∈ V := ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩
  refine ⟨V, hVo, hpV, ?_⟩
  have he : V ∩ I.interior M =
      (extChartAt I p).symm '' (Metric.ball (extChartAt I p p) r ∩ interior (range I)) := by
    ext y
    constructor
    · rintro ⟨⟨hyS, hyB⟩, hyI⟩
      have hyChart : extChartAt I p y ∈ interior (extChartAt I p).target := by
        apply (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
          (chart_mem_atlas H p) ?_).mp hyI
        simpa only [extChartAt_source] using hyS
      refine ⟨extChartAt I p y, ⟨hyB, ?_⟩, (extChartAt I p).left_inv hyS⟩
      exact interior_mono (extChartAt_target_subset_range p) hyChart
    · rintro ⟨v, hv, rfl⟩
      have hvt := hsub ⟨hv.1, interior_subset hv.2⟩
      have hvi : v ∈ interior (extChartAt I p).target :=
        (extChartAt_target_eventuallyEqSet_of_mem hvt).symm.mem_interior hv.2
      refine ⟨⟨(extChartAt I p).map_target hvt, ?_⟩, chart_inverse_interior I p hvi⟩
      simpa only [mem_preimage, (extChartAt I p).right_inv hvt] using hv.1
  rw [he]
  apply ((convex_ball (extChartAt I p p) r).inter I.convex_range.interior).isPreconnected.image
  exact (continuousOn_extChartAt_symm p).mono (fun _ hv => hsub ⟨hv.1, interior_subset hv.2⟩)

private theorem interior_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] : (I.interior M).Nonempty :=
  (dense_interior I).nonempty

theorem isConnected_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] : IsConnected (I.interior M) :=
  connected_of_dense_local_inter (dense_interior I) (interior_nonempty I)
    (locally_preconnected_inter_interior I)

end ModelWithCorners

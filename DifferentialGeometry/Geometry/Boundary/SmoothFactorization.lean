module

public import DifferentialGeometry.Geometry.Boundary.LevelComponents
public import DifferentialGeometry.Topology.Manifold.Boundary.SmoothMap

public section

noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Boundary.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {J : ModelWithCorners ℝ F G}

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffWithinAt_boundaryInclusion_comp_iff
    {f : N → BoundaryManifold I M} {s : Set N} {x : N} :
    ContMDiffWithinAt J I ∞ (boundaryInclusion I M ∘ f) s x ↔
      ContMDiffWithinAt J hI.boundaryI ∞ f s x := by
  constructor
  · intro hf
    have hc : ContinuousWithinAt f s x := tendsto_subtype_rng.mpr hf.continuousWithinAt
    have hd := (contMDiffWithinAt_iff_target.mp hf).2
    have hp : ContMDiffWithinAt J 𝓘(ℝ, hI.boundaryE) ∞
        (hI.projE ∘ (extChartAt I (f x).1 ∘ (boundaryInclusion I M ∘ f))) s x :=
      hI.projE_contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hd
    apply contMDiffWithinAt_iff_target.mpr
    refine ⟨hc, hp.congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin
        ((chartAt H (f x).1).open_source.mem_nhds (mem_chart_source H (f x).1))] with y hy
      exact Manifold.Boundary.extChartAt_boundary_eq_proj (f x) (f y) hy
    · exact Manifold.Boundary.extChartAt_boundary_eq_proj (f x) (f x) (mem_chart_source H (f x).1)
  · intro hf
    exact DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusion_contMDiff.contMDiffAt.comp_contMDiffWithinAt x hf

theorem contMDiff_boundaryInclusion_comp_iff {f : N → BoundaryManifold I M} :
    ContMDiff J I ∞ (boundaryInclusion I M ∘ f) ↔ ContMDiff J hI.boundaryI ∞ f := by
  simp only [ContMDiff, ContMDiffAt, contMDiffWithinAt_boundaryInclusion_comp_iff]

theorem contMDiffWithinAt_boundaryLevelInclusion_comp_iff
    (u : M → ℝ) (a b : ℝ) (hab : a ≠ b) (hu : Continuous u)
    (hboundary : ∀ x, I.IsBoundaryPoint x → u x = a ∨ u x = b)
    {f : N → boundaryLevel u a b hab hu hboundary} {s : Set N} {x : N} :
    ContMDiffWithinAt J I ∞ (fun y ↦ (f y).1.1) s x ↔
      ContMDiffWithinAt J hI.boundaryI ∞ f s x := by
  change ContMDiffWithinAt J I ∞ (boundaryInclusion I M ∘ (Subtype.val ∘ f)) s x ↔ _
  rw [contMDiffWithinAt_boundaryInclusion_comp_iff, ContMDiffWithinAt.subtypeVal_comp_iff]

theorem contMDiff_boundaryLevelInclusion_comp_iff
    (u : M → ℝ) (a b : ℝ) (hab : a ≠ b) (hu : Continuous u)
    (hboundary : ∀ x, I.IsBoundaryPoint x → u x = a ∨ u x = b)
    {f : N → boundaryLevel u a b hab hu hboundary} :
    ContMDiff J I ∞ (fun y ↦ (f y).1.1) ↔ ContMDiff J hI.boundaryI ∞ f := by
  simp only [ContMDiff, ContMDiffAt, contMDiffWithinAt_boundaryLevelInclusion_comp_iff]

end DifferentialGeometry.Geometry.Boundary

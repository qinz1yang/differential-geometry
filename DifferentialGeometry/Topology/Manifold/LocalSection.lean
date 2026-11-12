module

public import DifferentialGeometry.Analysis.Calculus.ImplicitFunction
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E F HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

theorem exists_continuousOn_section_of_surjective_mvfderiv {f : M → F} {p : M}
    (hp : I.IsInteriorPoint p) (hf : ContMDiffAt I 𝓘(ℝ, F) 1 f p)
    (hs : Surjective (mvfderiv I f p)) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V : Set F, IsOpen V ∧ f p ∈ V ∧ ∃ s : F → M, ContinuousOn s V ∧
      ∀ y ∈ V, s y ∈ N ∧ f (s y) = y := by
  have hrange : range I ∈ 𝓝 (extChartAt I p p) := range_mem_nhds_isInteriorPoint hp
  have htarget : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
    mem_of_superset (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp hp)) interior_subset
  have hgc : ContDiffAt ℝ 1 (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p) := by
    have h := (contMDiffAt_iff.mp hf).2
    exact h.contDiffAt hrange
  have hmd : MDifferentiableAt I 𝓘(ℝ, F) f p := hf.mdifferentiableAt one_ne_zero
  have hsg : Surjective (fderiv ℝ (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) := by
    have h := hs
    rw [hmd.mvfderiv, fderivWithin_of_mem_nhds hrange] at h
    exact h
  have hN' : (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' N ∈ 𝓝 (extChartAt I p p) := by
    refine inter_mem htarget ?_
    refine (continuousAt_extChartAt_symm p).preimage_mem_nhds ?_
    rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
    exact hN
  obtain ⟨V, hV, hVp, s, hsc, hspec⟩ :=
    DifferentialGeometry.Analysis.exists_continuousOn_section_of_surjective_fderiv hgc hsg hN'
  have hfp : f ((extChartAt I p).symm (extChartAt I p p)) = f p := by
    rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
  refine ⟨V, hV, hfp ▸ hVp, fun y => (extChartAt I p).symm (s y), ?_, fun y hy => ?_⟩
  · exact (continuousOn_extChartAt_symm p).comp hsc fun y hy => (hspec y hy).1.1
  · exact ⟨(hspec y hy).1.2, (hspec y hy).2⟩

end DifferentialGeometry.Topology.Manifold

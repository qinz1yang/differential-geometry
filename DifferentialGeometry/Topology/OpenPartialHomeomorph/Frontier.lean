module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] [T2Space M]

theorem OpenPartialHomeomorph.frontier_image_eq_image_frontier
    (j : _root_.OpenPartialHomeomorph N M) {D : Set N}
    (hD : IsCompact D) (hDs : D ⊆ j.source) :
    frontier (j '' D) = j '' (frontier D ∩ j.source) := by
  have hDimg : IsClosed (j '' D) :=
    (hD.image_of_continuousOn (j.continuousOn.mono hDs)).isClosed
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hDimg.frontier_subset hy
    refine ⟨x, ⟨⟨subset_closure hx, ?_⟩, hDs hx⟩, rfl⟩
    intro hxint
    have hopen : IsOpen (j '' interior D) :=
      j.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hDs)
    exact hy.2 (interior_maximal (image_mono interior_subset) hopen ⟨x, hxint, rfl⟩)
  · rintro y ⟨x, ⟨⟨hxcl, hxint⟩, hxsrc⟩, rfl⟩
    refine ⟨(j.continuousOn.continuousAt (j.open_source.mem_nhds hxsrc)).continuousWithinAt.mem_closure_image hxcl, ?_⟩
    intro hmem
    have hmem' : j x ∈ j '' interior D := by
      rw [j.image_interior_of_subset_source hDs]
      exact hmem
    obtain ⟨z, hz, hzx⟩ := hmem'
    have hzsrc : z ∈ j.source := hDs (interior_subset hz)
    have hzx' : z = x := j.injOn hzsrc hxsrc hzx
    exact hxint (hzx' ▸ hz)

theorem tendsto_dist_at_frontier_of_openPartialHomeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : _root_.OpenPartialHomeomorph E E) {c : E} {R : ℝ} (_hR : 0 < R)
    (htarget : e.target = Metric.ball c R) {p : E}
    (hp : p ∈ frontier e.source) :
    Tendsto (fun z => dist (e z) c) (𝓝[e.source] p) (𝓝 R) := by
  have hps : p ∉ e.source := by
    rw [e.open_source.frontier_eq] at hp
    exact hp.2
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · filter_upwards [self_mem_nhdsWithin] with z _
      exact lt_of_lt_of_le ha0 dist_nonneg
    · have hsub : Metric.closedBall c a ⊆ e.target := by
        rw [htarget]
        exact Metric.closedBall_subset_ball ha
      have hK : IsCompact (e.symm '' Metric.closedBall c a) :=
        (isCompact_closedBall c a).image_of_continuousOn
          (e.continuousOn_invFun.mono hsub)
      have hpK : p ∉ e.symm '' Metric.closedBall c a := by
        rintro ⟨w, hw, hpw⟩
        exact hps (hpw ▸ e.map_target (hsub hw))
      have hnear : (e.symm '' Metric.closedBall c a)ᶜ ∈ 𝓝 p :=
        hK.isClosed.isOpen_compl.mem_nhds hpK
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with z hz hzs
      apply lt_of_not_ge
      intro hza
      have hez : e z ∈ Metric.closedBall c a := by
        simpa only [Metric.mem_closedBall, dist_comm] using hza
      exact hz ⟨e z, hez, e.left_inv hzs⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hez := e.map_source hz
    rw [htarget] at hez
    exact (Metric.mem_ball.mp hez).trans hb

end DifferentialGeometry.Topology

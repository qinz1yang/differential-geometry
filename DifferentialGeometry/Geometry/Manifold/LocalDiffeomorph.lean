module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

theorem contMDiffOn_of_contMDiffOn_comp_isLocalDiffeomorph
    {EX HX X EZ HZ Z EY HY Y : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HX] [TopologicalSpace HZ] [TopologicalSpace HY]
    {IX : ModelWithCorners ℝ EX HX} {IZ : ModelWithCorners ℝ EZ HZ}
    {IY : ModelWithCorners ℝ EY HY}
    [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]
    [TopologicalSpace Y] [ChartedSpace HY Y]
    {p : Z → Y} (hp : IsLocalDiffeomorph IZ IY ∞ p)
    {s : X → Z} {U : Set X} (hs : ContinuousOn s U)
    (h : ContMDiffOn IX IY ∞ (fun x => p (s x)) U) :
    ContMDiffOn IX IZ ∞ s U := by
  intro x hx
  let hq := hp (s x)
  have hcomp : ContMDiffWithinAt IX IY ∞ (fun y => p (s y)) U x := h x hx
  have hloc : ContMDiffWithinAt IX IZ ∞
      (hq.localInverse ∘ (fun y => p (s y))) U x :=
    hq.contMDiffAt_localInverse.comp_contMDiffWithinAt x hcomp
  have heq : s =ᶠ[𝓝[U] x] hq.localInverse ∘ (fun y => p (s y)) := by
    filter_upwards [(hs x hx).preimage_mem_nhdsWithin
      (hq.localInverse.open_target.mem_nhds hq.localInverse_mem_target)] with y hy
    exact (hq.localInverse_left_inv hy).symm
  exact hloc.congr_of_eventuallyEq heq (hq.localInverse_left_inv hq.localInverse_mem_target).symm

end DifferentialGeometry

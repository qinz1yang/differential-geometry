module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section
open Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E F G H K P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {L : ModelWithCorners ℝ G P}
  {A C B : Type*} [TopologicalSpace A] [ChartedSpace H A]
  [TopologicalSpace C] [ChartedSpace K C]
  [TopologicalSpace B] [ChartedSpace P B]

theorem contMDiffAt_of_continuousAt_of_comp_isLocalDiffeomorphAt
    {p : C → B} {g : A → C} {n : WithTop ℕ∞} {x : A}
    (hp : IsLocalDiffeomorphAt J L n p (g x))
    (hg : ContinuousAt g x) (h : ContMDiffAt I L n (p ∘ g) x) :
    ContMDiffAt I J n g x := by
  let Φ := hp.localInverse
  have hΦ : ContMDiffAt L J n Φ (p (g x)) := hp.contMDiffAt_localInverse
  have hcomp : ContMDiffAt I J n (Φ ∘ p ∘ g) x := hΦ.comp x h
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hg.preimage_mem_nhds
    (hp.localInverse.open_target.mem_nhds hp.localInverse_mem_target)] with y hy
  exact (hp.localInverse_left_inv hy).symm

theorem contMDiff_of_continuous_of_comp_isLocalDiffeomorph
    {p : C → B} {g : A → C} {n : WithTop ℕ∞}
    (hp : IsLocalDiffeomorph J L n p) (hg : Continuous g)
    (h : ContMDiff I L n (p ∘ g)) : ContMDiff I J n g :=
  fun x => contMDiffAt_of_continuousAt_of_comp_isLocalDiffeomorphAt
    (hp (g x)) hg.continuousAt (h x)

end DifferentialGeometry.Topology.Manifold

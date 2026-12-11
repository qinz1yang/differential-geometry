module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold Function
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold.PartialDiffeomorph


variable {E F G H K L M P N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {Z : ModelWithCorners ℝ G L}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [ChartedSpace K P]
  [TopologicalSpace N] [ChartedSpace L N]

theorem contMDiffAt_of_comp_at
    (e : PartialDiffeomorph I J M P ∞) (f : P → N) {x : M} (hx : x ∈ e.source)
    (hf : ContMDiffAt I Z ∞ (f ∘ e) x) : ContMDiffAt J Z ∞ f (e x) := by
  have he : e.symm (e x) = x := e.toOpenPartialHomeomorph.left_inv hx
  have hs := e.symm.contMDiffOn.contMDiffAt
    (e.open_target.mem_nhds (e.map_source hx))
  have hcomp := (he ▸ hf).comp (e x) hs
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
  exact congrArg f (e.toOpenPartialHomeomorph.right_inv hy).symm

theorem contMDiffAt_of_comp_of_contMDiffOn
    (e : PartialDiffeomorph I J M P ∞) (f : P → N)
    (hf : ContMDiffOn I Z ∞ (f ∘ e) e.source) {x : P} (hx : x ∈ e.target) :
    ContMDiffAt J Z ∞ f x := by
  have hp := e.toOpenPartialHomeomorph.map_target hx
  have hs := (hf.contMDiffAt (e.open_source.mem_nhds hp)).comp x
    (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hx))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hx] with y hy
  exact congrArg f (e.toOpenPartialHomeomorph.right_inv hy).symm

theorem contMDiffAt_of_comp
    (e : PartialDiffeomorph I J M P ∞) (f : P → N)
    (hf : ContMDiffOn I Z ∞ (f ∘ e) e.source)
    (hb : ∀ p ∈ e.source, Bijective (mfderiv I Z (f ∘ e) p))
    {x : P} (hx : x ∈ e.target) :
    ContMDiffAt J Z ∞ f x ∧ Bijective (mfderiv J Z f x) := by
  constructor
  · exact contMDiffAt_of_comp_of_contMDiffOn e f hf hx
  · let p := e.symm x
    have hp : p ∈ e.source := e.toOpenPartialHomeomorph.map_target hx
    have he : e p = x := e.toOpenPartialHomeomorph.right_inv hx
    have hs : ContMDiffAt J Z ∞ f x :=
      contMDiffAt_of_comp_of_contMDiffOn e f hf hx
    have hf' : MDifferentiableAt J Z f (e p) := by
      rw [he]
      exact hs.mdifferentiableAt (by simp)
    have hc := mfderiv_comp p hf' (e.mdifferentiableAt (by simp) hp)
    have hd : Bijective ((mfderiv J Z f x).comp (mfderiv I J e p)) := by
      rw [← he, ← hc]
      exact hb p hp
    have heB : Bijective (mfderiv I J e p) :=
      ((e.isLocalDiffeomorphAt I J ∞ hp).mfderivToContinuousLinearEquiv
        (by simp)).bijective
    constructor
    · intro v w hvw
      obtain ⟨a, ha⟩ := heB.surjective v
      obtain ⟨b, hb'⟩ := heB.surjective w
      have hab : a = b := hd.injective (by
        change mfderiv J Z f x (mfderiv I J e p a) =
          mfderiv J Z f x (mfderiv I J e p b)
        rw [ha, hb']
        exact hvw)
      exact ha.symm.trans ((congrArg (mfderiv I J e p) hab).trans hb')
    · intro v
      obtain ⟨a, ha⟩ := hd.surjective v
      exact ⟨mfderiv I J e p a, ha⟩


end DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

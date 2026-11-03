module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open scoped Manifold ContDiff

namespace ContMDiffOn

attribute [local instance] Fintype.ofFinite

theorem iff_components {𝕜 EM H M V ι : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 EM H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] [Finite ι] (b : Module.Basis ι 𝕜 V)
    {n : WithTop ℕ∞} {U : Set M} {f : M → V} :
    ContMDiffOn I 𝓘(𝕜, V) n f U ↔
      ∀ i, ContMDiffOn I 𝓘(𝕜, 𝕜) n (fun x => b.coord i (f x)) U := by
  constructor
  · intro h i
    exact ((b.coord i).toContinuousLinearMap.contMDiff.comp_contMDiffOn h)
  · intro h
    let e : V ≃L[𝕜] (ι → 𝕜) := b.equivFun.toContinuousLinearEquiv
    have hpi : ContMDiffOn I 𝓘(𝕜, ι → 𝕜) n (fun x => e (f x)) U := by
      rw [contMDiffOn_pi_space]
      intro i
      refine (h i).congr ?_
      intro x _
      simp [e, Module.Basis.coord_apply]
    have hcomp : ContMDiffOn I 𝓘(𝕜, V) n (fun x => e.symm (e (f x))) U :=
      (e.symm.toContinuousLinearMap.contMDiff).comp_contMDiffOn hpi
    refine hcomp.congr ?_
    intro x _
    simp

end ContMDiffOn

namespace ContMDiffAt

attribute [local instance] Fintype.ofFinite

theorem iff_components {𝕜 EM H M V ι : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 EM H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] [Finite ι] (b : Module.Basis ι 𝕜 V)
    {n : WithTop ℕ∞} {x : M} {f : M → V} :
    ContMDiffAt I 𝓘(𝕜, V) n f x ↔
      ∀ i, ContMDiffAt I 𝓘(𝕜, 𝕜) n (fun y => b.coord i (f y)) x := by
  constructor
  · intro h i
    exact ((b.coord i).toContinuousLinearMap.contMDiffAt.comp x h)
  · intro h
    let e : V ≃L[𝕜] (ι → 𝕜) := b.equivFun.toContinuousLinearEquiv
    have hpi : ContMDiffAt I 𝓘(𝕜, ι → 𝕜) n (fun y => e (f y)) x := by
      rw [contMDiffAt_pi_space]
      intro i
      refine (h i).congr_of_eventuallyEq ?_
      filter_upwards with y
      simp [e, Module.Basis.coord_apply]
    have hcomp : ContMDiffAt I 𝓘(𝕜, V) n (fun y => e.symm (e (f y))) x :=
      (e.symm.toContinuousLinearMap.contMDiffAt).comp x hpi
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp

end ContMDiffAt

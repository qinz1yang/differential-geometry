module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

open Function
open scoped Manifold ContDiff

noncomputable section

namespace IsLocalHomeomorph

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

theorem surjective_compact
    [CompactSpace E] [Nonempty E] [T2Space X] [ConnectedSpace X]
    (hf : IsLocalHomeomorph f) : Function.Surjective f := by
  have hopen : IsOpen (Set.range f) := by
    rw [← Set.image_univ]
    exact hf.isOpenMap Set.univ isOpen_univ
  have hclosed : IsClosed (Set.range f) :=
    (isCompact_range hf.continuous).isClosed
  have hrange : Set.range f = Set.univ :=
    (show IsClopen (Set.range f) from ⟨hclosed, hopen⟩).eq_univ
      (Set.range_nonempty f)
  intro x
  have hx : x ∈ Set.range f := by
    rw [hrange]
    exact Set.mem_univ x
  exact hx

theorem covering_compact
    [CompactSpace E] [T2Space E] [T2Space X]
    (hf : IsLocalHomeomorph f) : IsCoveringMap f := by
  exact isLocalHomeomorph_iff_isCoveringMap.mp hf

end IsLocalHomeomorph

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

theorem bijective_sc
    [PreconnectedSpace E] [Nonempty E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hf : IsCoveringMap f) : Function.Bijective f := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨s, ⟨hs0, hsp⟩, -⟩ :=
    hf.existsUnique_continuousMap_lifts (ContinuousMap.id X) (f e₀) e₀ rfl
  have hfs : Function.RightInverse s f := by
    intro x
    have h := congrFun hsp x
    simpa using h
  refine ⟨?_, hfs.surjective⟩
  have hsf : (⇑s ∘ f) = id := by
    refine hf.eq_of_comp_eq
      (g₁ := ⇑s ∘ f) (g₂ := id)
      (s.continuous.comp hf.continuous) continuous_id ?_ e₀ ?_
    · funext e
      simp only [Function.comp_apply, id_eq, hfs (f e)]
    · simp only [Function.comp_apply, id_eq, hs0]
  have hli : Function.LeftInverse s f := fun e => congrFun hsf e
  exact hli.injective

noncomputable def homeomorphSc
    [PreconnectedSpace E] [Nonempty E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hf : IsCoveringMap f) : E ≃ₜ X :=
  (Equiv.ofBijective f hf.bijective_sc).toHomeomorphOfContinuousOpen
    hf.continuous hf.isOpenMap

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 F' H'}
variable [ChartedSpace H E] [IsManifold I ∞ E]
variable [ChartedSpace H' X] [IsManifold I' ∞ X]

noncomputable def diffeomorphSc
    [PreconnectedSpace E] [Nonempty E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hf : IsCoveringMap f) (hloc : IsLocalDiffeomorph I I' ∞ f) :
    Diffeomorph I I' E X ∞ :=
  hloc.diffeomorphOfBijective hf.bijective_sc

omit [IsManifold I ∞ E] [IsManifold I' ∞ X] in
@[simp] theorem coe_diffeomorph_sc
    [PreconnectedSpace E] [Nonempty E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hf : IsCoveringMap f) (hloc : IsLocalDiffeomorph I I' ∞ f) :
    ⇑(hf.diffeomorphSc hloc) = f := by
  change ⇑(hloc.diffeomorphOfBijective hf.bijective_sc) = f
  rw [IsLocalDiffeomorph.diffeomorphOfBijective.eq_1]
  rfl

end Smooth

end IsCoveringMap

end

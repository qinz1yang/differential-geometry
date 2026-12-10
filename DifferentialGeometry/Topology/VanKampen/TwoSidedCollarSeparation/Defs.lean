module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

open Filter Topology

universe u v

namespace DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation

open Set

structure TwoSidedCollar
    {S : Type v} [TopologicalSpace S] {X : Type u} [TopologicalSpace X]
    (e : S → X) where
  toFun : S × ℝ → X
  isOpenEmbedding_toFun : IsOpenEmbedding toFun
  zero_eq : ∀ s, toFun (s, 0) = e s

namespace TwoSidedCollar

variable {S : Type v} [TopologicalSpace S] {X : Type u} [TopologicalSpace X]
  {e : S → X} (h : TwoSidedCollar e)

include h

def range : Set X := Set.range h.toFun

noncomputable def homeomorphRange : S × ℝ ≃ₜ h.range :=
  h.isOpenEmbedding_toFun.toIsEmbedding.toHomeomorph

noncomputable def time (x : h.range) : ℝ :=
  (h.homeomorphRange.symm x).2

theorem toFun_mem_complement_of_ne_zero (s : S) {t : ℝ} (ht : t ≠ 0) :
    h.toFun (s, t) ∈ ((Set.range e)ᶜ : Set X) := by
  intro hs
  rcases hs with ⟨s', hs'⟩
  have hpairs : (s, t) = (s', 0) := by
    apply h.isOpenEmbedding_toFun.injective
    simpa only [h.zero_eq] using hs'.symm
  exact ht (congrArg Prod.snd hpairs)

noncomputable def verticalPath (s : S) :
    Path (⟨h.toFun (s, -1), ⟨(s, -1), rfl⟩⟩ : h.range)
      ⟨h.toFun (s, 1), ⟨(s, 1), rfl⟩⟩ :=
  ((Path.refl s).prod (Path.segment (-1 : ℝ) 1)).map
    h.homeomorphRange.continuous

noncomputable def sideLabel (x : h.range) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if 0 < h.time x then 1 else 0)

noncomputable def negativePoint [Nonempty S] : ((Set.range e)ᶜ : Set X) :=
  let s : S := Classical.choice inferInstance
  ⟨h.toFun (s, -1), h.toFun_mem_complement_of_ne_zero s (by norm_num)⟩

noncomputable def positivePoint [Nonempty S] : ((Set.range e)ᶜ : Set X) :=
  let s : S := Classical.choice inferInstance
  ⟨h.toFun (s, 1), h.toFun_mem_complement_of_ne_zero s (by norm_num)⟩

noncomputable def negativeSide [Nonempty S] : Set X :=
  Subtype.val '' connectedComponent h.negativePoint

noncomputable def positiveSide [Nonempty S] : Set X :=
  Subtype.val '' connectedComponent h.positivePoint

end TwoSidedCollar

end DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation

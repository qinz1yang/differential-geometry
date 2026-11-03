module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

open Set
open _root_.Topology

namespace DifferentialGeometry.Topology

universe u v

variable {X : Type u} {M : Type v} [TopologicalSpace X] [T2Space X] [TopologicalSpace M]

theorem exists_continuousMap_union {A B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (f : C(A, M)) (g : C(B, M))
    (hfg : ∀ (x : X) (hxA : x ∈ A) (hxB : x ∈ B), f ⟨x, hxA⟩ = g ⟨x, hxB⟩) :
    ∃ F : C(↥(A ∪ B), M),
      (∀ x : A, F ⟨x.1, Or.inl x.2⟩ = f x) ∧
      (∀ x : B, F ⟨x.1, Or.inr x.2⟩ = g x) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let q : C(A ⊕ B, ↥(A ∪ B)) :=
    ⟨Sum.elim (fun x => ⟨x.1, Or.inl x.2⟩) (fun x => ⟨x.1, Or.inr x.2⟩),
      (continuous_subtype_val.subtype_mk _).sumElim (continuous_subtype_val.subtype_mk _)⟩
  have hqs : Function.Surjective q := by
    intro x
    rcases x.2 with hx | hx
    · exact ⟨Sum.inl ⟨x.1, hx⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x.1, hx⟩, rfl⟩
  have hq : IsQuotientMap q := .of_surjective_continuous hqs q.continuous
  let a : C(A ⊕ B, M) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have ha : Function.FactorsThrough a q := by
    intro x y hxy
    have hval := congrArg (fun z : ↥(A ∪ B) => z.1) hxy
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg f (Subtype.ext hval)
    · change f x = g y
      have hyB : x.1 ∈ B := hval ▸ y.2
      exact (hfg x.1 x.2 hyB).trans (congrArg g (Subtype.ext hval))
    · change g x = f y
      have hyA : x.1 ∈ A := hval ▸ y.2
      exact (hfg x.1 hyA x.2).symm.trans (congrArg f (Subtype.ext hval))
    · exact congrArg g (Subtype.ext hval)
  refine ⟨hq.lift a ha, fun x => ?_, fun x => ?_⟩
  · exact congrArg (fun c => c (Sum.inl x)) (hq.lift_comp a ha)
  · exact congrArg (fun c => c (Sum.inr x)) (hq.lift_comp a ha)

end DifferentialGeometry.Topology

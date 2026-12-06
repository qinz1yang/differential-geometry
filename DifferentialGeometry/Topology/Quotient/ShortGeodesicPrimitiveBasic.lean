module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.LoopSpace.CircleDegree
public import DifferentialGeometry.Topology.Quotient.SameFibers

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology Set Function
open scoped ContinuousMap
namespace DifferentialGeometry.Topology

section Abstract

theorem exists_homeo_of_same_fibres {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] (Q : P → X) (F : P → Y)
    (hQ : _root_.Topology.IsQuotientMap Q) (hF : Continuous F) (hFs : Surjective F)
    (hfib : ∀ y z, Q y = Q z ↔ F y = F z) :
    ∃ h : X ≃ₜ Y, ∀ y, h (Q y) = F y := by
  classical
  have hQs : Surjective Q := hQ.surjective
  let g : X → Y := fun x => F (Classical.choose (hQs x))
  have hg : ∀ y, g (Q y) = F y := by
    intro y
    have h1 : Q (Classical.choose (hQs (Q y))) = Q y := Classical.choose_spec (hQs (Q y))
    exact ((hfib _ _).mp h1)
  have hgc : Continuous g := by
    rw [hQ.continuous_iff]
    have hcomp : g ∘ Q = F := funext hg
    rw [hcomp]
    exact hF
  have hinj : Injective g := by
    intro x x' hxx
    obtain ⟨y, rfl⟩ := hQs x
    obtain ⟨z, rfl⟩ := hQs x'
    rw [hg, hg] at hxx
    exact (hfib _ _).mpr hxx
  have hsurj : Surjective g := by
    intro w
    obtain ⟨y, rfl⟩ := hFs w
    exact ⟨Q y, hg y⟩
  have hgq : _root_.Topology.IsQuotientMap g :=
    _root_.Topology.IsQuotientMap.of_surjective_continuous hsurj hgc
  have hcomp : g ∘ Q = F := funext hg
  have hFq : _root_.Topology.IsQuotientMap F := by
    rw [← hcomp]
    exact hgq.comp hQ
  exact ⟨DifferentialGeometry.Topology.quotientHomeomorphOfSameFibers hQ hFq hfib,
    DifferentialGeometry.Topology.quotientHomeomorphOfSameFibers_apply hQ hFq hfib⟩

end Abstract

section Loops

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem loopDegreeClass_comp (f : C(X, Y)) (γ : freeLoop X) :
    loopDegreeClass (f.comp γ) 1 =
      FundamentalGroup.mapOfEq f (rfl : f (γ 0) = (f.comp γ) 0) (loopDegreeClass γ 1) := by
  rw [FundamentalGroup.mapOfEq_apply]
  unfold loopDegreeClass
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  congr 1

end Loops

end DifferentialGeometry.Topology

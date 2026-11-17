module

public import DifferentialGeometry.Topology.VanKampen.Generation
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup
public import DifferentialGeometry.Topology.FundamentalGroup.OpenCoverKernel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

universe u

namespace DifferentialGeometry.Topology.VanKampen

private theorem fundamentalGroupEquivAmalgamatedProduct_of_false {X : Type*} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : ↥(U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] (g : FundamentalGroup U (interToLeft U V x)) :
    fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2
        (Monoid.PushoutI.of (φ := fundamentalGroupAmalgamation U V x.1 x.2) false g) =
      FundamentalGroup.map (subsetToAmbient U) (interToLeft U V x) g := by
  have h := DFunLike.congr_fun
    (fundamentalGroupEquivAmalgamatedProduct_comp_left U V hU hV hcover x.1 x.2) g
  change _ = FundamentalGroup.mapOfEq (subsetToAmbient U)
    (rfl : subsetToAmbient U (interToLeft U V x) = subsetToAmbient U (interToLeft U V x)) g at h
  rw [mapOfEq_rfl] at h
  exact h

private theorem fundamentalGroupEquivAmalgamatedProduct_of_true {X : Type*} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : ↥(U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] (g : FundamentalGroup V (interToRight U V x)) :
    fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2
        (Monoid.PushoutI.of (φ := fundamentalGroupAmalgamation U V x.1 x.2) true g) =
      FundamentalGroup.map (subsetToAmbient V) (interToRight U V x) g := by
  have h := DFunLike.congr_fun
    (fundamentalGroupEquivAmalgamatedProduct_comp_right U V hU hV hcover x.1 x.2) g
  change _ = FundamentalGroup.mapOfEq (subsetToAmbient V)
    (rfl : subsetToAmbient V (interToRight U V x) = subsetToAmbient V (interToRight U V x)) g at h
  rw [mapOfEq_rfl] at h
  exact h

variable {X : Type u} [TopologicalSpace X]

theorem exists_fundamentalGroup_hom_of_openCover (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (x : ↑(U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] {A : Type*} [Monoid A]
    (fL : FundamentalGroup U (interToLeft U V x) →* A)
    (fR : FundamentalGroup V (interToRight U V x) →* A)
    (h : fL.comp (FundamentalGroup.map (interToLeft U V) x) =
      fR.comp (FundamentalGroup.map (interToRight U V) x)) :
    ∃ F : FundamentalGroup X x.1 →* A,
      F.comp (FundamentalGroup.map (subsetToAmbient U) (interToLeft U V x)) = fL ∧
        F.comp (FundamentalGroup.map (subsetToAmbient V) (interToRight U V x)) = fR := by
  let f : ∀ i, fundamentalGroupFactor U V x.1 x.2 i →* A := fun i => match i with
    | false => fL
    | true => fR
  have hf : ∀ i, (f i).comp (fundamentalGroupAmalgamation U V x.1 x.2 i) =
      fL.comp (FundamentalGroup.map (interToLeft U V) x) := by
    intro i
    cases i with
    | false =>
      change fL.comp (FundamentalGroup.mapOfEq (interToLeft U V)
        (rfl : interToLeft U V x = interToLeft U V x)) = _
      rw [mapOfEq_rfl]
    | true =>
      change fR.comp (FundamentalGroup.mapOfEq (interToRight U V)
        (rfl : interToRight U V x = interToRight U V x)) = _
      rw [mapOfEq_rfl]
      exact h.symm
  let e := fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2
  refine ⟨(Monoid.PushoutI.lift f _ hf).comp e.symm.toMonoidHom, MonoidHom.ext fun g => ?_,
    MonoidHom.ext fun g => ?_⟩
  · change Monoid.PushoutI.lift f _ hf (e.symm (FundamentalGroup.map (subsetToAmbient U)
      (interToLeft U V x) g)) = fL g
    rw [← fundamentalGroupEquivAmalgamatedProduct_of_false U V hU hV hcover x g,
      MulEquiv.symm_apply_apply]
    exact Monoid.PushoutI.lift_of f _ hf (i := false) g
  · change Monoid.PushoutI.lift f _ hf (e.symm (FundamentalGroup.map (subsetToAmbient V)
      (interToRight U V x) g)) = fR g
    rw [← fundamentalGroupEquivAmalgamatedProduct_of_true U V hU hV hcover x g,
      MulEquiv.symm_apply_apply]
    exact Monoid.PushoutI.lift_of f _ hf (i := true) g


theorem fundamentalGroupEquivAmalgamatedProduct_base (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (x : ↑(U ∩ V)) [PathConnectedSpace U]
    [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))]
    (w : FundamentalGroup (↑(U ∩ V)) x) :
    fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2
        (Monoid.PushoutI.base (fundamentalGroupAmalgamation U V x.1 x.2) w) =
      FundamentalGroup.map (subsetToAmbient (U ∩ V)) x w := by
  rw [← Monoid.PushoutI.of_apply_eq_base _ false]
  refine (fundamentalGroupEquivAmalgamatedProduct_of_false U V hU hV hcover x _).trans ?_
  have h2 : fundamentalGroupAmalgamation U V x.1 x.2 false w =
      FundamentalGroup.map (interToLeft U V) x w := by
    change FundamentalGroup.mapOfEq (interToLeft U V)
      (rfl : interToLeft U V x = interToLeft U V x) w = _
    rw [mapOfEq_rfl]
  rw [h2]
  exact (DFunLike.congr_fun
    (DifferentialGeometry.Topology.fundamentalGroup_map_comp (interToLeft U V)
      (subsetToAmbient U) x) w).symm

theorem injective_fundamentalGroup_map_left (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (x : ↑(U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hl : Function.Injective (FundamentalGroup.map (interToLeft U V) x))
    (hr : Function.Injective (FundamentalGroup.map (interToRight U V) x)) :
    Function.Injective (FundamentalGroup.map (subsetToAmbient U) (interToLeft U V x)) := by
  intro a b hab
  apply Monoid.PushoutI.of_injective (fundamentalGroupAmalgamation_injective U V x hl hr) false
  apply (fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2).injective
  rw [fundamentalGroupEquivAmalgamatedProduct_of_false,
    fundamentalGroupEquivAmalgamatedProduct_of_false]
  exact hab

theorem injective_fundamentalGroup_map_right (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (x : ↑(U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hl : Function.Injective (FundamentalGroup.map (interToLeft U V) x))
    (hr : Function.Injective (FundamentalGroup.map (interToRight U V) x)) :
    Function.Injective (FundamentalGroup.map (subsetToAmbient V) (interToRight U V x)) := by
  intro a b hab
  apply Monoid.PushoutI.of_injective (fundamentalGroupAmalgamation_injective U V x hl hr) true
  apply (fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2).injective
  rw [fundamentalGroupEquivAmalgamatedProduct_of_true,
    fundamentalGroupEquivAmalgamatedProduct_of_true]
  exact hab

end DifferentialGeometry.Topology.VanKampen

namespace DifferentialGeometry.Topology

open VanKampen

theorem injective_fundamentalGroup_map_inter {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (x : ↑(U ∩ V))
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))]
    (hl : Function.Injective (FundamentalGroup.map (interToLeft U V) x))
    (hr : Function.Injective (FundamentalGroup.map (interToRight U V) x)) :
    Function.Injective (FundamentalGroup.map (subsetToAmbient (U ∩ V)) x) := by
  have hleft : Function.Injective (fundamentalGroupInterToLeft U V x.1 x.2).hom := by
    change Function.Injective (FundamentalGroup.mapOfEq (interToLeft U V)
      (rfl : (interToLeft U V) (overlapBasepoint U V x.1 x.2) =
        (interToLeft U V) (overlapBasepoint U V x.1 x.2)))
    rw [mapOfEq_rfl]
    exact hl
  have hright : Function.Injective (fundamentalGroupInterToRight U V x.1 x.2).hom := by
    change Function.Injective (FundamentalGroup.mapOfEq (interToRight U V)
      (rfl : (interToRight U V) (overlapBasepoint U V x.1 x.2) =
        (interToRight U V) (overlapBasepoint U V x.1 x.2)))
    rw [mapOfEq_rfl]
    exact hr
  have h := DifferentialGeometry.Topology.injective_fundamentalGroup_map_inter_of_open_cover
    U V hU hV hcover x.1 x.2 hleft hright
  have hcomp : ((fundamentalGroupLeftToAmbient U x.1 (interToLeft U V x).2).hom.comp
      (fundamentalGroupInterToLeft U V x.1 x.2).hom) =
      FundamentalGroup.map (subsetToAmbient (U ∩ V))
        (overlapBasepoint U V x.1 x.2) := by
    ext p
    dsimp only [fundamentalGroupLeftToAmbient, fundamentalGroupInterToLeft,
      GrpCat.Hom.hom, GrpCat.ofHom]
    simp only [CategoryTheory.ConcreteCategory.hom_ofHom]
    change (FundamentalGroup.mapOfEq (subsetToAmbient U)
        (rfl : (subsetToAmbient U) (interToLeft U V x) =
          (subsetToAmbient U) (interToLeft U V x))).comp
      (FundamentalGroup.mapOfEq (interToLeft U V)
        (rfl : (interToLeft U V) (overlapBasepoint U V x.1 x.2) =
          (interToLeft U V) (overlapBasepoint U V x.1 x.2))) p =
      (FundamentalGroup.map (subsetToAmbient (U ∩ V))
        (overlapBasepoint U V x.1 x.2)) p
    rw [mapOfEq_rfl, mapOfEq_rfl,
      ← DifferentialGeometry.Topology.fundamentalGroup_map_comp]
    congr 1
  have h' := hcomp ▸ h
  have hxeq : overlapBasepoint U V x.1 x.2 = x := Subtype.ext rfl
  cases hxeq
  exact h'

private theorem injective_of_surjective_comp {T Y Z : Type*} [TopologicalSpace T]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(T, Y)) (g : C(Y, Z)) (t : T)
    (hf : Function.Surjective (FundamentalGroup.map f t))
    (h : Function.Injective (FundamentalGroup.map (g.comp f) t)) :
    Function.Injective (FundamentalGroup.map g (f t)) := by
  intro a b hab
  obtain ⟨a', rfl⟩ := hf a
  obtain ⟨b', rfl⟩ := hf b
  have hab' : FundamentalGroup.map (g.comp f) t a' = FundamentalGroup.map (g.comp f) t b' := by
    rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp]
    exact hab
  rw [h hab']

theorem injective_fundamentalGroup_map_of_openCover {X T : Type*} [TopologicalSpace X]
    [TopologicalSpace T] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] (f : C(T, ↑(U ∩ V))) (t : T)
    (hf : Function.Surjective (FundamentalGroup.map f t))
    (hfU : Function.Injective (FundamentalGroup.map ((interToLeft U V).comp f) t))
    (hfV : Function.Injective (FundamentalGroup.map ((interToRight U V).comp f) t)) :
    Function.Injective (FundamentalGroup.map ((subsetToAmbient (U ∩ V)).comp f) t) := by
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp]
  exact (injective_fundamentalGroup_map_inter U V hU hV hcover (f t)
    (injective_of_surjective_comp f _ t hf hfU)
    (injective_of_surjective_comp f _ t hf hfV)).comp
    (DifferentialGeometry.Topology.injective_inner_of_composite f (interToLeft U V) t hfU)

end DifferentialGeometry.Topology

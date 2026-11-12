module

public import DifferentialGeometry.Topology.VanKampen.Generation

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

end DifferentialGeometry.Topology.VanKampen

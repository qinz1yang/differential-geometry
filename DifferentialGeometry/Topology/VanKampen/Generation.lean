module

public import DifferentialGeometry.Topology.VanKampen.AmalgamatedProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Set

namespace DifferentialGeometry.Topology.VanKampen

theorem mapOfEq_rfl {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (y : Y) :
    FundamentalGroup.mapOfEq f (rfl : f y = f y) = FundamentalGroup.map f y := by
  ext p
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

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

theorem subgroup_eq_top_of_openCover {X : Type*} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : ↥(U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace ↥(U ∩ V)] (S : Subgroup (FundamentalGroup X x.1))
    (hL : ∀ a, FundamentalGroup.map (subsetToAmbient U) (interToLeft U V x) a ∈ S)
    (hR : ∀ a, FundamentalGroup.map (subsetToAmbient V) (interToRight U V x) a ∈ S) :
    S = ⊤ := by
  let e := fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2
  let φ := fundamentalGroupAmalgamation U V x.1 x.2
  have hof : ∀ i a, e (Monoid.PushoutI.of (φ := φ) i a) ∈ S := by
    intro i a
    cases i
    · have he := fundamentalGroupEquivAmalgamatedProduct_of_false U V hU hV hcover x a
      exact he.symm ▸ hL a
    · have he := fundamentalGroupEquivAmalgamatedProduct_of_true U V hU hV hcover x a
      exact he.symm ▸ hR a
  apply top_unique
  intro g hg
  clear hg
  obtain ⟨w, rfl⟩ := e.surjective g
  induction w using Monoid.PushoutI.induction_on with
  | of i a => exact hof i a
  | base a =>
    rw [← Monoid.PushoutI.of_apply_eq_base φ false a]
    exact hof false (φ false a)
  | mul a b ha hb =>
    rw [map_mul]
    exact S.mul_mem ha hb

end DifferentialGeometry.Topology.VanKampen

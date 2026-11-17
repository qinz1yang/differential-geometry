module

public import DifferentialGeometry.Topology.FundamentalGroup.MarkedMapComposition
public import DifferentialGeometry.Topology.VanKampen.AmalgamatedProduct
public import DifferentialGeometry.Topology.VanKampen.Evaluation
public import DifferentialGeometry.Topology.VanKampen.FullGroupoid
public import DifferentialGeometry.Topology.VanKampen.OpenCover
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open scoped Topology ContinuousMap

universe u v

namespace DifferentialGeometry.Topology.FundamentalGroup

section Cover
variable {X : Type u} [TopologicalSpace X]

private theorem pushout_right_surjective {H : Type v} [Group H] {M : Bool → Type v}
    [∀ i, Group (M i)] (φ : ∀ i, H →* M i) (hφ : Function.Surjective (φ false)) :
    Function.Surjective (Monoid.PushoutI.of (φ := φ) true) := by
  intro w
  induction w using Monoid.PushoutI.induction_on with
  | of i a =>
    cases i
    · obtain ⟨c, rfl⟩ := hφ a
      exact ⟨φ true c, by rw [Monoid.PushoutI.of_apply_eq_base,
        Monoid.PushoutI.of_apply_eq_base]⟩
    · exact ⟨a, rfl⟩
  | base c => exact ⟨φ true c, Monoid.PushoutI.of_apply_eq_base φ true c⟩
  | mul a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' * b', map_mul _ _ _⟩

theorem surjective_map_transfer {Y : Type v} [TopologicalSpace Y] (f : C(X, Y))
    {x y : X} (β : Path x y) (hs : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Surjective (FundamentalGroup.map f y) := by
  intro g
  obtain ⟨a, ha⟩ := hs (fundamentalGroupChangeBasepoint (β.map f.continuous) g)
  refine ⟨(fundamentalGroupChangeBasepoint β).symm a, ?_⟩
  apply (fundamentalGroupChangeBasepoint (β.map f.continuous)).injective
  have hnat := DFunLike.congr_fun (fundamentalGroupChangeBasepoint_naturality f β)
    ((fundamentalGroupChangeBasepoint β).symm a)
  have hnat' : FundamentalGroup.map f x a =
      (fundamentalGroupChangeBasepoint (β.map f.continuous))
        ((FundamentalGroup.map f y) ((fundamentalGroupChangeBasepoint β).symm a)) := by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      using hnat
  exact hnat'.symm.trans ha

theorem surjective_right_of_openCover (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (x : ↑(U ∩ V))
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace ↑(U ∩ V)]
    (hleft : Function.Surjective (FundamentalGroup.map (interToLeft U V) x)) :
    Function.Surjective (FundamentalGroup.map (subsetToAmbient V) (interToRight U V x)) := by
  let e := fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2
  let φ := fundamentalGroupAmalgamation U V x.1 x.2
  have hφ : Function.Surjective (φ false) := by
    change Function.Surjective (FundamentalGroup.mapOfEq (interToLeft U V) rfl)
    rwa [mapOfEq_rfl]
  have hs := pushout_right_surjective φ hφ
  intro g
  obtain ⟨w, rfl⟩ := e.surjective g
  obtain ⟨b, rfl⟩ := hs w
  refine ⟨b, ?_⟩
  have h := DFunLike.congr_fun
    (fundamentalGroupEquivAmalgamatedProduct_comp_right U V hU hV hcover x.1 x.2) b
  change e (Monoid.PushoutI.of (φ := φ) true b) =
    FundamentalGroup.mapOfEq (subsetToAmbient V) rfl b at h
  rw [mapOfEq_rfl] at h
  exact h.symm

theorem surjective_right_of_openCover_map (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace ↑(U ∩ V)] (g : C(Torus, ↑(U ∩ V))) (t : Torus)
    (hg : Function.Surjective (FundamentalGroup.map ((interToLeft U V).comp g) t))
    (v : V) : Function.Surjective (FundamentalGroup.map (subsetToAmbient V) v) := by
  have hs : Function.Surjective (FundamentalGroup.map (interToLeft U V) (g t)) := by
    rw [fundamentalGroup_map_comp g (interToLeft U V) t] at hg
    exact Function.Surjective.of_comp hg
  have hs' := surjective_right_of_openCover U V hU hV hcover (g t) hs
  exact surjective_map_transfer (subsetToAmbient V)
    (PathConnectedSpace.somePath (interToRight U V (g t)) v) hs'

end Cover

end DifferentialGeometry.Topology.FundamentalGroup

module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

noncomputable section
open Set
open scoped unitInterval

namespace Topology

theorem not_simplyConnectedSpace_of_nontrivialCovering {X Q : Type*}
    [TopologicalSpace X] [TopologicalSpace Q] [PathConnectedSpace X]
    {p : X → Q} (hp : IsCoveringMap p) (tau : deck p) (htau : tau ≠ 1) :
    ¬ SimplyConnectedSpace Q := by
  intro hQ
  let x : X := Classical.ofNonempty
  have htau_proj (y : X) : p ((tau : X ≃ₜ X) y) = p y := by
    have hcomp : p ∘ (tau : X ≃ₜ X) = p := by
      simpa only [deck.mem_iff] using tau.property
    exact congrFun hcomp y
  let γ : Path x ((tau : X ≃ₜ X) x) := PathConnectedSpace.somePath x _
  let loop : Path (p x) (p x) :=
    { toFun := fun t => p (γ t)
      continuous_toFun := hp.continuous.comp γ.continuous
      source' := by rw [γ.source]
      target' := by
        rw [γ.target]
        exact htau_proj x }
  have hnull : loop.HomotopicRel (Path.refl (p x)) {0, 1} :=
    SimplyConnectedSpace.paths_homotopic loop (Path.refl (p x))
  have hlift := hp.liftPath_apply_one_eq_of_homotopicRel hnull x loop.source
    (Path.refl (p x)).source
  have hγ : γ.toContinuousMap = hp.liftPath loop x loop.source := by
    refine (hp.eq_liftPath_iff' loop.source).mpr ⟨?_, γ.source⟩
    funext t
    rfl
  have hγend : hp.liftPath loop x loop.source 1 = (tau : X ≃ₜ X) x := by
    rw [← hγ]
    exact γ.target
  have hreflend : hp.liftPath (Path.refl (p x)) x (Path.refl (p x)).source 1 = x := by
    have hconst := hp.liftPath_const (p := p) (e := x) (x := p x) rfl
    have hval := congrFun (congrArg (fun f : C(I, X) => (f : I → X)) hconst) 1
    change hp.liftPath (ContinuousMap.const I (p x)) x rfl 1 = x
    simpa only [ContinuousMap.const_apply] using hval
  have hfix : (tau : X ≃ₜ X) x = x := by
    calc (tau : X ≃ₜ X) x = hp.liftPath loop x loop.source 1 := hγend.symm
      _ = hp.liftPath (Path.refl (p x)) x (Path.refl (p x)).source 1 := hlift
      _ = x := hreflend
  have hcomp : p ∘ (tau : X ≃ₜ X) = p := by
    simpa only [deck.mem_iff] using tau.property
  have hid : (tau : X ≃ₜ X) = 1 := by
    apply Homeomorph.ext
    intro y
    exact congrFun (hp.eq_of_comp_eq (tau : X ≃ₜ X).continuous continuous_id
      (by simpa only [Function.comp_id] using hcomp) x hfix) y
  exact htau (Subtype.ext hid)

end Topology

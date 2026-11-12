module

public import Mathlib.Topology.Homotopy.Equiv
public import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup

@[expose] public section

noncomputable section

open Set Function
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

private theorem bijective_fundamentalGroupMap_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (e : C(X, Y)) x) := by
  let h : e x = e x := rfl
  have hbij := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e x) h
  change Function.Bijective (FundamentalGroup.mapOfEq (e : C(X, Y)) h) at hbij
  have hmaps : FundamentalGroup.mapOfEq (e : C(X, Y)) h =
      FundamentalGroup.map (e : C(X, Y)) x := by
    ext g
    rw [FundamentalGroup.mapOfEq_apply]
    rw [show h = rfl from Subsingleton.elim _ _, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [hmaps] at hbij
  exact hbij

theorem forall_injective_comp_homeomorph_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (ψ : X ≃ₜ X) :
    (∀ x, Function.Injective (FundamentalGroup.map (f.comp (ψ : C(X, X))) x)) ↔
      ∀ x, Function.Injective (FundamentalGroup.map f x) := by
  constructor
  · intro h x
    obtain ⟨x₀, rfl⟩ := ψ.surjective x
    have hx := h x₀
    rw [fundamentalGroup_map_comp (ψ : C(X, X)) f x₀] at hx
    exact (Function.Injective.of_comp_iff' (FundamentalGroup.map f (ψ x₀))
      (bijective_fundamentalGroupMap_homeomorph ψ x₀)).mp hx
  · intro h x
    rw [fundamentalGroup_map_comp (ψ : C(X, X)) f x]
    exact (h (ψ x)).comp (bijective_fundamentalGroupMap_homeomorph ψ x).injective

end DifferentialGeometry.Topology

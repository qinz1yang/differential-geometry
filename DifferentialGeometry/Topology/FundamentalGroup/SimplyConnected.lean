/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import DifferentialGeometry.Topology.Connected.LocallyPathConnected

public section

open Set

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]

theorem simplyConnectedSpace_iff_fundamentalGroup_eq_one (x : X) :
    SimplyConnectedSpace X ↔ ∀ g : FundamentalGroup X x, g = 1 := by
  constructor
  · intro h
    exact fun g => Subsingleton.elim g 1
  · intro h
    apply simply_connected_iff_loops_nullhomotopic.mpr
    refine ⟨inferInstance, fun y p => ?_⟩
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
    apply Path.Homotopic.Quotient.exact
    refine congrArg CategoryTheory.End.asHom
      (?_ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = 1)
    apply e.injective
    rw [map_one]
    exact h _

theorem exists_fundamentalGroup_ne_one_of_not_simplyConnectedSpace
    (h : ¬ SimplyConnectedSpace X) (x : X) :
    ∃ g : FundamentalGroup X x, g ≠ 1 := by
  classical
  exact not_forall.mp ((simplyConnectedSpace_iff_fundamentalGroup_eq_one x).not.mp h)

theorem not_simplyConnectedSpace_bool : ¬ SimplyConnectedSpace Bool := by
  intro h
  have hpc : PathConnectedSpace Bool :=
    @SimplyConnectedSpace.instPathConnectedSpace Bool _ h
  exact not_pathConnectedSpace_of_totallyDisconnectedSpace_of_nontrivial (X := Bool) hpc

theorem not_simplyConnectedSpace_univ_bool : ¬ SimplyConnectedSpace ↥(univ : Set Bool) :=
  fun h => not_simplyConnectedSpace_bool
    ((Homeomorph.Set.univ Bool).toHomotopyEquiv.simplyConnectedSpace_iff.mp h)

theorem exists_open_cover_simplyConnected_left_not_simplyConnected_right :
    ∃ (X : Type) (_ : TopologicalSpace X) (U V : Set X) (x₀ : X),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ x₀ ∈ U ∩ V ∧
      SimplyConnectedSpace ↥U ∧ ¬ SimplyConnectedSpace ↥V ∧ ¬ SimplyConnectedSpace X := by
  have : Subsingleton ↥({true} : Set Bool) :=
    ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
  have : Nonempty ↥({true} : Set Bool) := ⟨⟨true, rfl⟩⟩
  exact ⟨Bool, inferInstance, {true}, univ, true,
    isOpen_discrete _, isOpen_univ, by simp, ⟨rfl, mem_univ _⟩,
    SimplyConnectedSpace.ofContractible ↥({true} : Set Bool),
    not_simplyConnectedSpace_univ_bool, not_simplyConnectedSpace_bool⟩

theorem exists_open_cover_simplyConnected_right_not_simplyConnected_left :
    ∃ (X : Type) (_ : TopologicalSpace X) (U V : Set X) (x₀ : X),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ x₀ ∈ U ∩ V ∧
      ¬ SimplyConnectedSpace ↥U ∧ SimplyConnectedSpace ↥V ∧ ¬ SimplyConnectedSpace X := by
  have : Subsingleton ↥({true} : Set Bool) :=
    ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
  have : Nonempty ↥({true} : Set Bool) := ⟨⟨true, rfl⟩⟩
  exact ⟨Bool, inferInstance, univ, {true}, true,
    isOpen_univ, isOpen_discrete _, by simp, ⟨mem_univ _, rfl⟩,
    not_simplyConnectedSpace_univ_bool,
    SimplyConnectedSpace.ofContractible ↥({true} : Set Bool), not_simplyConnectedSpace_bool⟩

end DifferentialGeometry.Topology

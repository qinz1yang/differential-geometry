/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryCrossingChart

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

structure PLTwoSidedDoubleCrossingData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  first : E
  second : E
  firstSheet : Set E
  secondSheet : Set E

namespace PLTwoSidedDoubleCrossingData

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev properties (d : PLTwoSidedDoubleCrossingData E) (f : E → F) (P : Set E)
    (y : F) : Prop :=
  d.first ∈ d.firstSheet ∧ d.second ∈ d.secondSheet ∧
    f d.first = y ∧ f d.second = y ∧
      d.firstSheet ⊆ P ∧ d.secondSheet ⊆ P ∧
        Disjoint d.firstSheet d.secondSheet ∧
          d.firstSheet ∈ 𝓝[P] d.first ∧ d.secondSheet ∈ 𝓝[P] d.second ∧
            IsPLHomeomorphOn f d.firstSheet (f '' d.firstSheet) ∧
              IsPLHomeomorphOn f d.secondSheet (f '' d.secondSheet) ∧
                HasPLTwoSidedCrossingAt (f '' d.firstSheet) (f '' d.secondSheet) y ∧
                  ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} ⊆ d.firstSheet ∪ d.secondSheet

theorem first_mem_firstSheet {d : PLTwoSidedDoubleCrossingData E} {f : E → F} {P : Set E}
    {y : F} (h : d.properties f P y) : d.first ∈ d.firstSheet :=
  h.1

theorem second_mem_secondSheet {d : PLTwoSidedDoubleCrossingData E} {f : E → F} {P : Set E}
    {y : F} (h : d.properties f P y) : d.second ∈ d.secondSheet :=
  h.2.1

theorem first_apply_eq {d : PLTwoSidedDoubleCrossingData E} {f : E → F} {P : Set E}
    {y : F} (h : d.properties f P y) : f d.first = y :=
  h.2.2.1

theorem second_apply_eq {d : PLTwoSidedDoubleCrossingData E} {f : E → F} {P : Set E}
    {y : F} (h : d.properties f P y) : f d.second = y :=
  h.2.2.2.1

theorem firstSheet_subset {d : PLTwoSidedDoubleCrossingData E} {f : E → F} {P : Set E}
    {y : F} (h : d.properties f P y) : d.firstSheet ⊆ P :=
  h.2.2.2.2.1

theorem secondSheet_subset {d : PLTwoSidedDoubleCrossingData E} {f : E → F} {P : Set E}
    {y : F} (h : d.properties f P y) : d.secondSheet ⊆ P :=
  h.2.2.2.2.2.1

theorem disjoint_sheets {d : PLTwoSidedDoubleCrossingData E} {f : E → F} {P : Set E}
    {y : F} (h : d.properties f P y) : Disjoint d.firstSheet d.secondSheet :=
  h.2.2.2.2.2.2.1

theorem firstSheet_mem_nhdsWithin {d : PLTwoSidedDoubleCrossingData E} {f : E → F} {P : Set E}
    {y : F} (h : d.properties f P y) : d.firstSheet ∈ 𝓝[P] d.first :=
  h.2.2.2.2.2.2.2.1

theorem secondSheet_mem_nhdsWithin {d : PLTwoSidedDoubleCrossingData E} {f : E → F} {P : Set E}
    {y : F} (h : d.properties f P y) : d.secondSheet ∈ 𝓝[P] d.second :=
  h.2.2.2.2.2.2.2.2.1

theorem isPLHomeomorphOn_firstSheet {d : PLTwoSidedDoubleCrossingData E} {f : E → F}
    {P : Set E} {y : F} (h : d.properties f P y) :
    IsPLHomeomorphOn f d.firstSheet (f '' d.firstSheet) :=
  h.2.2.2.2.2.2.2.2.2.1

theorem isPLHomeomorphOn_secondSheet {d : PLTwoSidedDoubleCrossingData E} {f : E → F}
    {P : Set E} {y : F} (h : d.properties f P y) :
    IsPLHomeomorphOn f d.secondSheet (f '' d.secondSheet) :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem hasPLTwoSidedCrossingAt_images {d : PLTwoSidedDoubleCrossingData E} {f : E → F}
    {P : Set E} {y : F} (h : d.properties f P y) :
    HasPLTwoSidedCrossingAt (f '' d.firstSheet) (f '' d.secondSheet) y :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

theorem eventually_fiber_subset_union {d : PLTwoSidedDoubleCrossingData E} {f : E → F}
    {P : Set E} {y : F} (h : d.properties f P y) :
    ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} ⊆ d.firstSheet ∪ d.secondSheet :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

end PLTwoSidedDoubleCrossingData

end DifferentialGeometry.Topology.PiecewiseLinear

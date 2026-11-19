/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

structure PLTwoSidedCrossingChartData (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  source : Set F
  target : Set F
  homeomorph : F → F
  firstPlane : Submodule ℝ F
  secondPlane : Submodule ℝ F

namespace PLTwoSidedCrossingChartData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsCrossingAt (c : PLTwoSidedCrossingChartData F) (A B : Set F) (x : F) : Prop :=
  IsOpen c.source ∧ IsOpen c.target ∧ x ∈ c.source ∧
    IsPLHomeomorphOn c.homeomorph c.source c.target ∧ c.homeomorph x = 0 ∧
      Module.finrank ℝ c.firstPlane = 2 ∧ Module.finrank ℝ c.secondPlane = 2 ∧
        Module.finrank ℝ (c.firstPlane ⊓ c.secondPlane : Submodule ℝ F) = 1 ∧
          c.firstPlane ⊔ c.secondPlane = ⊤ ∧
            ∀ᶠ y in 𝓝 x, (y ∈ A ↔ c.homeomorph y ∈ c.firstPlane) ∧
              (y ∈ B ↔ c.homeomorph y ∈ c.secondPlane)

theorem IsCrossingAt.isOpen_source {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) : IsOpen c.source := hc.1

theorem IsCrossingAt.isOpen_target {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) : IsOpen c.target := hc.2.1

theorem IsCrossingAt.mem_source {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) : x ∈ c.source :=
  hc.2.2.1

theorem IsCrossingAt.isPLHomeomorphOn {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) :
    IsPLHomeomorphOn c.homeomorph c.source c.target := hc.2.2.2.1

theorem IsCrossingAt.homeomorph_apply_eq_zero {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) :
    c.homeomorph x = 0 := hc.2.2.2.2.1

theorem IsCrossingAt.finrank_firstPlane {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) :
    Module.finrank ℝ c.firstPlane = 2 := hc.2.2.2.2.2.1

theorem IsCrossingAt.finrank_secondPlane {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) :
    Module.finrank ℝ c.secondPlane = 2 := hc.2.2.2.2.2.2.1

theorem IsCrossingAt.finrank_inf {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) :
    Module.finrank ℝ (c.firstPlane ⊓ c.secondPlane : Submodule ℝ F) = 1 :=
  hc.2.2.2.2.2.2.2.1

theorem IsCrossingAt.sup_eq_top {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) :
    c.firstPlane ⊔ c.secondPlane = ⊤ := hc.2.2.2.2.2.2.2.2.1

theorem IsCrossingAt.eventually_mem_iff {A B : Set F} {x : F}
    {c : PLTwoSidedCrossingChartData F} (hc : c.IsCrossingAt A B x) :
    ∀ᶠ y in 𝓝 x, (y ∈ A ↔ c.homeomorph y ∈ c.firstPlane) ∧
      (y ∈ B ↔ c.homeomorph y ∈ c.secondPlane) := hc.2.2.2.2.2.2.2.2.2

end PLTwoSidedCrossingChartData

end DifferentialGeometry.Topology.PiecewiseLinear

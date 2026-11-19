/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.Subdivision

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

structure CommonAnnularDerivedNeighborhoodData (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  K : Geometry.SimplicialComplex ℝ E
  N : Set E
  J : Set E
  S₀ : Set E
  S₁ : Set E
  R : Geometry.SimplicialComplex ℝ E
  L : Geometry.SimplicialComplex ℝ E
  P₀ : Geometry.SimplicialComplex ℝ E
  P₁ : Geometry.SimplicialComplex ℝ E

namespace CommonAnnularDerivedNeighborhoodData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def subdivisionFinite (d : CommonAnnularDerivedNeighborhoodData E) : Prop := d.R.faces.Finite

def circleFinite (d : CommonAnnularDerivedNeighborhoodData E) : Prop := d.L.faces.Finite

def surfaceFinite₀ (d : CommonAnnularDerivedNeighborhoodData E) : Prop := d.P₀.faces.Finite

def surfaceFinite₁ (d : CommonAnnularDerivedNeighborhoodData E) : Prop := d.P₁.faces.Finite

def isSubdivision (d : CommonAnnularDerivedNeighborhoodData E) : Prop := IsSubdivision d.R d.K

def circleSpaceEq (d : CommonAnnularDerivedNeighborhoodData E) : Prop := d.L.space = d.J

def surfaceSpaceEq₀ (d : CommonAnnularDerivedNeighborhoodData E) : Prop := d.P₀.space = d.S₀

def surfaceSpaceEq₁ (d : CommonAnnularDerivedNeighborhoodData E) : Prop := d.P₁.space = d.S₁

def surfaceSubcomplex₀ (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  d.P₀.faces ⊆ d.R.faces

def surfaceSubcomplex₁ (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  d.P₁.faces ⊆ d.R.faces

def circleSubcomplex₀ (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  d.L.faces ⊆ d.P₀.faces

def circleSubcomplex₁ (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  d.L.faces ⊆ d.P₁.faces

open Classical in
def derivedNeighborhoodEq (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  (derivedNeighborhood d.R d.L).space = d.N

def isNeighborhood (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  d.N ∈ nhdsSetWithin d.J d.K.space

open Classical in
def surfaceTraceEq₀ (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  d.N ∩ d.S₀ = (derivedNeighborhood d.P₀ d.L).space

open Classical in
def surfaceTraceEq₁ (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  d.N ∩ d.S₁ = (derivedNeighborhood d.P₁ d.L).space

def annularTrace₀ (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  ∃ H : (Fin 3 → ℝ) × ℝ → E,
    IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) (d.N ∩ d.S₀)

def annularTrace₁ (d : CommonAnnularDerivedNeighborhoodData E) : Prop :=
  ∃ H : (Fin 3 → ℝ) × ℝ → E,
    IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) (d.N ∩ d.S₁)

end CommonAnnularDerivedNeighborhoodData

end DifferentialGeometry.Topology.PiecewiseLinear

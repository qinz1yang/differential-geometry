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

structure ImageDerivedNeighborhoodSurfaceTracesData (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  R : Geometry.SimplicialComplex ℝ E
  L : Geometry.SimplicialComplex ℝ E
  P₀ : Geometry.SimplicialComplex ℝ E
  P₁ : Geometry.SimplicialComplex ℝ E

namespace ImageDerivedNeighborhoodSurfaceTracesData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev subdivisionFinite (d : ImageDerivedNeighborhoodSurfaceTracesData E) : Prop :=
  d.R.faces.Finite

abbrev circleFinite (d : ImageDerivedNeighborhoodSurfaceTracesData E) : Prop :=
  d.L.faces.Finite

abbrev surfaceFinite₀ (d : ImageDerivedNeighborhoodSurfaceTracesData E) : Prop :=
  d.P₀.faces.Finite

abbrev surfaceFinite₁ (d : ImageDerivedNeighborhoodSurfaceTracesData E) : Prop :=
  d.P₁.faces.Finite

abbrev isSubdivision (d : ImageDerivedNeighborhoodSurfaceTracesData E)
    (K : Geometry.SimplicialComplex ℝ E) : Prop := IsSubdivision d.R K

abbrev circleSpaceEq (d : ImageDerivedNeighborhoodSurfaceTracesData E) (J : Set E) : Prop :=
  d.L.space = J

abbrev surfaceSpaceEq₀ (d : ImageDerivedNeighborhoodSurfaceTracesData E) (S₀ : Set E) : Prop :=
  d.P₀.space = S₀

abbrev surfaceSpaceEq₁ (d : ImageDerivedNeighborhoodSurfaceTracesData E) (S₁ : Set E) : Prop :=
  d.P₁.space = S₁

abbrev surfaceSubcomplex₀ (d : ImageDerivedNeighborhoodSurfaceTracesData E) : Prop :=
  d.P₀.faces ⊆ d.R.faces

abbrev surfaceSubcomplex₁ (d : ImageDerivedNeighborhoodSurfaceTracesData E) : Prop :=
  d.P₁.faces ⊆ d.R.faces

abbrev circleSubcomplex₀ (d : ImageDerivedNeighborhoodSurfaceTracesData E) : Prop :=
  d.L.faces ⊆ d.P₀.faces

abbrev circleSubcomplex₁ (d : ImageDerivedNeighborhoodSurfaceTracesData E) : Prop :=
  d.L.faces ⊆ d.P₁.faces

open Classical in
abbrev surfaceTraceEq₀ (d : ImageDerivedNeighborhoodSurfaceTracesData E) (h : E → E)
    (N S₀ : Set E) : Prop :=
  h '' N ∩ h '' S₀ = h '' (derivedNeighborhood d.P₀ d.L).space

open Classical in
abbrev surfaceTraceEq₁ (d : ImageDerivedNeighborhoodSurfaceTracesData E) (h : E → E)
    (N S₁ : Set E) : Prop :=
  h '' N ∩ h '' S₁ = h '' (derivedNeighborhood d.P₁ d.L).space

end ImageDerivedNeighborhoodSurfaceTracesData

end DifferentialGeometry.Topology.PiecewiseLinear

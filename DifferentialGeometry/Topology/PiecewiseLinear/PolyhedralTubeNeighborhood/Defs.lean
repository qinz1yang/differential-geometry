/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure PolyhedralTubeNeighborhoodData where
  K : Geometry.SimplicialComplex ℝ E3
  h : E3 → E3
  N' : Set E3
  Ec : Finset E3 → Set E3
  Eint : Finset E3 → Set E3
  Ebd : Finset E3 → Set E3
  XK : Geometry.SimplicialComplex ℝ E3

namespace PolyhedralTubeNeighborhoodData

def facesFinite (d : PolyhedralTubeNeighborhoodData) : Prop := d.XK.faces.Finite

def isManifold (d : PolyhedralTubeNeighborhoodData) : Prop :=
  IsCombinatorialManifoldWithBoundary 3 d.XK

def isNeighborhood (d : PolyhedralTubeNeighborhoodData) : Prop :=
  d.XK.space ∈ nhdsSet (d.h '' d.K.space)

def subsetInterior (d : PolyhedralTubeNeighborhoodData) : Prop :=
  d.XK.space ⊆ interior d.N'

def rimDisjoint (d : PolyhedralTubeNeighborhoodData) : Prop :=
  ∀ e ∈ d.K.faces, e.card = 2 → Disjoint (d.Ebd e) d.XK.space

def crossing (d : PolyhedralTubeNeighborhoodData) : Prop :=
  ∀ e ∈ d.K.faces, e.card = 2 → ∀ x ∈ d.Ec e ∩ frontier d.XK.space,
    HasPLCrossingAt (d.Eint e) (frontier d.XK.space) x

end PolyhedralTubeNeighborhoodData

end DifferentialGeometry.Topology.PiecewiseLinear

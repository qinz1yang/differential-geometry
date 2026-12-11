/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalConfiguration
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron

@[expose] public section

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
  tube : Geometry.SimplicialComplex ℝ E3

namespace PolyhedralTubeNeighborhoodData

def facesFinite (d : PolyhedralTubeNeighborhoodData) : Prop := d.tube.faces.Finite

def isManifold (d : PolyhedralTubeNeighborhoodData) : Prop :=
  IsCombinatorialManifoldWithBoundary 3 d.tube

def isNeighborhood (d : PolyhedralTubeNeighborhoodData) : Prop :=
  d.tube.space ∈ nhdsSet (d.h '' d.K.space)

def subsetInterior (d : PolyhedralTubeNeighborhoodData) : Prop :=
  d.tube.space ⊆ interior d.N'

def rimDisjoint (d : PolyhedralTubeNeighborhoodData) : Prop :=
  ∀ e ∈ d.K.faces, e.card = 2 → Disjoint (d.Ebd e) d.tube.space

def crossing (d : PolyhedralTubeNeighborhoodData) : Prop :=
  ∀ e ∈ d.K.faces, e.card = 2 → ∀ x ∈ d.Ec e ∩ frontier d.tube.space,
    HasPLCrossingAt (d.Eint e) (frontier d.tube.space) x

end PolyhedralTubeNeighborhoodData

end DifferentialGeometry.Topology.PiecewiseLinear

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Vocabulary

def edgesAt (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3)) : Set (Finset (EuclideanSpace ℝ (Fin 3))) :=
  {e | e ∈ K.faces ∧ e.card = 2 ∧ v ∈ e}

structure IsPolyhedralTubeNeighborhood
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (N' : Set (EuclideanSpace ℝ (Fin 3)))
    (Ec Eint Ebd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (XK : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) : Prop where
  facesFinite : XK.faces.Finite
  isManifold : IsCombinatorialManifoldWithBoundary 3 XK
  isNeighborhood : XK.space ∈ nhdsSet (h '' K.space)
  subsetInterior : XK.space ⊆ interior N'
  rimDisjoint : ∀ e ∈ K.faces, e.card = 2 → Disjoint (Ebd e) XK.space
  crossing : ∀ e ∈ K.faces, e.card = 2 → ∀ x ∈ Ec e ∩ frontier XK.space,
    HasPLCrossingAt (Eint e) (frontier XK.space) x

namespace PolyhedralTubeNeighborhoodData

theorem toIsPolyhedralTubeNeighborhood (d : PolyhedralTubeNeighborhoodData)
    (hfacesFinite : d.facesFinite) (hisManifold : d.isManifold)
    (hisNeighborhood : d.isNeighborhood) (hsubsetInterior : d.subsetInterior)
    (hrimDisjoint : d.rimDisjoint) (hcrossing : d.crossing) :
    IsPolyhedralTubeNeighborhood d.K d.h d.N' d.Ec d.Eint d.Ebd d.tube :=
  ⟨hfacesFinite, hisManifold, hisNeighborhood, hsubsetInterior, hrimDisjoint, hcrossing⟩

end PolyhedralTubeNeighborhoodData

def HasSinglePolygonTraces (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Ec : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (X : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ e ∈ K.faces, e.card = 2 →
    IsPLSphere 1 (Ec e ∩ frontier X) ∧
    ∃ DJint : Set (EuclideanSpace ℝ (Fin 3)),
      IsTopologicalCellWithInterior 2 (Ec e ∩ X) DJint ∧
      (Ec e ∩ X) \ DJint = Ec e ∩ frontier X ∧ h (e.centroid ℝ id) ∈ DJint

open Classical in
def HasConnectedHandlePieces (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (Ec : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (Cpp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
    (X : Set (EuclideanSpace ℝ (Fin 3)))
    (AK : EuclideanSpace ℝ (Fin 3) → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :
    Prop :=
  IsConnected X ∧ IsConnected (frontier X) ∧
  ∀ v ∈ K.vertices,
    (AK v).faces.Finite ∧ (AK v).space = Cpp v ∩ frontier X ∧
    IsCombinatorialManifoldWithBoundary 2 (AK v) ∧ IsConnected (AK v).space ∧
    (boundaryComplex 2 (AK v)).space = ⋃ e ∈ edgesAt K v, Ec e ∩ frontier X

end Vocabulary

end DifferentialGeometry.Topology.PiecewiseLinear

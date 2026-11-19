/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorus

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure ParametrizedSolidTorusTransportData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  g : E → F
  N : Set E
  P : Geometry.SimplicialComplex ℝ E
  P' : Geometry.SimplicialComplex ℝ F
  f : (Fin 3 → ℝ) × ℝ → E
  f' : (Fin 3 → ℝ) × ℝ → F

namespace ParametrizedSolidTorusTransportData

def facesFinite (d : ParametrizedSolidTorusTransportData E F) : Prop := d.P.faces.Finite

def imageFacesFinite (d : ParametrizedSolidTorusTransportData E F) : Prop := d.P'.faces.Finite

def isCombinatorialManifoldWithBoundary (d : ParametrizedSolidTorusTransportData E F) : Prop :=
  IsCombinatorialManifoldWithBoundary 3 d.P

def imageIsCombinatorialManifoldWithBoundary (d : ParametrizedSolidTorusTransportData E F) : Prop :=
  IsCombinatorialManifoldWithBoundary 3 d.P'

def spaceEq (d : ParametrizedSolidTorusTransportData E F) : Prop := d.P.space = d.N

def imageSpaceEq (d : ParametrizedSolidTorusTransportData E F) : Prop := d.P'.space = d.g '' d.N

def spaceIsTopologicalSolidTorus (d : ParametrizedSolidTorusTransportData E F) : Prop :=
  IsTopologicalSolidTorus d.N

def imageIsTopologicalSolidTorus (d : ParametrizedSolidTorusTransportData E F) : Prop :=
  IsTopologicalSolidTorus (d.g '' d.N)

def isCylindricalDiagram (d : ParametrizedSolidTorusTransportData E F) : Prop :=
  IsCylindricalDiagram d.f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) d.N

def imageIsCylindricalDiagram (d : ParametrizedSolidTorusTransportData E F) : Prop :=
  IsCylindricalDiagram d.f' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (d.g '' d.N)

def parametrizationEqEnds (d : ParametrizedSolidTorusTransportData E F) : Prop :=
  ∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), d.f (x, 0) = d.f (x, 1)

def imageParametrizationEqEnds (d : ParametrizedSolidTorusTransportData E F) : Prop :=
  ∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), d.f' (x, 0) = d.f' (x, 1)

end ParametrizedSolidTorusTransportData

end DifferentialGeometry.Topology.PiecewiseLinear

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.NormalCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCarrier
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DoublePointCover
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchPreimage

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

structure NestedDiskReplacementCellData (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) (G : SingularTwoCell M) where
  J : Set (EuclideanSpace ℝ (Fin 2))
  T : Set (EuclideanSpace ℝ (Fin 2))
  Q : Set (EuclideanSpace ℝ (Fin 2))
  E : Set (EuclideanSpace ℝ (Fin 2))
  k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)

namespace NestedDiskReplacementCellData

def notBoundaryBranch (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) : Prop :=
  ¬ hD.singularSet.IsBoundaryBranch c

def sphereJ {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  IsPLSphere 1 d.J

def sphereT {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  IsPLSphere 1 d.T

def disjointJAndT {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  Disjoint d.J d.T

def branchPreimageEq {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  hD.branchPreimage c = d.J ∪ d.T

def ballQ {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  IsPLBall 2 d.Q

def frontierQ {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  frontier d.Q = d.J

def cleanQ {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  doublePointPreimage (⇑D) D.domain ∩ d.Q = d.J

def injOnQ {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  InjOn (⇑D) d.Q

def ballE {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  IsPLBall 2 d.E

def subsetInteriorE {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  d.E ⊆ interior D.domain

def frontierE {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  frontier d.E = d.T

def subsetInteriorQ {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  d.Q ⊆ interior d.E

def isPLHomeomorphOn {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  IsPLHomeomorphOn d.k d.E d.Q

def imageT {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  d.k '' d.T = d.J

def compatibleOnT {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  EqOn (⇑D) (⇑D ∘ d.k) d.T

def domainEq (D : SingularTwoCell M) (G : SingularTwoCell M) : Prop :=
  G.domain = D.domain

def eqOnOutsideE {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  EqOn (⇑G) (⇑D) (D.domain \ d.E)

def imageSubset (D : SingularTwoCell M) (G : SingularTwoCell M) : Prop :=
  ⇑G '' G.domain ⊆ ⇑D '' D.domain

def rangeBoundaryEq (D : SingularTwoCell M) (G : SingularTwoCell M) : Prop :=
  Set.range G.boundary = Set.range D.boundary

def imageInterBdM (G : SingularTwoCell M) (BdM : Set M) : Prop :=
  ⇑G '' G.domain ∩ BdM = Set.range G.boundary

def rangeBoundarySubset (G : SingularTwoCell M) (B : Set M) : Prop :=
  Set.range G.boundary ⊆ B

def locallyInjOn (G : SingularTwoCell M) : Prop :=
  ∀ x ∈ G.domain, ∃ W ∈ 𝓝[G.domain] x, InjOn (⇑G) W

def fibreEncardLeTwo (G : SingularTwoCell M) : Prop :=
  ∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2

def doublePointSetEq {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (d : NestedDiskReplacementCellData hD c G) : Prop :=
  doublePointSet (⇑G) G.domain = doublePointSet (⇑D) ((D.domain \ d.E) ∪ d.Q)

def doublePointSetSubset (D : SingularTwoCell M) (G : SingularTwoCell M) : Prop :=
  doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain

def disjointDoublePointSetBranchCarrier (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) (G : SingularTwoCell M) : Prop :=
  Disjoint (doublePointSet (⇑G) G.domain) (hD.singularSet.branchCarrier c)

def nonemptyNormalSingularCellData (G : SingularTwoCell M) (BdM B : Set M) : Prop :=
  Nonempty (NormalSingularCellData G BdM B)

end NestedDiskReplacementCellData

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear

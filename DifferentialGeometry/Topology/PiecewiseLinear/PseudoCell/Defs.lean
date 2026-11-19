/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.Connected.Separation
public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalConfiguration
public import DifferentialGeometry.Topology.PiecewiseLinear.DualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyPolyhedral
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def IsOpenTopologicalCell (n : ℕ) {X : Type*} [TopologicalSpace X] (U : Set X) : Prop :=
  Nonempty (U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

def IsTopologicalSphere (n : ℕ) {X : Type*} [TopologicalSpace X] (J : Set X) : Prop :=
  Nonempty (J ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure PseudoCellData where
  Ec : Set E3
  Eint : Set E3
  Ebd : Set E3
  P : E3

namespace PseudoCellData

def carrierEq (d : PseudoCellData) : Prop := d.Ec = d.Eint ∪ d.Ebd

def isOpenCell (d : PseudoCellData) : Prop := IsOpenTopologicalCell 2 d.Eint

def isSphere (d : PseudoCellData) : Prop := IsTopologicalSphere 1 d.Ebd

def disjointRim (d : PseudoCellData) : Prop := Disjoint d.Eint d.Ebd

def closureEq (d : PseudoCellData) : Prop := closure d.Eint = d.Eint ∪ d.Ebd

def centerMem (d : PseudoCellData) : Prop := d.P ∈ d.Eint

def regular (d : PseudoCellData) : Prop := IsLocallyPolyhedral (d.Eint \ {d.P})

end PseudoCellData

structure TubeData where
  K : Geometry.SimplicialComplex ℝ E3
  N : Set E3
  C : E3 → Set E3
  D : Finset E3 → Set E3
  Dbd : Finset E3 → Set E3
  h : E3 → E3
  N' : Set E3

namespace TubeData

def facesFinite (d : TubeData) : Prop := d.K.faces.Finite

def oneDimensional (d : TubeData) : Prop := ∀ s ∈ d.K.faces, s.card ≤ 2

def hasEdge (d : TubeData) : Prop := ∃ e ∈ d.K.faces, e.card = 2

def isNeighborhood (d : TubeData) : Prop := d.N ∈ nhdsSet d.K.space

def derivedModel (d : TubeData) : Prop :=
  ∃ A : Geometry.SimplicialComplex ℝ E3,
    A.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 A ∧ d.K.faces ⊆ A.faces ∧
      (∀ v ∈ d.K.vertices, d.C v = (graphDualCell A d.K v).space) ∧
      ∀ e ∈ d.K.faces, e.card = 2 → ∀ he : e ∈ A.faces, d.D e = (splittingDisk A e he).space

def dualBall (d : TubeData) : Prop := ∀ v ∈ d.K.vertices, IsPLBall 3 (d.C v)

def splitCell (d : TubeData) : Prop :=
  ∀ e ∈ d.K.faces, e.card = 2 →
    ∃ r : (Fin 3 → ℝ) → E3,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (d.D e) ∧
      d.Dbd e = r '' stdSimplexBoundary 2

def unionEq (d : TubeData) : Prop := d.N = ⋃ v ∈ d.K.vertices, d.C v

def splitProper (d : TubeData) : Prop :=
  ∀ e ∈ d.K.faces, e.card = 2 → d.D e ∩ frontier d.N = d.Dbd e

def splitSeparates (d : TubeData) : Prop :=
  ∀ u ∈ d.K.vertices, ∀ v ∈ d.K.vertices, u ≠ v →
    ({u, v} : Finset E3) ∈ d.K.faces →
    DifferentialGeometry.Topology.Separates
      (((↑) : interior (d.C u ∪ d.C v) → E3) ⁻¹' (d.D {u, v} \ d.Dbd {u, v}))
      (((↑) : interior (d.C u ∪ d.C v) → E3) ⁻¹' {u})
      (((↑) : interior (d.C u ∪ d.C v) → E3) ⁻¹' {v})

def freeFaceConnected (d : TubeData) : Prop :=
  ∀ v ∈ d.K.vertices,
    IsConnected ((frontier (d.C v) ∩ frontier d.N) \
      (⋃ e ∈ {e : Finset E3 | e ∈ d.K.faces ∧ e.card = 2 ∧ v ∈ e}, d.Dbd e))

def isEmbedding (d : TubeData) : Prop := Topology.IsEmbedding (d.N.domRestrict d.h)

def imageEq (d : TubeData) : Prop := d.N' = d.h '' d.N

end TubeData

structure TubeHandleData where
  tube : TubeData
  Ec : Finset E3 → Set E3
  Eint : Finset E3 → Set E3
  Ebd : Finset E3 → Set E3
  Cpp : E3 → Set E3

namespace TubeHandleData

def rimEq (d : TubeHandleData) : Prop :=
  ∀ e ∈ d.tube.K.faces, e.card = 2 → d.Ebd e = d.tube.h '' d.tube.Dbd e

def rimFrontier (d : TubeHandleData) : Prop :=
  ∀ e ∈ d.tube.K.faces, e.card = 2 → d.Ec e ∩ frontier d.tube.N' = d.Ebd e

def meetsGraph (d : TubeHandleData) : Prop :=
  ∀ e ∈ d.tube.K.faces, e.card = 2 →
    d.Ec e ∩ d.tube.h '' d.tube.K.space = {d.tube.h (e.centroid ℝ id)}

def pseudoCellDisjoint (d : TubeHandleData) : Prop :=
  ∀ e ∈ d.tube.K.faces, e.card = 2 → ∀ f ∈ d.tube.K.faces, f.card = 2 → e ≠ f →
    Disjoint (d.Ec e) (d.Ec f)

def oneVertex (d : TubeHandleData) : Prop :=
  ∀ v ∈ d.tube.K.vertices, d.Cpp v ∩ d.tube.h '' d.tube.K.vertices = {d.tube.h v}

def coversTube (d : TubeHandleData) : Prop :=
  d.tube.N' = ⋃ v ∈ d.tube.K.vertices, d.Cpp v

def componentClosure (d : TubeHandleData) : Prop :=
  ∀ v ∈ d.tube.K.vertices, d.Cpp v = closure (connectedComponentIn
    (d.tube.N' \ (⋃ e ∈ {e : Finset E3 | e ∈ d.tube.K.faces ∧ e.card = 2}, d.Ec e))
    (d.tube.h v))

def handleEdge (d : TubeHandleData) : Prop :=
  ∀ u ∈ d.tube.K.vertices, ∀ v ∈ d.tube.K.vertices, u ≠ v →
    ({u, v} : Finset E3) ∈ d.tube.K.faces → d.Cpp u ∩ d.Cpp v = d.Ec {u, v}

def handleNonEdge (d : TubeHandleData) : Prop :=
  ∀ u ∈ d.tube.K.vertices, ∀ v ∈ d.tube.K.vertices, u ≠ v →
    ({u, v} : Finset E3) ∉ d.tube.K.faces → d.Cpp u ∩ d.Cpp v = ∅

end TubeHandleData

structure CanonicalTowerData where
  φ : E3 → E3
  Pt : ℤ → E3
  Dp : ℤ → Set E3
  Dpint : ℤ → Set E3
  J : ℤ → Set E3
  A : ℤ → Set E3
  S : ℤ → Set E3
  T : ℤ → Set E3
  S'' : ℤ → Set E3
  T'' : ℤ → Set E3
  Dimg : Set E3
  Dbdimg : Set E3
  W : Set E3
  I : Set E3
  P' : E3

namespace CanonicalTowerData

def config (d : CanonicalTowerData) : Prop :=
  ∀ i : ℤ, IsCanonicalConfiguration (fun j : Fin 4 => d.Pt (i + ((j : ℕ) : ℤ)))
    (fun j : Fin 3 => d.Dp (i + ((j : ℕ) : ℤ))) (fun j : Fin 3 => d.Dpint (i + ((j : ℕ) : ℤ)))
    (fun j : Fin 4 => d.J (i + ((j : ℕ) : ℤ))) (fun j : Fin 3 => d.A (i + ((j : ℕ) : ℤ)))
    (fun j : Fin 3 => d.S (i + ((j : ℕ) : ℤ))) (fun j : Fin 3 => d.T (i + ((j : ℕ) : ℤ)))
    (⋃ j : Fin 3, d.S (i + ((j : ℕ) : ℤ))) d.φ (fun j : Fin 3 => d.S'' (i + ((j : ℕ) : ℤ)))
    (fun j : Fin 3 => d.T'' (i + ((j : ℕ) : ℤ)))

def apart (d : CanonicalTowerData) : Prop :=
  ∀ i k : ℤ, 2 ≤ |i - k| → Disjoint (d.φ '' d.S i) (d.φ '' d.S k)

def annuliEq (d : CanonicalTowerData) : Prop :=
  d.φ '' (⋃ i, d.A i) = d.Dimg \ (d.Dbdimg ∪ {d.P'})

def subsetW (d : CanonicalTowerData) : Prop := ∀ i, d.φ '' d.S i ⊆ d.W

def subsetInterior (d : CanonicalTowerData) : Prop := ∀ i, d.φ '' d.S i ⊆ d.I

def centerMemInterior (d : CanonicalTowerData) : Prop := d.P' ∈ d.I

def closureLower (d : CanonicalTowerData) : Prop := ∀ m : ℤ,
  closure (⋃ i, ⋃ (_ : i ≤ m), d.φ '' d.S i) = (⋃ i, ⋃ (_ : i ≤ m), d.φ '' d.S i) ∪ {d.P'}

def closureUpper (d : CanonicalTowerData) : Prop := ∀ m : ℤ,
  closure (⋃ i, ⋃ (_ : m ≤ i), d.φ '' d.S i) = (⋃ i, ⋃ (_ : m ≤ i), d.φ '' d.S i) ∪ d.Dbdimg

def locallyFinite (d : CanonicalTowerData) : Prop :=
  ∀ x ∈ d.I, x ≠ d.P' → ∃ U ∈ 𝓝 x, {i | (d.φ '' d.S i ∩ U).Nonempty}.Finite

end CanonicalTowerData

end DifferentialGeometry.Topology.PiecewiseLinear

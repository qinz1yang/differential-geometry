/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialSolidTorus
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.MoiseChain
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorus

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

@[expose] def IsTopologicalCellWithInterior (n : ℕ) {X : Type*} [TopologicalSpace X] (C I : Set X) :
    Prop :=
  ∃ φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ C,
    I = Subtype.val '' (φ '' {q | ‖(q : EuclideanSpace ℝ (Fin n))‖ < 1})

theorem IsTopologicalCellWithInterior.isTopologicalCell {n : ℕ} {X : Type*} [TopologicalSpace X]
    {C I : Set X} (h : IsTopologicalCellWithInterior n C I) : IsTopologicalCell n C :=
  ⟨h.choose.symm⟩

@[expose] def revolutionOf (X : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ q ∈ X, q 2 = 0 ∧ 0 ≤ q 0 ∧ q 1 = p 1 ∧ q 0 ^ 2 = p 0 ^ 2 + p 2 ^ 2}

structure PlanarCellChainData where
  P : Fin 4 → E3
  D : Fin 3 → Set E3
  Dint : Fin 3 → Set E3

namespace PlanarCellChainData

@[expose] def halfPlane (d : PlanarCellChainData) : Prop :=
  ∀ j, ∀ p ∈ d.D j, p 2 = 0 ∧ 0 < p 0

@[expose] def cell (d : PlanarCellChainData) : Prop :=
  ∀ j, IsTopologicalCellWithInterior 2 (d.D j) (d.Dint j)

@[expose] def interiorSubset (d : PlanarCellChainData) : Prop :=
  ∀ j, d.Dint j ⊆ d.D j

@[expose] def segmentSubset (d : PlanarCellChainData) : Prop :=
  ∀ j : Fin 3, segment ℝ (d.P j.castSucc) (d.P j.succ) ⊆ d.Dint j

@[expose] def consecutiveNe (d : PlanarCellChainData) : Prop :=
  ∀ j : Fin 3, d.P j.castSucc ≠ d.P j.succ

@[expose] def overlap (d : PlanarCellChainData) : Prop :=
  ∀ j : Fin 2, IsTopologicalCell 2 (d.D j.castSucc ∩ d.D j.succ)

@[expose] def apart (d : PlanarCellChainData) : Prop :=
  d.D 0 ∩ d.D 2 = ∅

end PlanarCellChainData

structure RevolvedTorusChainData where
  chain : PlanarCellChainData
  J : Fin 4 → Set E3
  A : Fin 3 → Set E3
  S : Fin 3 → Set E3
  T : Fin 3 → Set E3

namespace RevolvedTorusChainData

@[expose] def circleEq (d : RevolvedTorusChainData) : Prop :=
  ∀ j, d.J j = revolutionOf {d.chain.P j}

@[expose] def annulusEq (d : RevolvedTorusChainData) : Prop :=
  ∀ j : Fin 3, d.A j = revolutionOf (segment ℝ (d.chain.P j.castSucc) (d.chain.P j.succ))

@[expose] def solidEq (d : RevolvedTorusChainData) : Prop :=
  ∀ j, d.S j = revolutionOf (d.chain.D j)

@[expose] def isSolidTorus (d : RevolvedTorusChainData) : Prop :=
  ∀ j, IsTopologicalSolidTorus (d.S j)

@[expose] def boundaryEq (d : RevolvedTorusChainData) : Prop :=
  ∀ j, d.T j = frontier (d.S j)

@[expose] def annulusSubset (d : RevolvedTorusChainData) : Prop :=
  ∀ j, d.A j ⊆ interior (d.S j)

end RevolvedTorusChainData

structure CanonicalConfigurationData where
  base : RevolvedTorusChainData
  N : Set E3
  h : E3 → E3
  S'' : Fin 3 → Set E3
  T'' : Fin 3 → Set E3

namespace CanonicalConfigurationData

@[expose] def unionEq (d : CanonicalConfigurationData) : Prop :=
  d.N = ⋃ j, d.base.S j

@[expose] def isEmbedding (d : CanonicalConfigurationData) : Prop :=
  Topology.IsEmbedding (d.N.domRestrict d.h)

@[expose] def isPolyhedralSolidTorus (d : CanonicalConfigurationData) : Prop :=
  ∀ j, IsCombinatorialSolidTorus (d.S'' j)

@[expose] def boundaryEq (d : CanonicalConfigurationData) : Prop :=
  ∀ j, d.T'' j = frontier (d.S'' j)

@[expose] def annulusImageSubset (d : CanonicalConfigurationData) : Prop :=
  ∀ j, d.h '' d.base.A j ⊆ interior (d.S'' j)

@[expose] def innerSubset (d : CanonicalConfigurationData) : Prop :=
  ∀ j, d.S'' j ⊆ interior (d.h '' d.base.S j)

@[expose] def crossing (d : CanonicalConfigurationData) : Prop :=
  ∀ j : Fin 2, ∀ x ∈ d.T'' j.castSucc ∩ d.T'' j.succ,
    HasPLCrossingAt (d.T'' j.castSucc) (d.T'' j.succ) x

@[expose] def polygons (d : CanonicalConfigurationData) : Prop :=
  ∀ j : Fin 2, ∃ (ι : Type) (_ : Finite ι) (G : ι → Set E3),
    (∀ i, IsPLSphere 1 (G i)) ∧ (Pairwise fun i i' => Disjoint (G i) (G i')) ∧
      d.T'' j.castSucc ∩ d.T'' j.succ = ⋃ i, G i

end CanonicalConfigurationData

end DifferentialGeometry.Topology.PiecewiseLinear

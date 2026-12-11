/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Homotopy.DeformationRetract
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary

@[expose] public section

open DifferentialGeometry.Topology.Homotopy

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
noncomputable def derivedNeighborhoodExhaustionAmbient {m : ℕ}
    (A L : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  ⋃ i, (@derivedNeighborhood _ _ _ (Classical.decEq _) (A i) (L i)).space

open Classical in
noncomputable def derivedNeighborhoodExhaustionCore {m : ℕ}
    (A L : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) :
    Set (derivedNeighborhoodExhaustionAmbient A L) :=
  deformationRetractExhaustionCore (fun i => (L i).space)
    (fun i => (@derivedNeighborhood _ _ _ (Classical.decEq _) (A i) (L i)).space)

structure EuclideanComplexSequence where
  m : ℕ
  A : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))

namespace EuclideanComplexSequence

variable (S : EuclideanComplexSequence)

abbrev facesFinite : Prop :=
  ∀ i, (S.A i).faces.Finite

abbrev isManifold (n : ℕ) : Prop :=
  ∀ i, IsCombinatorialManifoldWithBoundary n (S.A i)

abbrev monotoneFaces : Prop :=
  Monotone (fun i => (S.A i).faces)

end EuclideanComplexSequence

structure DerivedNeighborhoodExhaustion extends EuclideanComplexSequence where
  L : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))

namespace DerivedNeighborhoodExhaustion

variable (d : DerivedNeighborhoodExhaustion)

abbrev graphFacesSubset : Prop :=
  ∀ i, (d.L i).faces ⊆ (d.A i).faces

abbrev graphOneDimensional : Prop :=
  ∀ i s, s ∈ (d.L i).faces → s.card ≤ 2

open Classical in
abbrev derivedNeighborhoodIsManifold (n : ℕ) : Prop :=
  ∀ i, IsCombinatorialManifoldWithBoundary n
    (@derivedNeighborhood _ _ _ (Classical.decEq _) (d.A i) (d.L i))

abbrev monotoneGraphFaces : Prop :=
  Monotone (fun i => (d.L i).faces)

abbrev graphRestrict : Prop :=
  ∀ {i j}, i ≤ j → ∀ s ∈ (d.A i).faces, s ∈ (d.L j).faces → s ∈ (d.L i).faces

open Classical in
abbrev nextStageMemNhdsWithin : Prop :=
  ∀ i {x : EuclideanSpace ℝ (Fin d.m)},
    x ∈ (@derivedNeighborhood _ _ _ (Classical.decEq _) (d.A i) (d.L i)).space →
      (@derivedNeighborhood _ _ _ (Classical.decEq _) (d.A (i + 1)) (d.L (i + 1))).space ∈
        nhdsWithin x (derivedNeighborhoodExhaustionAmbient d.A d.L)

end DerivedNeighborhoodExhaustion

end DifferentialGeometry.Topology.PiecewiseLinear

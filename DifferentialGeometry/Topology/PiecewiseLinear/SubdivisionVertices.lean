/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Geometry.Manifold.HasGroupoid
public import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isSubdivision_forall_singleton_mem [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {ι : Type*} [Finite ι] (x : ι → E)
    (hx : ∀ i, x i ∈ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      K'.space = K.space ∧ ∀ i, ({x i} : Finset E) ∈ K'.faces := by
  have hpoly : ∀ i, IsPolyhedron ({x i} : Set E) := fun i => by
    have hsub : Subsingleton {u // u ∈ ({x i} : Finset E)} :=
      ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.2).trans
        (Finset.mem_singleton.mp b.2).symm)⟩
    simpa only [Finset.coe_singleton, convexHull_singleton] using
      isPolyhedron_convexHull_of_affineIndependent ({x i} : Finset E)
        (affineIndependent_of_subsingleton ℝ _)
  obtain ⟨K', hsub, hfin, hunion⟩ := exists_isSubdivision_subcomplexes (J := ι) K
    (fun i => ({x i} : Set E)) hpoly fun i => singleton_subset_iff.mpr (hx i)
  refine ⟨K', hsub, hfin, hsub.space_eq, fun i => ?_⟩
  obtain ⟨s, ⟨hs, hsx⟩, -⟩ := mem_iUnion₂.mp ((hunion i).subset rfl)
  have hmem : ∀ w ∈ s, w = x i := fun w hw =>
    Set.mem_singleton_iff.mp (hsx (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)))
  obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces hs
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem v hv ▸ hv, hmem⟩ ▸ hs

end DifferentialGeometry.Topology.PiecewiseLinear

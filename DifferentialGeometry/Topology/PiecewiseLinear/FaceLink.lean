/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import DifferentialGeometry.Topology.SimplicialComplex.GeometricLink
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Separation.Connected

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : Geometry.SimplicialComplex ℝ E)

theorem mem_geometricLink_faces_iff {s t : Finset E} :
    t ∈ (SimplicialComplex.geometricLink K s).faces ↔
      t.Nonempty ∧ Disjoint s t ∧ s ∪ t ∈ K.faces := Iff.rfl

theorem geometricLink_faces_subset (s : Finset E) :
    (SimplicialComplex.geometricLink K s).faces ⊆ K.faces :=
  SimplicialComplex.geometricLink_le K s

theorem geometricLink_empty : SimplicialComplex.geometricLink K ∅ = K := by
  ext t
  rw [mem_geometricLink_faces_iff, Finset.empty_union]
  exact ⟨fun h => h.2.2, fun h => ⟨K.nonempty_of_mem_faces h, Finset.disjoint_empty_left t, h⟩⟩

theorem geometricLink_insert {v : E} {s : Finset E} (hv : v ∉ s) :
    SimplicialComplex.geometricLink K (insert v s) =
      SimplicialComplex.geometricLink (SimplicialComplex.geometricLink K {v}) s := by
  ext t
  rw [mem_geometricLink_faces_iff, mem_geometricLink_faces_iff,
    SimplicialComplex.mem_geometricLink_singleton]
  constructor
  · rintro ⟨hne, hdisj, hmem⟩
    have hvt : v ∉ t := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v s)
    refine ⟨hne, hdisj.mono_left (Finset.subset_insert v s), hne.mono Finset.subset_union_right,
      ?_, ?_⟩
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hv h
      · exact hvt h
    · rwa [Finset.insert_union] at hmem
  · rintro ⟨hne, hdisj, -, hvst, hmem⟩
    refine ⟨hne, ?_, ?_⟩
    · rw [Finset.disjoint_insert_left]
      exact ⟨fun h => hvst (Finset.mem_union_right s h), hdisj⟩
    · rwa [Finset.insert_union]

theorem mem_geometricLink_of_subset_of_mem {s t : Finset E} (hst : Disjoint s t)
    (hne : t.Nonempty) (h : s ∪ t ∈ K.faces) :
    t ∈ (SimplicialComplex.geometricLink K s).faces := ⟨hne, hst, h⟩

theorem union_mem_of_mem_geometricLink {s t : Finset E}
    (h : t ∈ (SimplicialComplex.geometricLink K s).faces) : s ∪ t ∈ K.faces := h.2.2

theorem mem_faces_of_mem_geometricLink {s t : Finset E} (hs : s.Nonempty)
    (h : t ∈ (SimplicialComplex.geometricLink K s).faces) : s ∈ K.faces :=
  K.down_closed h.2.2 Finset.subset_union_left hs

end DifferentialGeometry.Topology.PiecewiseLinear

section LinkUnionSection

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem geometricLink_space_subset_union_of_faces_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (R M N : Geometry.SimplicialComplex ℝ E) {q : E}
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces) :
    (SimplicialComplex.geometricLink R {q}).space ⊆
      (SimplicialComplex.geometricLink M {q}).space ∪
        (SimplicialComplex.geometricLink N {q}).space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ :=
    (SimplicialComplex.geometricLink R {q}).mem_space_iff.mp hx
  obtain ⟨hsne, hqs, hqsu⟩ :=
    (mem_geometricLink_faces_iff R).mp hs
  rcases hcover (insert q s) hqsu with hM | hN
  · exact Or.inl ((SimplicialComplex.geometricLink M {q}).convexHull_subset_space
      ((mem_geometricLink_faces_iff M).mpr ⟨hsne, hqs, hM⟩) hxs)
  · exact Or.inr ((SimplicialComplex.geometricLink N {q}).convexHull_subset_space
      ((mem_geometricLink_faces_iff N).mpr ⟨hsne, hqs, hN⟩) hxs)

theorem geometricLink_section_encard_le_two_of_faces_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (R M N : Geometry.SimplicialComplex ℝ E) {q : E}
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces)
    (f : E → ℝ)
    (hM : ((SimplicialComplex.geometricLink M {q}).space ∩
      {x | f x = f q}).Subsingleton)
    (hN : ((SimplicialComplex.geometricLink N {q}).space ∩
      {x | f x = f q}).Subsingleton) :
    ((SimplicialComplex.geometricLink R {q}).space ∩
      {x | f x = f q}).encard ≤ 2 := by
  let A := (SimplicialComplex.geometricLink M {q}).space ∩ {x | f x = f q}
  let B := (SimplicialComplex.geometricLink N {q}).space ∩ {x | f x = f q}
  have hsub : (SimplicialComplex.geometricLink R {q}).space ∩
      {x | f x = f q} ⊆ A ∪ B := by
    rintro x ⟨hx, hfx⟩
    rcases geometricLink_space_subset_union_of_faces_cover R M N hcover hx with hxM | hxN
    · exact Or.inl ⟨hxM, hfx⟩
    · exact Or.inr ⟨hxN, hfx⟩
  calc
    ((SimplicialComplex.geometricLink R {q}).space ∩
        {x | f x = f q}).encard ≤ (A ∪ B).encard := encard_mono hsub
    _ ≤ A.encard + B.encard := encard_union_le A B
    _ ≤ 1 + 1 := add_le_add
      (encard_le_one_iff_subsingleton.mpr hM)
      (encard_le_one_iff_subsingleton.mpr hN)
    _ = 2 := by norm_num

end DifferentialGeometry.Topology.PiecewiseLinear

end LinkUnionSection

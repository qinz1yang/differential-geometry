/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Topology.Subpath
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.MobiusEmbedding
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCutting

set_option autoImplicit false

open Set Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem subset_or_disjoint {K L R S : Set E} (hRc : IsClosed R)
    (hopen : ∀ x ∈ R \ L, R ∈ 𝓝[K] x)
    (hS : IsPreconnected S) (hSK : S ⊆ K) (hSL : Disjoint S L) :
    S ⊆ R ∨ Disjoint S R :=
  subset_or_disjoint_of_closed_mem_nhdsWithin hRc hopen hS hSK hSL

end

open Classical in
theorem exists_side_ball_pair
    {K L R : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hRK : R.space ⊆ K.space)
    (hopen : ∀ x ∈ R.space \ L.space, R.space ∈ 𝓝[K.space] x)
    (hdense : ∀ p ∈ L.space ∩ R.space, p ∈ closure (R.space \ L.space))
    (hone : ∀ p ∈ L.space ∩ R.space, p ∈ closure (K.space \ R.space))
    {p : E} (hp : p ∈ L.space ∩ R.space) :
    ∃ C D : Set E, IsPLBall 3 C ∧ IsPLBall 3 D ∧ C ⊆ R.space ∧ C ∈ 𝓝[R.space] p ∧
      D ⊆ K.space ∧ p ∈ C ∩ D ∧ IsPLBall 2 (C ∩ D) ∧
      ∃ N ∈ 𝓝[K.space] p, L.space ∩ N ⊆ C :=
  exists_isPLBall_pair_of_oneSided hK hL hLK hB hRK hopen hdense hone hp

open Classical in
theorem isCombinatorialManifoldWithBoundary_of_oneSided
    {K L R : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hRK : R.space ⊆ K.space)
    (hopen : ∀ x ∈ R.space \ L.space, R.space ∈ 𝓝[K.space] x)
    (hdense : ∀ p ∈ L.space ∩ R.space, p ∈ closure (R.space \ L.space))
    (hone : ∀ p ∈ L.space ∩ R.space, p ∈ closure (K.space \ R.space)) :
    IsCombinatorialManifoldWithBoundary 3 R ∧
      (boundaryComplex 3 R).space = (L.space ∩ R.space) ∪ (R.space ∩ (boundaryComplex 3 K).space) :=
  _root_.DifferentialGeometry.Topology.PiecewiseLinear.isCombinatorialManifoldWithBoundary_of_oneSided hK hL hLK hB hRK hopen hdense hone

open Classical in
theorem isPolyhedron_of_clopen_sdiff
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hLK : L.space ⊆ K.space) {W : Set E} (hWK : W ⊆ K.space) (hWc : IsClosed W)
    (hopen : ∀ x ∈ W \ L.space, W ∈ 𝓝[K.space] x)
    (hdense : ∀ p ∈ L.space ∩ W, p ∈ closure (W \ L.space)) : IsPolyhedron W :=
  _root_.DifferentialGeometry.Topology.PiecewiseLinear.isPolyhedron_of_clopen_sdiff hLK hWK hWc hopen hdense

open Classical in
theorem exists_manifold_of_oneSided
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    {W : Set E} (hWK : W ⊆ K.space) (hWc : IsClosed W)
    (hopen : ∀ x ∈ W \ L.space, W ∈ 𝓝[K.space] x)
    (hdense : ∀ p ∈ L.space ∩ W, p ∈ closure (W \ L.space))
    (hone : ∀ p ∈ L.space ∩ W, p ∈ closure (K.space \ W)) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hfin : R.faces.Finite),
      letI := hfin.to_subtype
      R.space = W ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      (boundaryComplex 3 R).space = (L.space ∩ W) ∪ (W ∩ (boundaryComplex 3 K).space) ∧
      (IsOrientable 3 K → IsOrientable 3 R) :=
  exists_cutManifold hK hL hLK hB hWK hWc hopen hdense hone

end DifferentialGeometry.RicciFlow.LongTime

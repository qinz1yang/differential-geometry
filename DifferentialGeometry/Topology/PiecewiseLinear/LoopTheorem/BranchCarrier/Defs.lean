/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.NormalCell

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace NormalSingularSetTriangulation

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM : Set M}

def branchVertices (T : NormalSingularSetTriangulation D BdM) (c : T.Branch) :
    Set (EuclideanSpace ℝ (Fin T.piece.ambientDim)) :=
  ((↑) : T.complex.vertices → EuclideanSpace ℝ (Fin T.piece.ambientDim)) '' c.supp

def branchComplex (T : NormalSingularSetTriangulation D BdM) (c : T.Branch) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T.piece.ambientDim)) where
  faces := {s ∈ T.complex.faces | (s : Set _) ⊆ T.branchVertices c}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hsc⟩
    refine ⟨T.complex.nonempty_of_mem_faces hs,
      fun t hts ht => ⟨T.complex.down_closed hs hts ht, ?_⟩⟩
    exact (Finset.coe_subset.mpr hts).trans hsc
  indep hs := T.complex.indep hs.1
  inter_subset_convexHull hs ht := T.complex.inter_subset_convexHull hs.1 ht.1

theorem branchComplex_faces_subset
    (T : NormalSingularSetTriangulation D BdM) (c : T.Branch) :
    (T.branchComplex c).faces ⊆ T.complex.faces :=
  fun _ hs => hs.1

def branchVertex (T : NormalSingularSetTriangulation D BdM) (c : T.Branch)
    (v : c.supp) : (T.branchComplex c).vertices := by
  refine ⟨v.1, v.1.2, ?_⟩
  intro x hx
  have hxv : x = (v.1 : EuclideanSpace ℝ (Fin T.piece.ambientDim)) := by simpa using hx
  subst x
  exact ⟨v.1, v.2, rfl⟩

noncomputable def connectedComponentNeighborEquiv
    (T : NormalSingularSetTriangulation D BdM) (c : T.Branch) (v : c.supp) :
    c.toSimpleGraph.neighborSet v ≃
      (SimplicialComplex.edgeGraph T.complex).neighborSet v.1 where
  toFun w := ⟨w.1.1, w.2⟩
  invFun w :=
    ⟨⟨w.1, c.mem_supp_of_adj_mem_supp v.2 w.2⟩, w.2⟩
  left_inv w := Subtype.ext (Subtype.ext (rfl : w.1.1 = w.1.1))
  right_inv w := Subtype.ext (rfl : w.1 = w.1)

def branchCarrier (T : NormalSingularSetTriangulation D BdM) (c : T.Branch) : Set M :=
  T.piece.piece.map '' (T.branchComplex c).space

open Classical in
noncomputable def branchPieceIn
    (T : NormalSingularSetTriangulation D BdM) (c : T.Branch) :
    PLPieceIn (EuclideanSpace ℝ (Fin T.piece.ambientDim)) 3 M (T.branchCarrier c) :=
  T.piece.piece.restrict (T.branchComplex c)
    ((T.branchComplex_faces_subset c).trans T.faces_subset)

def branchSet (T : NormalSingularSetTriangulation D BdM) (c : T.Branch) :
    Set (doublePointSet D D.domain) :=
  ((↑) : doublePointSet D D.domain → M) ⁻¹' T.branchCarrier c

end NormalSingularSetTriangulation

end DifferentialGeometry.Topology.PiecewiseLinear

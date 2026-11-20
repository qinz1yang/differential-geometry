module

public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.SimplicialComplex.GeometricLink

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
def IsCombinatorialManifoldWithBoundary : ℕ → Geometry.SimplicialComplex ℝ E → Prop
  | 0, K => ∀ v, {v} ∈ K.faces → (SimplicialComplex.geometricLink K {v}).faces = ∅
  | n + 1, K => ∀ v, {v} ∈ K.faces → IsPLSphere n (SimplicialComplex.geometricLink K {v}).space ∨
      IsPLBall n (SimplicialComplex.geometricLink K {v}).space

section Boundary

variable [DecidableEq E] (n : ℕ) (K : Geometry.SimplicialComplex ℝ E)

def boundaryFaces : Set (Finset E) :=
  {s | s ∈ K.faces ∧ ∃ t ∈ K.faces, s ⊆ t ∧ t.card ≤ n ∧
    IsPLBall (n - t.card) (SimplicialComplex.geometricLink K t).space}

def boundaryComplex : Geometry.SimplicialComplex ℝ E where
  faces := boundaryFaces n K
  isRelLowerSet_faces := by
    rintro s ⟨hs, t, ht, hst, htn, hball⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun u hus hu =>
      ⟨K.down_closed hs hus hu, t, ht, hus.trans hst, htn, hball⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

theorem mem_boundaryComplex_faces_iff {s : Finset E} :
    s ∈ (boundaryComplex n K).faces ↔ s ∈ K.faces ∧ ∃ t ∈ K.faces, s ⊆ t ∧ t.card ≤ n ∧
      IsPLBall (n - t.card) (SimplicialComplex.geometricLink K t).space := Iff.rfl

end Boundary

end DifferentialGeometry.Topology.PiecewiseLinear

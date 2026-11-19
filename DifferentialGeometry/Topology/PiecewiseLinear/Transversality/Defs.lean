module

public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

structure CrossesSurfaceData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F M : Set E) (P : E) where
  n : ℕ
  G : Fin n → Set E

namespace CrossesSurfaceData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F M : Set E} {P : E}

def isPLSpheres (d : CrossesSurfaceData F M P) : Prop :=
  ∀ i, IsPLSphere 1 (d.G i)

def pairwiseDisjoint (d : CrossesSurfaceData F M P) : Prop :=
  Pairwise (fun i j => Disjoint (d.G i) (d.G j))

def unionEq (d : CrossesSurfaceData F M P) : Prop :=
  F ∩ M = ⋃ i, d.G i

def subsetSdiff (d : CrossesSurfaceData F M P) : Prop :=
  (⋃ i, d.G i) ⊆ M \ {P}

end CrossesSurfaceData

def CrossesAtEveryPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F M : Set E) : Prop :=
  ∀ x ∈ F ∩ M, HasPLCrossingAt F M x

end DifferentialGeometry.Topology.PiecewiseLinear

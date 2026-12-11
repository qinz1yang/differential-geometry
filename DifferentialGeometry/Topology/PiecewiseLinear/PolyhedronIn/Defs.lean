module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

abbrev PolyhedronIn (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (P : Set X) : Type u :=
  PLPiece n X P

def IsPolyhedralBall (m : ℕ) (P : Set X) : Prop :=
  ∃ T : PLPiece n X P, IsPLBall m T.piece.complex.space

def IsPolyhedralSphere (m : ℕ) (P : Set X) : Prop :=
  ∃ T : PLPiece n X P, IsPLSphere m T.piece.complex.space

end DifferentialGeometry.Topology.PiecewiseLinear

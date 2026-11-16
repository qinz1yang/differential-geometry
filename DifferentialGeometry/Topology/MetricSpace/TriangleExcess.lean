module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.MetricSpace

variable {X : Type*} [MetricSpace X]

theorem prefix_excess_le (q a b u v : X)
    (hu : dist q u + dist u a = dist q a)
    (hv : dist q v + dist v b = dist q b) :
    0 ≤ dist q u + dist q v - dist u v ∧
      dist q u + dist q v - dist u v ≤ dist q a + dist q b - dist a b := by
  have htri := dist_triangle u q v
  have h1 := dist_triangle a u b
  have h2 := dist_triangle u v b
  rw [dist_comm u q] at htri
  rw [dist_comm a u] at h1
  constructor <;> linarith

theorem prefix_excess_le_right (q a b v : X)
    (hv : dist q v + dist v b = dist q b) :
    0 ≤ dist q a + dist q v - dist a v ∧
      dist q a + dist q v - dist a v ≤ dist q a + dist q b - dist a b :=
  prefix_excess_le q a b a v (by simp) hv

end DifferentialGeometry.Topology.MetricSpace

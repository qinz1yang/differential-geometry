module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

universe v w

namespace DifferentialGeometry.Topology.Combinatorics

theorem perm_flatten_map_append_replicate {ι : Type w} {α : Type v} (x : α) (B : ι → List α)
    (c : ι → ℕ) (l : List ι) :
    ((l.map fun i => B i ++ List.replicate (c i) x).flatten).Perm
      ((l.map B).flatten ++ List.replicate (l.map c).sum x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.replicate_add,
      List.append_assoc]
    refine List.Perm.append_left (B a) ?_
    refine (List.Perm.append_left (List.replicate (c a) x) ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

end DifferentialGeometry.Topology.Combinatorics

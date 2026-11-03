module

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace DifferentialGeometry.Topology

theorem exists_unique_finite_reverse_chain {n : Nat} {X : Fin (n + 1) → Type*}
    (f : ∀ j : Fin n, X j.succ → X j.castSucc) (terminal : X (Fin.last n)) :
    ExistsUnique (fun c : (j : Fin (n + 1)) → X j =>
      c (Fin.last n) = terminal ∧ ∀ j : Fin n, c j.castSucc = f j (c j.succ)) := by
  let c : (j : Fin (n + 1)) → X j :=
    Fin.reverseInduction terminal fun j => f j
  have hlast : c (Fin.last n) = terminal := by
    simp [c]
  have hstep : ∀ j : Fin n, c j.castSucc = f j (c j.succ) := by
    intro j
    simp [c]
  refine ⟨c, ⟨hlast, hstep⟩, ?_⟩
  intro d hd
  funext j
  induction j using Fin.reverseInduction with
  | last => exact hd.1.trans hlast.symm
  | cast j ih =>
    rw [hd.2 j, ih]
    exact (hstep j).symm

end DifferentialGeometry.Topology

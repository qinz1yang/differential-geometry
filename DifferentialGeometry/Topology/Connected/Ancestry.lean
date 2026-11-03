module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace DifferentialGeometry.Topology

def finiteAncestorChain {n : ℕ} {C : Fin (n + 1) → Type*}
    (p : ∀ i : Fin n, C i.succ → C i.castSucc) (terminal : C (Fin.last n)) :
    (i : Fin (n + 1)) → C i :=
  Fin.reverseInduction terminal fun i c => p i c


@[simp] theorem finiteAncestorChain_terminal {n : ℕ} {C : Fin (n + 1) → Type*}
    (p : ∀ i : Fin n, C i.succ → C i.castSucc) (terminal : C (Fin.last n)) :
    finiteAncestorChain p terminal (Fin.last n) = terminal := by
  simp only [finiteAncestorChain, Fin.reverseInduction_last]

theorem finiteAncestorChain_parent_eq {n : ℕ} {C : Fin (n + 1) → Type*}
    (p : ∀ i : Fin n, C i.succ → C i.castSucc) (terminal : C (Fin.last n))
    (i : Fin n) :
    finiteAncestorChain p terminal i.castSucc =
      p i (finiteAncestorChain p terminal i.succ) := by
  simp only [finiteAncestorChain, Fin.reverseInduction_castSucc]

theorem finiteAncestorChain_natural {n : ℕ} {C D : Fin (n + 1) → Type*}
    (p : ∀ i : Fin n, C i.succ → C i.castSucc)
    (p' : ∀ i : Fin n, D i.succ → D i.castSucc)
    (e : ∀ i, C i → D i)
    (he : ∀ (i : Fin n) (c : C i.succ), e i.castSucc (p i c) = p' i (e i.succ c))
    (c : C (Fin.last n)) :
    ∀ i, e i (finiteAncestorChain p c i) =
      finiteAncestorChain p' (e (Fin.last n) c) i := by
  intro i
  induction i using Fin.reverseInduction with
  | last => simp only [finiteAncestorChain, Fin.reverseInduction_last]
  | cast i ih =>
      simp only [finiteAncestorChain, Fin.reverseInduction_castSucc]
      rw [he i]
      simpa only [finiteAncestorChain] using congrArg (p' i) ih

end DifferentialGeometry.Topology

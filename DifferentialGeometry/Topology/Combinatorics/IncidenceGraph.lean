module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Sym.Sym2

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology.Combinatorics

universe v w

def incidenceGraph {V : Type v} {I : Type w} (ends : I → Sym2 V) : _root_.SimpleGraph V :=
  _root_.SimpleGraph.fromRel fun a b => ∃ i, ends i = s(a, b)

def cycleRank (V : Type v) (I : Type w) : ℕ := Nat.card I + 1 - Nat.card V

theorem card_le_card_add_one {V : Type v} {I : Type w} [Finite I] (ends : I → Sym2 V)
    (hconn : (incidenceGraph ends).Connected) : Nat.card V ≤ Nat.card I + 1 := by
  classical
  have hsub : (incidenceGraph ends).edgeSet ⊆ Set.range ends := by
    rintro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [incidenceGraph, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
      rcases he with ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩
      · exact ⟨i, hi⟩
      · exact ⟨i, hi.trans Sym2.eq_swap⟩
  have h1 : Nat.card (incidenceGraph ends).edgeSet ≤ Nat.card (Set.range ends) :=
    Nat.card_le_card_of_injective _ (Set.inclusion_injective hsub)
  have h2 : Nat.card (Set.range ends) ≤ Nat.card I := by
    refine Nat.card_le_card_of_surjective
      (fun i : I => (⟨ends i, ⟨i, rfl⟩⟩ : Set.range ends)) ?_
    rintro ⟨y, i, rfl⟩
    exact ⟨i, rfl⟩
  have h3 : Nat.card V ≤ Nat.card (incidenceGraph ends).edgeSet + 1 :=
    hconn.card_vert_le_card_edgeSet_add_one
  omega

theorem cycleRank_add_card {V : Type v} {I : Type w} [Finite I] (ends : I → Sym2 V)
    (hconn : (incidenceGraph ends).Connected) :
    cycleRank V I + Nat.card V = Nat.card I + 1 := by
  have := card_le_card_add_one ends hconn
  rw [cycleRank]
  omega

end DifferentialGeometry.Topology.Combinatorics

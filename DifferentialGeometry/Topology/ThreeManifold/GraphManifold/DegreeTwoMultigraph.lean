module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Fin
public import DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph
import all DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Function Finset

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u v

namespace DegreeTwoMultigraph

variable {V : Type v} {Ed : Type u}

def dartHead (src tgt : Ed → V) (d : Ed × Bool) : V := bif d.2 then tgt d.1 else src d.1

def dartFlip (d : Ed × Bool) : Ed × Bool := (d.1, !d.2)

section

open DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph (dartFlip_dartFlip dartFlip_ne card_dartHead_eq)

private theorem dartFlip_dartFlip_gen (d : Ed × Bool) : dartFlip (dartFlip d) = d :=
  dartFlip_dartFlip d

theorem dartFlip_dartFlip (d : Ed × Bool) : dartFlip (dartFlip d) = d :=
  dartFlip_dartFlip_gen d

private theorem dartFlip_ne_gen (d : Ed × Bool) : dartFlip d ≠ d :=
  dartFlip_ne d

theorem dartFlip_ne (d : Ed × Bool) : dartFlip d ≠ d :=
  dartFlip_ne_gen d

private theorem card_dartHead_eq_gen [Fintype Ed] [DecidableEq V] (src tgt : Ed → V) (w : V) :
    (univ.filter (fun d : Ed × Bool => dartHead src tgt d = w)).card =
      (univ.filter (fun e => src e = w)).card + (univ.filter (fun e => tgt e = w)).card :=
  card_dartHead_eq src tgt w

theorem card_dartHead_eq [Fintype Ed] [DecidableEq V] (src tgt : Ed → V) (w : V) :
    (univ.filter (fun d : Ed × Bool => dartHead src tgt d = w)).card =
      (univ.filter (fun e => src e = w)).card + (univ.filter (fun e => tgt e = w)).card :=
  card_dartHead_eq_gen src tgt w

end

variable [Fintype Ed] [DecidableEq V] (src tgt : Ed → V)
  (hdeg : ∀ w, (univ.filter (fun d : Ed × Bool => dartHead src tgt d = w)).card = 2)

section

open DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph (exists_dartOther eq_of_ne_of_dartHead_eq)

include hdeg in
private theorem exists_dartOther_gen (d : Ed × Bool) :
    ∃ d', d' ≠ d ∧ dartHead src tgt d' = dartHead src tgt d :=
  exists_dartOther src tgt hdeg d

include hdeg in
theorem exists_dartOther (d : Ed × Bool) :
    ∃ d', d' ≠ d ∧ dartHead src tgt d' = dartHead src tgt d :=
  exists_dartOther_gen src tgt hdeg d

include hdeg in
private theorem eq_of_ne_of_dartHead_eq_gen {d a b : Ed × Bool} (ha : a ≠ d) (hb : b ≠ d)
    (ha' : dartHead src tgt a = dartHead src tgt d) (hb' : dartHead src tgt b = dartHead src tgt d) :
    a = b :=
  eq_of_ne_of_dartHead_eq src tgt hdeg ha hb ha' hb'

include hdeg in
theorem eq_of_ne_of_dartHead_eq {d a b : Ed × Bool} (ha : a ≠ d) (hb : b ≠ d)
    (ha' : dartHead src tgt a = dartHead src tgt d) (hb' : dartHead src tgt b = dartHead src tgt d) :
    a = b :=
  eq_of_ne_of_dartHead_eq_gen src tgt hdeg ha hb ha' hb'

end

def dartOther (d : Ed × Bool) : Ed × Bool := Classical.choose (exists_dartOther src tgt hdeg d)

section

open DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph (dartOther_ne dartHead_dartOther dartOther_dartOther)

private theorem dartOther_ne_gen (d : Ed × Bool) : dartOther src tgt hdeg d ≠ d :=
  dartOther_ne src tgt hdeg d

theorem dartOther_ne (d : Ed × Bool) : dartOther src tgt hdeg d ≠ d :=
  dartOther_ne_gen src tgt hdeg d

private theorem dartHead_dartOther_gen (d : Ed × Bool) :
    dartHead src tgt (dartOther src tgt hdeg d) = dartHead src tgt d :=
  dartHead_dartOther src tgt hdeg d

theorem dartHead_dartOther (d : Ed × Bool) :
    dartHead src tgt (dartOther src tgt hdeg d) = dartHead src tgt d :=
  dartHead_dartOther_gen src tgt hdeg d

private theorem dartOther_dartOther_gen (d : Ed × Bool) :
    dartOther src tgt hdeg (dartOther src tgt hdeg d) = d :=
  dartOther_dartOther src tgt hdeg d

theorem dartOther_dartOther (d : Ed × Bool) :
    dartOther src tgt hdeg (dartOther src tgt hdeg d) = d :=
  dartOther_dartOther_gen src tgt hdeg d

end

def dartStep : Equiv.Perm (Ed × Bool) :=
  (Function.Involutive.toPerm dartFlip dartFlip_dartFlip).trans
    (Function.Involutive.toPerm (dartOther src tgt hdeg) (dartOther_dartOther src tgt hdeg))

section

open DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph (dartStep_apply dartStep_dartFlip dartStep_dartFlip_dartStep dartHead_dartFlip_iterate iterate_dartFlip_iterate dartFlip_iterate_eq dartFlip_ne_iterate mem_periodicPts_dartStep sameCycle_iterate sameCycle_dartFlip)

private theorem dartStep_apply_gen (d : Ed × Bool) :
    dartStep src tgt hdeg d = dartOther src tgt hdeg (dartFlip d) :=
  dartStep_apply src tgt hdeg d

theorem dartStep_apply (d : Ed × Bool) :
    dartStep src tgt hdeg d = dartOther src tgt hdeg (dartFlip d) :=
  dartStep_apply_gen src tgt hdeg d

private theorem dartStep_dartFlip_gen (z : Ed × Bool) :
    dartStep src tgt hdeg (dartFlip z) = dartOther src tgt hdeg z :=
  dartStep_dartFlip src tgt hdeg z

theorem dartStep_dartFlip (z : Ed × Bool) :
    dartStep src tgt hdeg (dartFlip z) = dartOther src tgt hdeg z :=
  dartStep_dartFlip_gen src tgt hdeg z

private theorem dartStep_dartFlip_dartStep_gen (z : Ed × Bool) :
    dartStep src tgt hdeg (dartFlip (dartStep src tgt hdeg z)) = dartFlip z :=
  dartStep_dartFlip_dartStep src tgt hdeg z

theorem dartStep_dartFlip_dartStep (z : Ed × Bool) :
    dartStep src tgt hdeg (dartFlip (dartStep src tgt hdeg z)) = dartFlip z :=
  dartStep_dartFlip_dartStep_gen src tgt hdeg z

private theorem dartHead_dartFlip_iterate_gen (x : Ed × Bool) (k : ℕ) :
    dartHead src tgt (dartFlip ((dartStep src tgt hdeg)^[k] x)) =
      dartHead src tgt ((dartStep src tgt hdeg)^[k + 1] x) :=
  dartHead_dartFlip_iterate src tgt hdeg x k

theorem dartHead_dartFlip_iterate (x : Ed × Bool) (k : ℕ) :
    dartHead src tgt (dartFlip ((dartStep src tgt hdeg)^[k] x)) =
      dartHead src tgt ((dartStep src tgt hdeg)^[k + 1] x) :=
  dartHead_dartFlip_iterate_gen src tgt hdeg x k

private theorem iterate_dartFlip_iterate_gen (i : ℕ) (z : Ed × Bool) :
    (dartStep src tgt hdeg)^[i] (dartFlip ((dartStep src tgt hdeg)^[i] z)) = dartFlip z :=
  iterate_dartFlip_iterate src tgt hdeg i z

theorem iterate_dartFlip_iterate (i : ℕ) (z : Ed × Bool) :
    (dartStep src tgt hdeg)^[i] (dartFlip ((dartStep src tgt hdeg)^[i] z)) = dartFlip z :=
  iterate_dartFlip_iterate_gen src tgt hdeg i z

private theorem dartFlip_iterate_eq_gen (y : Ed × Bool) (m : ℕ)
    (h : dartFlip y = (dartStep src tgt hdeg)^[m] y) :
    ∀ k ≤ m, dartFlip ((dartStep src tgt hdeg)^[k] y) = (dartStep src tgt hdeg)^[m - k] y :=
  dartFlip_iterate_eq src tgt hdeg y m h

theorem dartFlip_iterate_eq (y : Ed × Bool) (m : ℕ)
    (h : dartFlip y = (dartStep src tgt hdeg)^[m] y) :
    ∀ k ≤ m, dartFlip ((dartStep src tgt hdeg)^[k] y) = (dartStep src tgt hdeg)^[m - k] y :=
  dartFlip_iterate_eq_gen src tgt hdeg y m h

private theorem dartFlip_ne_iterate_gen (y : Ed × Bool) (m : ℕ) :
    dartFlip y ≠ (dartStep src tgt hdeg)^[m] y :=
  dartFlip_ne_iterate src tgt hdeg y m

theorem dartFlip_ne_iterate (y : Ed × Bool) (m : ℕ) :
    dartFlip y ≠ (dartStep src tgt hdeg)^[m] y :=
  dartFlip_ne_iterate_gen src tgt hdeg y m

private theorem mem_periodicPts_dartStep_gen (x : Ed × Bool) : x ∈ periodicPts (dartStep src tgt hdeg) :=
  mem_periodicPts_dartStep src tgt hdeg x

theorem mem_periodicPts_dartStep (x : Ed × Bool) : x ∈ periodicPts (dartStep src tgt hdeg) :=
  mem_periodicPts_dartStep_gen src tgt hdeg x

private theorem sameCycle_iterate_gen (x : Ed × Bool) (k : ℕ) :
    (dartStep src tgt hdeg).SameCycle x ((dartStep src tgt hdeg)^[k] x) :=
  sameCycle_iterate src tgt hdeg x k

theorem sameCycle_iterate (x : Ed × Bool) (k : ℕ) :
    (dartStep src tgt hdeg).SameCycle x ((dartStep src tgt hdeg)^[k] x) :=
  sameCycle_iterate_gen src tgt hdeg x k

private theorem sameCycle_dartFlip_gen {x y : Ed × Bool} (h : (dartStep src tgt hdeg).SameCycle x y) :
    (dartStep src tgt hdeg).SameCycle (dartFlip x) (dartFlip y) :=
  sameCycle_dartFlip src tgt hdeg h

theorem sameCycle_dartFlip {x y : Ed × Bool} (h : (dartStep src tgt hdeg).SameCycle x y) :
    (dartStep src tgt hdeg).SameCycle (dartFlip x) (dartFlip y) :=
  sameCycle_dartFlip_gen src tgt hdeg h

end

end DegreeTwoMultigraph

section

open DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph (dartOther)

private theorem dartOther_eq {V : Type v} {Ed : Type u} [Fintype Ed] [DecidableEq V]
    (src tgt : Ed → V)
    (hdeg : ∀ w, (univ.filter (fun d : Ed × Bool => DegreeTwoMultigraph.dartHead src tgt d = w)).card = 2)
    (d : Ed × Bool) :
    DegreeTwoMultigraph.dartOther src tgt hdeg d = dartOther src tgt hdeg d := rfl

end

section

open DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph (dartStep)

private theorem dartStep_eq {V : Type v} {Ed : Type u} [Fintype Ed] [DecidableEq V]
    (src tgt : Ed → V)
    (hdeg : ∀ w, (univ.filter (fun d : Ed × Bool => DegreeTwoMultigraph.dartHead src tgt d = w)).card = 2) :
    DegreeTwoMultigraph.dartStep src tgt hdeg = dartStep src tgt hdeg := rfl

end

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph

set_option autoImplicit false

noncomputable section

open Function Finset

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u v

namespace DegreeTwoMultigraph

variable {V : Type v} {Ed : Type u}

def dartHead (src tgt : Ed → V) (d : Ed × Bool) : V := bif d.2 then tgt d.1 else src d.1

def dartFlip (d : Ed × Bool) : Ed × Bool := (d.1, !d.2)

theorem dartFlip_dartFlip (d : Ed × Bool) : dartFlip (dartFlip d) = d := by
  simp [dartFlip]

theorem dartFlip_ne (d : Ed × Bool) : dartFlip d ≠ d := by
  intro h
  have h2 := congrArg Prod.snd h
  simp [dartFlip] at h2

theorem card_dartHead_eq [Fintype Ed] [DecidableEq V] (src tgt : Ed → V) (w : V) :
    (univ.filter (fun d : Ed × Bool => dartHead src tgt d = w)).card =
      (univ.filter (fun e => src e = w)).card + (univ.filter (fun e => tgt e = w)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dartHead, Bool.cond_true, Bool.cond_false]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1

variable [Fintype Ed] [DecidableEq V] (src tgt : Ed → V)
  (hdeg : ∀ w, (univ.filter (fun d : Ed × Bool => dartHead src tgt d = w)).card = 2)

include hdeg in
theorem exists_dartOther (d : Ed × Bool) :
    ∃ d', d' ≠ d ∧ dartHead src tgt d' = dartHead src tgt d := by
  classical
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp (hdeg (dartHead src tgt d))
  have hmem : ∀ z, z ∈ ({x, y} : Finset (Ed × Bool)) ↔ dartHead src tgt z = dartHead src tgt d := by
    intro z
    rw [← hs]
    simp
  have hd := (hmem d).mpr rfl
  rcases Finset.mem_insert.mp hd with hdx | hdy
  · subst hdx
    exact ⟨y, hxy.symm, (hmem y).mp (by simp)⟩
  · rw [Finset.mem_singleton] at hdy
    subst hdy
    exact ⟨x, hxy, (hmem x).mp (by simp)⟩

include hdeg in
theorem eq_of_ne_of_dartHead_eq {d a b : Ed × Bool} (ha : a ≠ d) (hb : b ≠ d)
    (ha' : dartHead src tgt a = dartHead src tgt d) (hb' : dartHead src tgt b = dartHead src tgt d) :
    a = b := by
  classical
  by_contra hab
  have hsub : ({d, a, b} : Finset (Ed × Bool)) ⊆
      univ.filter (fun z : Ed × Bool => dartHead src tgt z = dartHead src tgt d) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [ha', hb']
  have hcard : ({d, a, b} : Finset (Ed × Bool)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm ha, Ne.symm hb⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, hdeg] at hle
  omega

def dartOther (d : Ed × Bool) : Ed × Bool := Classical.choose (exists_dartOther src tgt hdeg d)

theorem dartOther_ne (d : Ed × Bool) : dartOther src tgt hdeg d ≠ d :=
  (Classical.choose_spec (exists_dartOther src tgt hdeg d)).1

theorem dartHead_dartOther (d : Ed × Bool) :
    dartHead src tgt (dartOther src tgt hdeg d) = dartHead src tgt d :=
  (Classical.choose_spec (exists_dartOther src tgt hdeg d)).2

theorem dartOther_dartOther (d : Ed × Bool) :
    dartOther src tgt hdeg (dartOther src tgt hdeg d) = d :=
  eq_of_ne_of_dartHead_eq src tgt hdeg (dartOther_ne src tgt hdeg _)
    (Ne.symm (dartOther_ne src tgt hdeg d)) (dartHead_dartOther src tgt hdeg _)
    (dartHead_dartOther src tgt hdeg d).symm

def dartStep : Equiv.Perm (Ed × Bool) :=
  (Function.Involutive.toPerm dartFlip dartFlip_dartFlip).trans
    (Function.Involutive.toPerm (dartOther src tgt hdeg) (dartOther_dartOther src tgt hdeg))

theorem dartStep_apply (d : Ed × Bool) :
    dartStep src tgt hdeg d = dartOther src tgt hdeg (dartFlip d) := rfl

theorem dartStep_dartFlip (z : Ed × Bool) :
    dartStep src tgt hdeg (dartFlip z) = dartOther src tgt hdeg z := by
  rw [dartStep_apply, dartFlip_dartFlip]

theorem dartStep_dartFlip_dartStep (z : Ed × Bool) :
    dartStep src tgt hdeg (dartFlip (dartStep src tgt hdeg z)) = dartFlip z := by
  rw [dartStep_dartFlip, dartStep_apply, dartOther_dartOther]

theorem dartHead_dartFlip_iterate (x : Ed × Bool) (k : ℕ) :
    dartHead src tgt (dartFlip ((dartStep src tgt hdeg)^[k] x)) =
      dartHead src tgt ((dartStep src tgt hdeg)^[k + 1] x) := by
  rw [iterate_succ_apply', dartStep_apply, dartHead_dartOther]

theorem iterate_dartFlip_iterate (i : ℕ) (z : Ed × Bool) :
    (dartStep src tgt hdeg)^[i] (dartFlip ((dartStep src tgt hdeg)^[i] z)) = dartFlip z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply, iterate_succ_apply', dartStep_dartFlip_dartStep, ih]

theorem dartFlip_iterate_eq (y : Ed × Bool) (m : ℕ)
    (h : dartFlip y = (dartStep src tgt hdeg)^[m] y) :
    ∀ k ≤ m, dartFlip ((dartStep src tgt hdeg)^[k] y) = (dartStep src tgt hdeg)^[m - k] y := by
  intro k
  induction k with
  | zero => intro _; simpa using h
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    apply (dartStep src tgt hdeg).injective
    rw [iterate_succ_apply', dartStep_dartFlip_dartStep, h1]
    have hm : m - k = (m - (k + 1)) + 1 := by omega
    rw [hm, iterate_succ_apply']

theorem dartFlip_ne_iterate (y : Ed × Bool) (m : ℕ) :
    dartFlip y ≠ (dartStep src tgt hdeg)^[m] y := by
  intro h
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' m
  · subst hj
    have h2 := dartFlip_iterate_eq src tgt hdeg y (2 * j) h j (by omega)
    rw [show 2 * j - j = j by omega] at h2
    exact dartFlip_ne _ h2
  · subst hj
    have h2 := dartFlip_iterate_eq src tgt hdeg y (2 * j + 1) h (j + 1) (by omega)
    rw [show 2 * j + 1 - (j + 1) = j by omega] at h2
    apply dartOther_ne src tgt hdeg ((dartStep src tgt hdeg)^[j + 1] y)
    rw [← dartStep_dartFlip, h2]
    exact (iterate_succ_apply' _ _ _).symm

theorem mem_periodicPts_dartStep (x : Ed × Bool) : x ∈ periodicPts (dartStep src tgt hdeg) := by
  refine mem_periodicPts.mpr ⟨orderOf (dartStep src tgt hdeg), orderOf_pos _, ?_⟩
  change (dartStep src tgt hdeg)^[orderOf (dartStep src tgt hdeg)] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

theorem sameCycle_iterate (x : Ed × Bool) (k : ℕ) :
    (dartStep src tgt hdeg).SameCycle x ((dartStep src tgt hdeg)^[k] x) :=
  ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

theorem sameCycle_dartFlip {x y : Ed × Bool} (h : (dartStep src tgt hdeg).SameCycle x y) :
    (dartStep src tgt hdeg).SameCycle (dartFlip x) (dartFlip y) := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hi
  subst hi
  have h2 := iterate_dartFlip_iterate src tgt hdeg i x
  rw [← h2]
  exact (sameCycle_iterate src tgt hdeg _ i).symm

end DegreeTwoMultigraph

open DegreeTwoMultigraph in
theorem val_finRotate_of_pos {n : ℕ} (hn : 0 < n) (k : Fin n) :
    (finRotate n k : ℕ) = (k + 1) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [finRotate_apply, Fin.val_add_one]
  split_ifs with hk
  · subst hk
    simp
  · have hlt : (k : ℕ) + 1 < m + 1 := by
      have h1 : (k : ℕ) ≠ m := fun h => hk (Fin.ext (by simpa using h))
      omega
    rw [Nat.mod_eq_of_lt hlt]

open DegreeTwoMultigraph in
theorem exists_cycle_decomposition_of_degree_two {V : Type v} {Ed : Type u}
    [Fintype Ed] [DecidableEq V] (src tgt : Ed → V)
    (hdeg : ∀ w, (univ.filter (fun e => src e = w)).card +
      (univ.filter (fun e => tgt e = w)).card = 2) :
    ∃ (C : Type u) (n : C → ℕ), Finite C ∧ (∀ c, 0 < n c) ∧
      ∃ (vtx : (Σ c, Fin (n c)) ≃ V) (edg : (Σ c, Fin (n c)) ≃ Ed),
        ∀ c k, s(src (edg ⟨c, k⟩), tgt (edg ⟨c, k⟩)) =
          s(vtx ⟨c, k⟩, vtx ⟨c, finRotate (n c) k⟩) := by
  exact DifferentialGeometry.Topology.Combinatorics.exists_cycle_decomposition_of_degree_two src tgt hdeg

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

@[expose] public section

namespace SimpleGraph

namespace Walk

private abbrev edgeSum {V : Type*} {G : SimpleGraph V} (eps : V → V → ZMod 2)
    {u v : V} (p : G.Walk u v) : ZMod 2 :=
  (p.darts.map fun d => eps d.fst d.snd).sum

private theorem add_add_add_self (a b c : ZMod 2) : a + b + (b + c) = a + c := by
  rw [add_assoc, ← add_assoc b b c, CharTwo.add_self_eq_zero, zero_add]

private theorem eq_add_of_add_eq {a b e : ZMod 2} (h : a + e = b) : e = a + b := by
  calc
    e = 0 + e := (zero_add e).symm
    _ = (a + a) + e := by rw [CharTwo.add_self_eq_zero]
    _ = a + (a + e) := by rw [add_assoc]
    _ = a + b := by rw [h]

private theorem edgeSum_nil {V : Type*} {G : SimpleGraph V} (eps : V → V → ZMod 2)
    {u : V} : edgeSum eps (Walk.nil : G.Walk u u) = 0 := rfl

private theorem edgeSum_cons {V : Type*} {G : SimpleGraph V} (eps : V → V → ZMod 2)
    {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    edgeSum eps (Walk.cons h p) = eps u v + edgeSum eps p := rfl

private theorem edgeSum_append {V : Type*} {G : SimpleGraph V} (eps : V → V → ZMod 2)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    edgeSum eps (p.append q) = edgeSum eps p + edgeSum eps q := by
  induction p with
  | nil => simp [edgeSum]
  | cons h p ih =>
      simp only [Walk.cons_append, edgeSum_cons, ih, add_assoc]

private theorem edgeSum_copy {V : Type*} {G : SimpleGraph V} (eps : V → V → ZMod 2)
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    edgeSum eps (p.copy hu hv) = edgeSum eps p := by
  subst hu
  subst hv
  rfl

private theorem edgeSum_concat {V : Type*} {G : SimpleGraph V} (eps : V → V → ZMod 2)
    {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    edgeSum eps (p.concat h) = edgeSum eps p + eps v w := by
  rw [Walk.concat_eq_append, edgeSum_append, edgeSum_cons, edgeSum_nil, add_zero]

private theorem edgeSum_reverse {V : Type*} {G : SimpleGraph V} (eps : V → V → ZMod 2)
    (hsymm : ∀ v w, G.Adj v w → eps v w = eps w v)
    {u v : V} (p : G.Walk u v) : edgeSum eps p.reverse = edgeSum eps p := by
  simp only [edgeSum]
  rw [Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d hd
  exact (hsymm d.fst d.snd d.adj).symm

end Walk

open Walk

theorem walkSum_eq_of_potential {V : Type*} {G : SimpleGraph V}
    (eps : V → V → ZMod 2) {delta : V → ZMod 2}
    (hdelta : ∀ v w, G.Adj v w → eps v w = delta v + delta w)
    {u v : V} (p : G.Walk u v) :
    (p.darts.map fun d => eps d.fst d.snd).sum = delta u + delta v := by
  change Walk.edgeSum eps p = delta u + delta v
  induction p with
  | nil => rw [Walk.edgeSum_nil, CharTwo.add_self_eq_zero]
  | cons h p ih =>
      rw [Walk.edgeSum_cons, ih, hdelta _ _ h]
      exact add_add_add_self _ _ _

theorem isCoboundary_iff_forall_walkMonodromy_eq_zero {V : Type*} (G : SimpleGraph V)
    (eps : V → V → ZMod 2) (hsymm : ∀ v w, G.Adj v w → eps v w = eps w v) :
    (∃ delta : V → ZMod 2, ∀ v w, G.Adj v w → eps v w = delta v + delta w) ↔
      ∀ v (p : G.Walk v v), (p.darts.map fun d => eps d.fst d.snd).sum = 0 := by
  classical
  constructor
  · rintro ⟨delta, hdelta⟩ v p
    rw [walkSum_eq_of_potential eps hdelta p]
    exact CharTwo.add_self_eq_zero (delta v)
  · intro hzero
    have hpath : ∀ {u v : V} (p q : G.Walk u v), Walk.edgeSum eps p = Walk.edgeSum eps q := by
      intro u v p q
      have h := hzero u (p.append q.reverse)
      change Walk.edgeSum eps (p.append q.reverse) = 0 at h
      rw [Walk.edgeSum_append, Walk.edgeSum_reverse eps hsymm] at h
      exact CharTwo.add_eq_zero.mp h
    let root : V → V := fun v => Quot.out (G.connectedComponentMk v)
    let path : (v : V) → G.Walk (root v) v := fun v =>
      (ConnectedComponent.eq.mp (Quot.out_eq (G.connectedComponentMk v))).some
    let delta : V → ZMod 2 := fun v => Walk.edgeSum eps (path v)
    refine ⟨delta, ?_⟩
    intro v w hvw
    have hroot : root v = root w := by
      exact congrArg Quot.out (ConnectedComponent.connectedComponentMk_eq_of_adj hvw)
    have hcopy : Walk.edgeSum eps ((path w).copy hroot.symm rfl) = Walk.edgeSum eps (path w) :=
      Walk.edgeSum_copy eps (path w) hroot.symm rfl
    have heq : Walk.edgeSum eps (path v) + eps v w = Walk.edgeSum eps (path w) := by
      have h := hpath ((path v).concat hvw) ((path w).copy hroot.symm rfl)
      rwa [Walk.edgeSum_concat, hcopy] at h
    have hcalc : eps v w = Walk.edgeSum eps (path v) + Walk.edgeSum eps (path w) :=
      eq_add_of_add_eq heq
    change eps v w = Walk.edgeSum eps (path v) + Walk.edgeSum eps (path w)
    exact hcalc

end SimpleGraph

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import DifferentialGeometry.Topology.PiecewiseLinear.BranchSignChain
public import DifferentialGeometry.Topology.PiecewiseLinear.DoubleCoverComplex
public import DifferentialGeometry.Topology.SimplicialComplex.Cocycle
public import Init.Data.Fin.Lemmas

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

def boolZMod2 (b : Bool) : ZMod 2 := cond b 1 0

theorem boolZMod2_xor (a b : Bool) :
    boolZMod2 (Bool.xor a b) = boolZMod2 a + boolZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolZMod2_injective : Function.Injective (boolZMod2 : Bool → ZMod 2) := by
  decide

def zmod2Bool (x : ZMod 2) : Bool := decide (x = 1)

theorem boolZMod2_zmod2Bool (x : ZMod 2) : boolZMod2 (zmod2Bool x) = x := by
  revert x
  decide

namespace SimplicialBoolCocycle

variable (ε : SimplicialBoolCocycle K)

def dartJump (d : (SimplicialComplex.edgeGraph K).Dart) : ZMod 2 :=
  boolZMod2 (ε.parity (d.fst : E) (d.snd : E))

def walkMonodromy {u w : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u w) : ZMod 2 :=
  (p.darts.map ε.dartJump).sum

private theorem walkMonodromy_eq_dartsSum {u w : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u w) :
    ε.walkMonodromy p =
      (p.darts.map fun d => boolZMod2 (ε.parity (d.fst : E) (d.snd : E))).sum := rfl

theorem walkMonodromy_nil {u : K.vertices} :
    ε.walkMonodromy (Walk.nil : (SimplicialComplex.edgeGraph K).Walk u u) = 0 := rfl

theorem walkMonodromy_cons {u v w : K.vertices}
    (h : (SimplicialComplex.edgeGraph K).Adj u v)
    (p : (SimplicialComplex.edgeGraph K).Walk v w) :
    ε.walkMonodromy (Walk.cons h p) =
      boolZMod2 (ε.parity (u : E) (v : E)) + ε.walkMonodromy p := by
  simp [walkMonodromy, dartJump]

theorem walkMonodromy_append {u v w : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u v)
    (q : (SimplicialComplex.edgeGraph K).Walk v w) :
    ε.walkMonodromy (p.append q) = ε.walkMonodromy p + ε.walkMonodromy q := by
  simp [walkMonodromy]

open Classical in
theorem parity_symm_of_adj {u v : K.vertices}
    (h : (SimplicialComplex.edgeGraph K).Adj u v) :
    ε.parity (v : E) (u : E) = ε.parity (u : E) (v : E) :=
  (ε.symm (u : E) (v : E) ((SimplicialComplex.edgeGraph_adj K u v).mp h).2).symm

private theorem boolZMod2_parity_symm_of_adj (ε : SimplicialBoolCocycle K) {u v : K.vertices}
    (h : (SimplicialComplex.edgeGraph K).Adj u v) :
    boolZMod2 (ε.parity (u : E) (v : E)) = boolZMod2 (ε.parity (v : E) (u : E)) :=
  (congrArg boolZMod2 (ε.parity_symm_of_adj h)).symm

private theorem exists_delta_iff_isCoboundary (ε : SimplicialBoolCocycle K) :
    (∃ delta : K.vertices → ZMod 2,
      ∀ v w : K.vertices, (SimplicialComplex.edgeGraph K).Adj v w →
        boolZMod2 (ε.parity (v : E) (w : E)) = delta v + delta w) ↔
      ε.IsCoboundary := by
  classical
  constructor
  · rintro ⟨delta, hdelta⟩
    let δ : E → Bool := fun a =>
      if ha : a ∈ K.vertices then zmod2Bool (delta ⟨a, ha⟩) else false
    refine ⟨δ, ?_⟩
    intro a b hab
    have ha : a ∈ K.vertices :=
      K.down_closed hab (by simp) (Finset.singleton_nonempty a)
    have hb : b ∈ K.vertices :=
      K.down_closed hab (by simp) (Finset.singleton_nonempty b)
    by_cases hne : a = b
    · subst hne
      have hsing : ({a} : Finset E) ∈ K.faces := by simpa using hab
      rw [ε.self a hsing]
      simp [δ]
    · have hadj : (SimplicialComplex.edgeGraph K).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
        rw [SimplicialComplex.edgeGraph_adj]
        exact ⟨fun h => hne (congrArg Subtype.val h), hab⟩
      have hd := hdelta ⟨a, ha⟩ ⟨b, hb⟩ hadj
      apply boolZMod2_injective
      calc
        boolZMod2 (ε.parity a b) = delta ⟨a, ha⟩ + delta ⟨b, hb⟩ := hd
        _ = boolZMod2 (δ a) + boolZMod2 (δ b) := by
          rw [show δ a = zmod2Bool (delta ⟨a, ha⟩) by simp [δ, ha],
            show δ b = zmod2Bool (delta ⟨b, hb⟩) by simp [δ, hb],
            boolZMod2_zmod2Bool, boolZMod2_zmod2Bool]
        _ = boolZMod2 (Bool.xor (δ a) (δ b)) := by rw [boolZMod2_xor]
  · rintro ⟨δ, hδ⟩
    refine ⟨fun v => boolZMod2 (δ (v : E)), ?_⟩
    intro v w hvw
    have hface : ({(v : E), (w : E)} : Finset E) ∈ K.faces :=
      ((SimplicialComplex.edgeGraph_adj K v w).mp hvw).2
    change boolZMod2 (ε.parity (v : E) (w : E)) =
      boolZMod2 (δ (v : E)) + boolZMod2 (δ (w : E))
    rw [hδ (v : E) (w : E) hface, boolZMod2_xor]

theorem walkMonodromy_reverse {u w : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u w) :
    ε.walkMonodromy p.reverse = ε.walkMonodromy p := by
  induction p with
  | nil => rfl
  | cons h q ih =>
      rw [Walk.reverse_cons, ε.walkMonodromy_append, ih, ε.walkMonodromy_cons,
        ε.walkMonodromy_cons, ε.walkMonodromy_nil, add_zero, ε.parity_symm_of_adj h.symm,
        add_comm]

open Classical in
theorem walkMonodromy_eq_of_coboundary {δ : E → Bool}
    (hδ : ∀ a b, {a, b} ∈ K.faces → ε.parity a b = Bool.xor (δ a) (δ b))
    {u w : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u w) :
    ε.walkMonodromy p = boolZMod2 (δ (u : E)) + boolZMod2 (δ (w : E)) := by
  rw [walkMonodromy_eq_dartsSum]
  refine SimpleGraph.walkSum_eq_of_potential
    (fun v w : K.vertices => boolZMod2 (ε.parity (v : E) (w : E)))
    (delta := fun v => boolZMod2 (δ (v : E))) ?_ p
  intro v w hvw
  have hface : ({(v : E), (w : E)} : Finset E) ∈ K.faces :=
    ((SimplicialComplex.edgeGraph_adj K v w).mp hvw).2
  rw [hδ (v : E) (w : E) hface, boolZMod2_xor]

theorem walkMonodromy_eq_zero_of_isCoboundary (hε : ε.IsCoboundary) {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u) : ε.walkMonodromy p = 0 := by
  have hpot := (exists_delta_iff_isCoboundary ε).mpr hε
  have h := (SimpleGraph.isCoboundary_iff_forall_walkMonodromy_eq_zero
    (SimplicialComplex.edgeGraph K)
    (fun v w : K.vertices => boolZMod2 (ε.parity (v : E) (w : E)))
    (fun v w hvw => boolZMod2_parity_symm_of_adj ε hvw)).mp hpot u p
  simpa only [walkMonodromy_eq_dartsSum] using h

open Classical in
theorem isCoboundary_of_forall_walkMonodromy_eq_zero (v₀ : K.vertices)
    (hconn : ∀ v : K.vertices, (SimplicialComplex.edgeGraph K).Reachable v₀ v)
    (hzero : ∀ p : (SimplicialComplex.edgeGraph K).Walk v₀ v₀, ε.walkMonodromy p = 0) :
    ε.IsCoboundary := by
  rw [← exists_delta_iff_isCoboundary ε]
  refine (SimpleGraph.isCoboundary_iff_forall_walkMonodromy_eq_zero
    (SimplicialComplex.edgeGraph K)
    (fun v w : K.vertices => boolZMod2 (ε.parity (v : E) (w : E)))
    (fun v w hvw => boolZMod2_parity_symm_of_adj ε hvw)).mpr ?_
  intro u p
  have hq := hzero (((hconn u).some.append p).append (hconn u).some.reverse)
  rw [ε.walkMonodromy_append, ε.walkMonodromy_append, ε.walkMonodromy_reverse] at hq
  have hcancel : ∀ a b : ZMod 2, (a + b) + a = b := by
    intro a b
    rw [add_comm (a + b) a, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [hcancel] at hq
  simpa only [walkMonodromy_eq_dartsSum] using hq

open Classical in
theorem isCoboundary_of_preconnected
    (hconn : (SimplicialComplex.edgeGraph K).Preconnected)
    (hzero : ∀ (u : K.vertices) (p : (SimplicialComplex.edgeGraph K).Walk u u),
      ε.walkMonodromy p = 0) :
    ε.IsCoboundary := by
  have hsub := hconn.subsingleton_connectedComponent
  rw [← exists_delta_iff_isCoboundary ε]
  refine (SimpleGraph.isCoboundary_iff_forall_walkMonodromy_eq_zero
    (SimplicialComplex.edgeGraph K)
    (fun v w : K.vertices => boolZMod2 (ε.parity (v : E) (w : E)))
    (fun v w hvw => boolZMod2_parity_symm_of_adj ε hvw)).mpr ?_
  intro u p
  simpa only [walkMonodromy_eq_dartsSum] using hzero u p

open Classical in
theorem isCoboundary_iff_forall_walkMonodromy_eq_zero
    (hconn : (SimplicialComplex.edgeGraph K).Preconnected) :
    ε.IsCoboundary ↔ ∀ (u : K.vertices) (p : (SimplicialComplex.edgeGraph K).Walk u u),
      ε.walkMonodromy p = 0 := by
  have hsub := hconn.subsingleton_connectedComponent
  rw [← exists_delta_iff_isCoboundary ε]
  simpa only [walkMonodromy_eq_dartsSum] using
    (SimpleGraph.isCoboundary_iff_forall_walkMonodromy_eq_zero
      (SimplicialComplex.edgeGraph K)
      (fun v w : K.vertices => boolZMod2 (ε.parity (v : E) (w : E)))
      (fun v w hvw => boolZMod2_parity_symm_of_adj ε hvw))

open Classical in
theorem isCoboundary_of_walkMonodromy_generated
    (hconn : (SimplicialComplex.edgeGraph K).Preconnected) {v₀ : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀)
    (hgen : ∀ (u : K.vertices) (p : (SimplicialComplex.edgeGraph K).Walk u u),
      ε.walkMonodromy p = 0 ∨ ε.walkMonodromy p = ε.walkMonodromy γ)
    (hγ : ε.walkMonodromy γ = 0) : ε.IsCoboundary := by
  refine ε.isCoboundary_of_preconnected hconn fun u p => ?_
  rcases hgen u p with h | h
  · exact h
  · rw [h, hγ]

open Classical in
def ofLe {L : Geometry.SimplicialComplex ℝ E} (hLK : L ≤ K) : SimplicialBoolCocycle L where
  parity := ε.parity
  symm a b h := ε.symm a b (hLK h)
  self a h := ε.self a (hLK h)
  cocycle a b c h := ε.cocycle a b c (hLK h)

open Classical in
theorem ofLe_parity {L : Geometry.SimplicialComplex ℝ E} (hLK : L ≤ K) (a b : E) :
    (ε.ofLe hLK).parity a b = ε.parity a b := rfl

def loopMonodromy {m : ℕ} [NeZero m] (c : Fin m → E) : ZMod 2 :=
  ∑ i, boolZMod2 (ε.parity (c i) (c (i + 1)))

theorem loopMonodromy_eq_sum {m : ℕ} [NeZero m] (c : Fin m → E) :
    ε.loopMonodromy c = ∑ i, boolZMod2 (ε.parity (c i) (c (i + 1))) := rfl

open Classical in
theorem loopMonodromy_eq_zero_of_isCoboundary {m : ℕ} [NeZero m] (c : Fin m → E)
    (hface : ∀ i : Fin m, {c i, c (i + 1)} ∈ K.faces) (hε : ε.IsCoboundary) :
    ε.loopMonodromy c = 0 := by
  obtain ⟨δ, hδ⟩ := hε
  rw [ε.loopMonodromy_eq_sum c]
  refine sum_sideJump_eq_zero_of_cycle (fun i => boolZMod2 (ε.parity (c i) (c (i + 1))))
    (fun i => boolZMod2 (δ (c i))) fun i => ?_
  rw [hδ _ _ (hface i), boolZMod2_xor]

open Classical in
theorem not_isCoboundary_of_loopMonodromy_ne_zero {m : ℕ} [NeZero m] (c : Fin m → E)
    (hface : ∀ i : Fin m, {c i, c (i + 1)} ∈ K.faces) (hne : ε.loopMonodromy c ≠ 0) :
    ¬ ε.IsCoboundary := by
  intro hε
  obtain ⟨δ, hδ⟩ := hε
  rw [ε.loopMonodromy_eq_sum c] at hne
  refine not_exists_sideChoice_of_cycle
    (fun i => boolZMod2 (ε.parity (c i) (c (i + 1)))) hne
    ⟨fun i => boolZMod2 (δ (c i)), fun i => ?_⟩
  rw [hδ _ _ (hface i), boolZMod2_xor]

theorem exists_sideChain {m : ℕ} (c : Fin (m + 1) → E) (s₀ : ZMod 2) :
    ∃ s : Fin (m + 1) → ZMod 2, s 0 = s₀ ∧
      ∀ i : Fin m,
        s i.succ = s i.castSucc + boolZMod2 (ε.parity (c i.castSucc) (c i.succ)) := by
  obtain ⟨t, ht⟩ :=
    exists_sideChoice_of_chain fun i : Fin m => boolZMod2 (ε.parity (c i.castSucc) (c i.succ))
  refine ⟨fun i => t i + (s₀ - t 0), ?_, fun i => ?_⟩
  · change t 0 + (s₀ - t 0) = s₀
    ring
  · change t i.succ + (s₀ - t 0) =
      t i.castSucc + (s₀ - t 0) + boolZMod2 (ε.parity (c i.castSucc) (c i.succ))
    rw [ht i]
    ring

end SimplicialBoolCocycle

end DifferentialGeometry.Topology.PiecewiseLinear

section

namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

theorem ofNat_fin_zero (m : ℕ) [NeZero m] : Fin.ofNat m 0 = (0 : Fin m) := rfl

theorem ofNat_fin_self (m : ℕ) [NeZero m] : Fin.ofNat m m = (0 : Fin m) :=
  Fin.ext (by simp)

theorem ofNat_fin_add_one (m : ℕ) [NeZero m] (k : ℕ) :
    Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 :=
  Fin.ext (Nat.add_mod k 1 m)

theorem ofNat_fin_last (m : ℕ) : Fin.ofNat (m + 1) m = Fin.last m :=
  Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_self m))

open Classical in
theorem mem_vertices_of_mem_pair_left {a b : E} (h : ({a, b} : Finset E) ∈ K.faces) :
    a ∈ K.vertices :=
  K.down_closed h (by simp) (Finset.singleton_nonempty a)

def natChainWalk (d : ℕ → E) (hmem : ∀ k, d k ∈ K.vertices)
    (hadj : ∀ k, (SimplicialComplex.edgeGraph K).Adj ⟨d k, hmem k⟩ ⟨d (k + 1), hmem (k + 1)⟩) :
    (k : ℕ) → (SimplicialComplex.edgeGraph K).Walk ⟨d 0, hmem 0⟩ ⟨d k, hmem k⟩
  | 0 => Walk.nil
  | k + 1 => (natChainWalk d hmem hadj k).concat (hadj k)

def walkChain : {u w : K.vertices} → (p : (SimplicialComplex.edgeGraph K).Walk u w) →
    Fin (p.length + 1) → E
  | u, _, Walk.nil => fun _ => (u : E)
  | u, _, Walk.cons _ q => Fin.cons (α := fun _ => E) (u : E) (walkChain q)

theorem walkChain_zero {u w : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u w) :
    walkChain p 0 = (u : E) := by
  cases p with
  | nil => rfl
  | cons h q =>
      change Fin.cons (α := fun _ => E) (u : E) (walkChain q) 0 = (u : E)
      rw [Fin.cons_zero]

theorem walkChain_last {u w : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u w) :
    walkChain p (Fin.last p.length) = (w : E) := by
  induction p with
  | nil => rfl
  | cons h q ih => exact ih

theorem walkMonodromy_copy (ε : SimplicialBoolCocycle K) {u w u₁ w₁ : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u w) (hu : u = u₁) (hw : w = w₁) :
    ε.walkMonodromy (p.copy hu hw) = ε.walkMonodromy p := by
  subst hu
  subst hw
  rfl

theorem walkMonodromy_natChainWalk (ε : SimplicialBoolCocycle K) (d : ℕ → E)
    (hmem : ∀ k, d k ∈ K.vertices)
    (hadj : ∀ k, (SimplicialComplex.edgeGraph K).Adj ⟨d k, hmem k⟩ ⟨d (k + 1), hmem (k + 1)⟩)
    (k : ℕ) :
    ε.walkMonodromy (natChainWalk d hmem hadj k) =
      ∑ j ∈ Finset.range k, boolZMod2 (ε.parity (d j) (d (j + 1))) := by
  induction k with
  | zero => simp [natChainWalk, ε.walkMonodromy_nil]
  | succ k ih =>
      rw [natChainWalk, Walk.concat_eq_append, ε.walkMonodromy_append, ih, ε.walkMonodromy_cons,
        ε.walkMonodromy_nil, add_zero, Finset.sum_range_succ]

namespace SimplicialBoolCocycle

variable (ε : SimplicialBoolCocycle K)

def chainMonodromy {m : ℕ} (c : Fin (m + 1) → E) : ZMod 2 :=
  ∑ i : Fin m, boolZMod2 (ε.parity (c i.castSucc) (c i.succ))

theorem chainMonodromy_eq_sum {m : ℕ} (c : Fin (m + 1) → E) :
    ε.chainMonodromy c = ∑ i : Fin m, boolZMod2 (ε.parity (c i.castSucc) (c i.succ)) := rfl

theorem chainMonodromy_cons {m : ℕ} (x : E) (d : Fin (m + 1) → E) :
    ε.chainMonodromy (Fin.cons (α := fun _ => E) x d) =
      boolZMod2 (ε.parity x (d 0)) + ε.chainMonodromy d := by
  rw [ε.chainMonodromy_eq_sum, ε.chainMonodromy_eq_sum, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]

theorem loopMonodromy_eq_chainMonodromy_add {m : ℕ} (c : Fin (m + 1) → E) :
    ε.loopMonodromy c = ε.chainMonodromy c + boolZMod2 (ε.parity (c (Fin.last m)) (c 0)) := by
  rw [ε.loopMonodromy_eq_sum, Fin.sum_univ_castSucc, Fin.last_add_one, ε.chainMonodromy_eq_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [Fin.coeSucc_eq_succ]

theorem chainMonodromy_walkChain {u w : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u w) :
    ε.chainMonodromy (walkChain p) = ε.walkMonodromy p := by
  induction p with
  | nil =>
      rw [ε.chainMonodromy_eq_sum, ε.walkMonodromy_nil]
      exact Fin.sum_univ_zero _
  | cons h q ih =>
      rename_i a b _
      have hcons := ε.chainMonodromy_cons (a : E) (walkChain q)
      rw [walkChain_zero] at hcons
      refine hcons.trans ?_
      rw [ih, ε.walkMonodromy_cons]

theorem loopMonodromy_walkChain {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u) :
    ε.loopMonodromy (walkChain p) = ε.walkMonodromy p := by
  rw [ε.loopMonodromy_eq_chainMonodromy_add, ε.chainMonodromy_walkChain, walkChain_last,
    walkChain_zero, ε.self (u : E) u.2]
  exact add_zero _

end SimplicialBoolCocycle

open Classical in
theorem walkChain_castSucc_succ_mem_faces {u w : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u w) (j : Fin p.length) :
    ({walkChain p j.castSucc, walkChain p j.succ} : Finset E) ∈ K.faces := by
  induction p with
  | nil => exact j.elim0
  | cons h q ih =>
      rename_i a b _
      revert j
      change ∀ j : Fin (q.length + 1),
        ({Fin.cons (α := fun _ => E) (a : E) (walkChain q) j.castSucc,
          Fin.cons (α := fun _ => E) (a : E) (walkChain q) j.succ} : Finset E) ∈ K.faces
      refine Fin.cases ?_ ?_
      · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, walkChain_zero]
        exact ((SimplicialComplex.edgeGraph_adj K a b).mp h).2
      · intro i
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact ih i

open Classical in
theorem walkChain_mem_faces {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u) (i : Fin (p.length + 1)) :
    ({walkChain p i, walkChain p (i + 1)} : Finset E) ∈ K.faces := by
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.last_add_one, walkChain_last, walkChain_zero,
      Finset.insert_eq_self.mpr (Finset.mem_singleton_self _)]
    exact u.2
  · intro j
    rw [Fin.coeSucc_eq_succ]
    exact walkChain_castSucc_succ_mem_faces p j

section Cycle

variable {m : ℕ} [NeZero m] {c : Fin m → E}

open Classical in
theorem mem_vertices_of_cycleFaces
    (hface : ∀ i : Fin m, ({c i, c (i + 1)} : Finset E) ∈ K.faces) (i : Fin m) :
    c i ∈ K.vertices :=
  mem_vertices_of_mem_pair_left (hface i)

open Classical in
theorem cycleAdj (hface : ∀ i : Fin m, ({c i, c (i + 1)} : Finset E) ∈ K.faces)
    (hne : ∀ i : Fin m, c i ≠ c (i + 1)) (k : ℕ) :
    (SimplicialComplex.edgeGraph K).Adj
      ⟨c (Fin.ofNat m k), mem_vertices_of_cycleFaces hface (Fin.ofNat m k)⟩
      ⟨c (Fin.ofNat m (k + 1)), mem_vertices_of_cycleFaces hface (Fin.ofNat m (k + 1))⟩ := by
  have hk : c (Fin.ofNat m (k + 1)) = c (Fin.ofNat m k + 1) :=
    congrArg c (ofNat_fin_add_one m k)
  refine (SimplicialComplex.edgeGraph_adj K _ _).mpr ⟨fun h => hne (Fin.ofNat m k) ?_, ?_⟩
  · rw [← hk]
    exact congrArg Subtype.val h
  · change ({c (Fin.ofNat m k), c (Fin.ofNat m (k + 1))} : Finset E) ∈ K.faces
    rw [hk]
    exact hface _

open Classical in
def cycleWalk (hface : ∀ i : Fin m, ({c i, c (i + 1)} : Finset E) ∈ K.faces)
    (hne : ∀ i : Fin m, c i ≠ c (i + 1)) :
    (SimplicialComplex.edgeGraph K).Walk ⟨c 0, mem_vertices_of_cycleFaces hface 0⟩
      ⟨c 0, mem_vertices_of_cycleFaces hface 0⟩ :=
  (natChainWalk (fun k => c (Fin.ofNat m k))
      (fun k => mem_vertices_of_cycleFaces hface (Fin.ofNat m k)) (cycleAdj hface hne) m).copy
    (Subtype.ext (congrArg c (ofNat_fin_zero m))) (Subtype.ext (congrArg c (ofNat_fin_self m)))

open Classical in
theorem walkMonodromy_cycleWalk (ε : SimplicialBoolCocycle K)
    (hface : ∀ i : Fin m, ({c i, c (i + 1)} : Finset E) ∈ K.faces)
    (hne : ∀ i : Fin m, c i ≠ c (i + 1)) :
    ε.walkMonodromy (cycleWalk hface hne) = ε.loopMonodromy c := by
  rw [cycleWalk, walkMonodromy_copy, walkMonodromy_natChainWalk, ε.loopMonodromy_eq_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofNat_fin_add_one, Fin.ofNat_val_eq_self]

end Cycle

end DifferentialGeometry.Topology.PiecewiseLinear

end

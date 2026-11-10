/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CocycleWalkLift

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Set SimpleGraph

def closedWalkPow {V : Type*} {G : SimpleGraph V} {u : V} (γ : G.Walk u u) :
    ℕ → G.Walk u u
  | 0 => Walk.nil
  | k + 1 => γ.append (closedWalkPow γ k)

def closedWalkZPow {V : Type*} {G : SimpleGraph V} {u : V} (γ : G.Walk u u) : ℤ → G.Walk u u
  | Int.ofNat k => closedWalkPow γ k
  | Int.negSucc k => closedWalkPow γ.reverse (k + 1)

theorem closedWalkZPow_natCast {V : Type*} {G : SimpleGraph V} {u : V} (γ : G.Walk u u) (k : ℕ) :
    closedWalkZPow γ (k : ℤ) = closedWalkPow γ k := rfl

theorem closedWalkZPow_negSucc {V : Type*} {G : SimpleGraph V} {u : V} (γ : G.Walk u u) (k : ℕ) :
    closedWalkZPow γ (Int.negSucc k) = closedWalkPow γ.reverse (k + 1) := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

namespace SimplicialBoolCocycle

variable (ε : SimplicialBoolCocycle K)

theorem walkMonodromy_closedWalkPow {u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk u u) (k : ℕ) :
    ε.walkMonodromy (closedWalkPow γ k) = (k : ZMod 2) * ε.walkMonodromy γ := by
  induction k with
  | zero => rw [closedWalkPow, ε.walkMonodromy_nil, Nat.cast_zero, zero_mul]
  | succ k ih =>
      rw [closedWalkPow, ε.walkMonodromy_append, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]

theorem walkMonodromy_closedWalkZPow {u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk u u) (k : ℤ) :
    ε.walkMonodromy (closedWalkZPow γ k) = (k : ZMod 2) * ε.walkMonodromy γ := by
  cases k with
  | ofNat k =>
      have hk : (Int.ofNat k) = (k : ℤ) := rfl
      rw [hk, closedWalkZPow_natCast, ε.walkMonodromy_closedWalkPow, Int.cast_natCast]
  | negSucc k =>
      rw [closedWalkZPow_negSucc, ε.walkMonodromy_closedWalkPow, ε.walkMonodromy_reverse]
      rw [show ((Int.negSucc k : ℤ) : ZMod 2) = ((k + 1 : ℕ) : ZMod 2) by
        rw [Int.negSucc_eq]
        push_cast
        ring_nf
        exact CharTwo.sub_eq_add _ _]

theorem walkMonodromy_conjugate {u v : K.vertices}
    (q : (SimplicialComplex.edgeGraph K).Walk u v)
    (r : (SimplicialComplex.edgeGraph K).Walk v v) :
    ε.walkMonodromy (q.append (r.append q.reverse)) = ε.walkMonodromy r := by
  rw [ε.walkMonodromy_append, ε.walkMonodromy_append, ε.walkMonodromy_reverse,
    add_comm (ε.walkMonodromy r), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

variable [FiniteDimensional ℝ E] [Finite K.faces]

open Classical in
theorem walkParity_eq_of_homotopic {u w : K.vertices}
    (p q : (SimplicialComplex.edgeGraph K).Walk u w)
    (hpq : (walkPath p).Homotopic (walkPath q)) :
    ε.walkParity p = ε.walkParity q := by
  obtain ⟨Γp, hΓp⟩ := ε.exists_walkLift p false
  obtain ⟨Γq, hΓq⟩ := ε.exists_walkLift q false
  let exp : ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ⟨vertexPoint K u, false⟩
  let eyp0 : ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ⟨vertexPoint K w, Bool.xor false (ε.walkParity p)⟩
  let eyq0 : ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ⟨vertexPoint K w, Bool.xor false (ε.walkParity q)⟩
  let ex : ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {vertexPoint K u} := ⟨exp, rfl⟩
  let eyp : ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {vertexPoint K w} := ⟨eyp0, rfl⟩
  let eyq : ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {vertexPoint K w} := ⟨eyq0, rfl⟩
  let f : C(ε.toBoolCocycle.toFiberBundleCore.TotalSpace, K.space) :=
    ⟨ε.toBoolCocycle.toFiberBundleCore.proj, (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).continuous⟩
  have hmapP : (Path.Homotopic.Quotient.mk Γp).map f =
      Path.Homotopic.Quotient.mk (walkPath p) := by
    rw [← Path.Homotopic.Quotient.mk_map Γp f]
    apply Quotient.sound
    rw [show Γp.map f.continuous = walkPath p by
      ext t
      exact congrArg Subtype.val (hΓp t)]
  have hmapQ : (Path.Homotopic.Quotient.mk Γq).map f =
      Path.Homotopic.Quotient.mk (walkPath q) := by
    rw [← Path.Homotopic.Quotient.mk_map Γq f]
    apply Quotient.sound
    rw [show Γq.map f.continuous = walkPath q by
      ext t
      exact congrArg Subtype.val (hΓq t)]
  have hp : (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).monodromy (Path.Homotopic.Quotient.mk (walkPath p)) ex = eyp := by
    refine (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).monodromy_eq_of_map_eq
      (Γ := Path.Homotopic.Quotient.mk Γp) ?_
    rw [hmapP, Path.Homotopic.Quotient.cast_rfl_rfl]
  have hq : (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).monodromy (Path.Homotopic.Quotient.mk (walkPath q)) ex = eyq := by
    refine (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).monodromy_eq_of_map_eq
      (Γ := Path.Homotopic.Quotient.mk Γq) ?_
    rw [hmapQ, Path.Homotopic.Quotient.cast_rfl_rfl]
  have hclasses : Path.Homotopic.Quotient.mk (walkPath p) =
      Path.Homotopic.Quotient.mk (walkPath q) := Quotient.sound hpq
  have hpoints : eyp = eyq := by
    rw [← hp, ← hq, hclasses]
  simpa [eyp, eyq, eyp0, eyq0] using
    congrArg (fun z : ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {vertexPoint K w} => z.1.2) hpoints

open Classical in
theorem walkMonodromy_eq_of_homotopic {u w : K.vertices}
    (p q : (SimplicialComplex.edgeGraph K).Walk u w)
    (hpq : (walkPath p).Homotopic (walkPath q)) :
    ε.walkMonodromy p = ε.walkMonodromy q := by
  rw [← ε.boolZMod2_walkParity p, ← ε.boolZMod2_walkParity q,
    ε.walkParity_eq_of_homotopic p q hpq]

open Classical in
theorem walkMonodromy_eq_zero_or_eq_of_homotopic_conjugate_zpow {v₀ u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀)
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (q : (SimplicialComplex.edgeGraph K).Walk u v₀) (k : ℤ)
    (hp : (walkPath p).Homotopic
      (walkPath (q.append ((closedWalkZPow γ k).append q.reverse)))) :
    ε.walkMonodromy p = 0 ∨ ε.walkMonodromy p = ε.walkMonodromy γ := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [ε.walkMonodromy_eq_of_homotopic p _ hp, ε.walkMonodromy_conjugate,
    ε.walkMonodromy_closedWalkZPow]
  rcases hx ((k : ZMod 2)) with hk | hk
  · exact Or.inl (by rw [hk, zero_mul])
  · exact Or.inr (by rw [hk, one_mul])

open Classical in
theorem walkMonodromy_eq_zero_or_eq_of_homotopic_conjugate_pow {v₀ u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀)
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (q : (SimplicialComplex.edgeGraph K).Walk u v₀) (k : ℕ)
    (hp : (walkPath p).Homotopic
      (walkPath (q.append ((closedWalkPow γ k).append q.reverse)))) :
    ε.walkMonodromy p = 0 ∨ ε.walkMonodromy p = ε.walkMonodromy γ := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [ε.walkMonodromy_eq_of_homotopic p _ hp, ε.walkMonodromy_conjugate,
    ε.walkMonodromy_closedWalkPow]
  rcases hx (k : ZMod 2) with hk | hk
  · exact Or.inl (by rw [hk, zero_mul])
  · exact Or.inr (by rw [hk, one_mul])

end SimplicialBoolCocycle

end DifferentialGeometry.Topology.PiecewiseLinear

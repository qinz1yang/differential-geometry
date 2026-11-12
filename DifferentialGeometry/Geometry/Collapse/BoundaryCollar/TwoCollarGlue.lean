module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.InnerCollarSublevel
public import DifferentialGeometry.Topology.Manifold.RegularLevel.BoundaryProduct
public import DifferentialGeometry.Topology.Manifold.RegularLevel.Blend
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.LatticeIntervals
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}

theorem CuspEmbedding.exists_diffeomorph_torus_Icc_of_regular {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {Y : Set W.Carrier} {u : W.Carrier → ℝ} {a b : ℝ}
    (hab : a < b) (hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ u)
    (hreg : ∀ x, mfderiv W.model 𝓘(ℝ, ℝ) u x ≠ 0) (hXa : ∀ x ∈ X, u x = a)
    (hYb : ∀ x ∈ Y, u x = b) (hbd : ∀ x, W.model.IsBoundaryPoint x → x ∈ X ∨ x ∈ Y)
    (hY : Y.Nonempty) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞,
      (∀ p, u (D p) = p.2.1) ∧ (∀ p, D p ∈ X ↔ p.2.1 = a) ∧ ∀ p, D p ∈ Y ↔ p.2.1 = b := by
  obtain ⟨hj, hjinj, hjd, hjbd⟩ := e.boundary_param
  have hmem : ∀ x, x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) ↔ x ∈ X :=
    fun x => Set.ext_iff.mp e.boundary_image x
  have hja : ∀ t : Topology.Torus, u (e.toFun (t, halfZero)) = a := fun t =>
    hXa _ ((hmem _).mp (mem_range_self t))
  have hbd' : ∀ x, W.model.IsBoundaryPoint x →
      x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) ∨ x ∈ Y := fun x hx =>
    (hbd x hx).imp_left (hmem x).mpr
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  cases W with
  | mk k M orientation =>
    cases k with
    | closed =>
      obtain ⟨t₀⟩ := (inferInstance : Nonempty Topology.Torus)
      have hh := ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 3) (M := M)
      have hb : e.toFun (t₀, halfZero) ∈ (𝓡 3).boundary M := hjbd t₀
      rw [hh] at hb
      exact hb.elim
    | withBoundary =>
      obtain ⟨D, hDu, hDX, hDY⟩ :=
        exists_diffeomorph_prod_Icc_of_boundary_param (m := 2) (J := torusModel) (T := Topology.Torus) hdim
          hab hu hreg hYb hY (k := K + 1) (by omega) hj hjinj hjd hjbd hja hbd'
      exact ⟨D, hDu, fun p => (hmem _).symm.trans (hDX p), hDY⟩

theorem CuspEmbedding.exists_diffeomorph_torus_Icc_of_two_collars {Xi Xj : Set W.Carrier}
    (ei : CuspEmbedding W g K δ Xi) (ej : CuspEmbedding W g K δ Xj)
    {Fi Fj : W.Carrier → ℝ} {ai aj c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (hFi : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fi) (hFj : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fj)
    (hXi : ∀ x ∈ Xi, Fi x = ai) (hai : ai < c₁) (hXj : ∀ x ∈ Xj, Fj x = aj)
    (hXjc : ∀ x ∈ Xj, c₂ ≤ Fi x)
    (hbd : ∀ x, W.model.IsBoundaryPoint x → x ∈ Xi ∨ x ∈ Xj)
    (hregi : ∀ x, Fi x < c₁ → mfderiv W.model 𝓘(ℝ, ℝ) Fi x ≠ 0)
    (hregj : ∀ x, c₂ < Fi x → mfderiv W.model 𝓘(ℝ, ℝ) Fj x ≠ 0)
    (htr : ∀ x, c₁ ≤ Fi x → Fi x ≤ c₂ → ∃ v : TangentSpace W.model x,
      0 < (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fi x v) ∧
        (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fj x v) < 0) :
    ∃ (u : W.Carrier → ℝ) (C a b : ℝ) (hab : a < b), ContMDiff W.model 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, mfderiv W.model 𝓘(ℝ, ℝ) u x ≠ 0) ∧ (∀ x, Fi x ≤ c₁ → u x = Fi x) ∧
      (∀ x, c₂ ≤ Fi x → u x = C - Fj x) ∧
      haveI : Fact (a < b) := ⟨hab⟩
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞,
        (∀ p, u (D p) = p.2.1) ∧ (∀ p, D p ∈ Xi ↔ p.2.1 = a) ∧ ∀ p, D p ∈ Xj ↔ p.2.1 = b := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty Topology.Torus)
  have hx₀ : ej.toFun (t₀, halfZero) ∈ Xj := by
    have h : ej.toFun (t₀, halfZero) ∈ range (fun t : Topology.Torus => ej.toFun (t, halfZero)) :=
      mem_range_self t₀
    rwa [ej.boundary_image] at h
  have : Nonempty W.Carrier := ⟨ej.toFun (t₀, halfZero)⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ x, Fj x ≤ M₀ := by
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      hFj.continuous.continuousOn
    exact ⟨Fj x₀, fun x => hx₀ (mem_univ x)⟩
  set C : ℝ := c₂ + M₀ with hC
  have hg₂ : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun x => C - Fj x) := contMDiff_const.sub hFj
  have hdg₂ : ∀ x (v : TangentSpace W.model x),
      (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) (fun x => C - Fj x) x v) =
        -(show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fj x v) := by
    intro x v
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv W.model 𝓘(ℝ, ℝ) Fj x with hL
    have h : HasMFDerivAt W.model 𝓘(ℝ, ℝ) (fun x => C - Fj x) x
        ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) - L) :=
      (hasMFDerivAt_const C x).sub ((hFj x).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h.mfderiv]
    change (0 - L) v = -L v
    exact zero_sub (L v)
  obtain ⟨u, hu, hureg, hu₁, hu₂⟩ := exists_regular_blend (I := W.model) (g₁ := Fi)
    (g₂ := fun x => C - Fj x) hc hFi hg₂ hregi
    (fun x hx h0 => hregj x hx (by
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 := hdg₂ x v
      rw [h0] at h1
      change (0 : ℝ) = -(show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fj x v) at h1
      change (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fj x v) = 0
      linarith))
    (fun x _ hx => by linarith [hM₀ x])
    (fun x h1 h2 => by
      obtain ⟨v, hv₁, hv₂⟩ := htr x h1 h2
      refine ⟨v, hv₁, ?_⟩
      rw [hdg₂]
      linarith)
  have hab : ai < C - aj := by
    have h1 := hXj _ hx₀
    have h2 := hM₀ (ej.toFun (t₀, halfZero))
    linarith
  have huXi : ∀ x ∈ Xi, u x = ai := fun x hx => by
    rw [hu₁ x (by rw [hXi x hx]; exact hai.le), hXi x hx]
  have huXj : ∀ x ∈ Xj, u x = C - aj := fun x hx => by
    rw [hu₂ x (hXjc x hx), hXj x hx]
  exact ⟨u, C, ai, C - aj, hab, hu, hureg, hu₁, hu₂,
    ei.exists_diffeomorph_torus_Icc_of_regular hab hu hureg huXi huXj hbd ⟨_, hx₀⟩⟩

end DifferentialGeometry.Geometry.Collapse

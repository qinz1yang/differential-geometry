/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.Piecewise
public import DifferentialGeometry.Topology.PiecewiseLinear.MoiseChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.ToroidalShell

@[expose] public section

open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

private abbrev ShellCircle := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
private abbrev ShellModel := (ShellCircle × ShellCircle) × Set.Icc (0 : ℝ) 1

private theorem frontier_eq_inter_closure_diff
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsClosed S₁) (hsub : S₁ ⊆ interior S₂) :
    frontier S₁ = S₁ ∩ closure (S₂ \ S₁) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [frontier_eq_closure_inter_closure] at hx
    have hxS₁ : x ∈ S₁ := hS₁.closure_eq ▸ hx.1
    refine ⟨hxS₁, ?_⟩
    rw [mem_closure_iff]
    intro U hU hxU
    have hxint : x ∈ interior S₂ := hsub hxS₁
    have hU' : IsOpen (U ∩ interior S₂) := hU.inter isOpen_interior
    have hxU' : x ∈ U ∩ interior S₂ := ⟨hxU, hxint⟩
    obtain ⟨y, hyU, hyc⟩ := mem_closure_iff.mp hx.2 (U ∩ interior S₂) hU' hxU'
    exact ⟨y, hyU.1, ⟨interior_subset hyU.2, hyc⟩⟩
  · intro x hx
    have hxS₁ : x ∈ S₁ := hx.1
    have hxX : x ∈ closure (S₂ \ S₁) := hx.2
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hxS₁, ?_⟩
    exact closure_mono (by
      intro y hy
      exact hy.2) hxX

private theorem solidTorus_union_shell
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₂ : IsClosed S₂) (hsub : S₁ ⊆ interior S₂) :
    S₂ = S₁ ∪ closure (S₂ \ S₁) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases h₁ : x ∈ S₁
    · exact Or.inl h₁
    · exact Or.inr (subset_closure ⟨hx, h₁⟩)
  · intro x hx
    obtain hx | hx := hx
    · exact interior_subset (hsub hx)
    · exact closure_minimal (fun y hy => hy.1) hS₂ hx

open Classical in
private theorem shell_projection_eq_self_on_frontier
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hfrontier : frontier S₁ = S₁ ∩ closure (S₂ \ S₁))
    (φ : ShellModel ≃ₜ closure (S₂ \ S₁))
    (h0 : frontier S₁ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}))
    (z : Set.Icc (0 : ℝ) 1) (hz : (z : ℝ) = 0) :
    ∀ (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ frontier S₁),
      (φ ((φ.symm (⟨x, hfrontier ▸ hx |>.2⟩ : closure (S₂ \ S₁))).1, z) :
        EuclideanSpace ℝ (Fin 3)) = x := by
  intro x hx
  have hxX : x ∈ closure (S₂ \ S₁) := (hfrontier ▸ hx).2
  obtain ⟨y, ⟨q, hq, hqφ⟩, hxy⟩ := h0 ▸ hx
  have hy : y = (⟨x, hxX⟩ : closure (S₂ \ S₁)) := by
    apply Subtype.ext
    exact hxy
  have hqeq : q = φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁)) := by
    apply φ.injective
    rw [φ.apply_symm_apply]
    exact hqφ.trans hy
  have hqzero : (q.2 : ℝ) = 0 := hq
  have hqz : q.2 = z := Subtype.ext (hqzero.trans hz.symm)
  have harg : ((φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁))).1, z) = q := by
    apply Prod.ext
    · exact (congrArg Prod.fst hqeq).symm
    · exact hqz.symm
  change (φ ((φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁))).1, z) :
    EuclideanSpace ℝ (Fin 3)) = x
  rw [harg]
  exact (congrArg Subtype.val hqφ).trans hxy

open Classical in
private theorem shell_coordinate_zero_on_frontier
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hfrontier : frontier S₁ = S₁ ∩ closure (S₂ \ S₁))
    (φ : ShellModel ≃ₜ closure (S₂ \ S₁))
    (h0 : frontier S₁ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}))
    (z : Set.Icc (0 : ℝ) 1) (hz : (z : ℝ) = 0)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ frontier S₁) :
    (φ.symm (⟨x, hfrontier ▸ hx |>.2⟩ : closure (S₂ \ S₁))).2 = z := by
  have hxX : x ∈ closure (S₂ \ S₁) := (hfrontier ▸ hx).2
  obtain ⟨y, ⟨q, hq, hqφ⟩, hxy⟩ := h0 ▸ hx
  have hy : y = (⟨x, hxX⟩ : closure (S₂ \ S₁)) := by
    apply Subtype.ext
    exact hxy
  have hqeq : q = φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁)) := by
    apply φ.injective
    rw [φ.apply_symm_apply]
    exact hqφ.trans hy
  apply Subtype.ext
  have hqzero : (q.2 : ℝ) = 0 := hq
  have hzero : ((φ.symm (⟨x, hxX⟩ : closure (S₂ \ S₁))).2 : ℝ) = 0 := by
    rw [← congrArg Prod.snd hqeq]
    exact hqzero
  exact hzero.trans hz.symm

open Classical in
theorem homotopyEquiv_inclusion_of_isToroidalShell
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hsub : S₁ ⊆ interior S₂)
    (hshell : IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂)) :
    ∃ (e : S₂ ≃ₕ S₁), Function.LeftInverse e
      (⟨Set.inclusion (show S₁ ⊆ S₂ from fun _x hx => interior_subset (hsub hx)),
        continuous_inclusion (show S₁ ⊆ S₂ from fun _x hx => interior_subset (hsub hx))⟩ :
        C(S₁, S₂)) := by
  obtain ⟨φ, hfront, hback⟩ := hshell
  exact DifferentialGeometry.Topology.homotopyEquiv_inclusion_of_isShell
    hS₁ hS₂ hsub φ hfront hback

end DifferentialGeometry.Topology.PiecewiseLinear

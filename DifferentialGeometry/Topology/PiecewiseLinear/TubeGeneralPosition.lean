/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.GDelta.Basic
public import DifferentialGeometry.Analysis.Normed.Affine.AffineSubspace
public import DifferentialGeometry.Topology.Metric.LocalHalfSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.Derived
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary

@[expose] public section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_mem_forall_notMem_of_finite {𝒮 : Set (Set E3)} (h𝒮 : 𝒮.Finite)
    (hcl : ∀ B ∈ 𝒮, IsClosed B) (hint : ∀ B ∈ 𝒮, interior B = ∅) {O : Set E3} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ x ∈ O, ∀ B ∈ 𝒮, x ∉ B := by
  classical
  have hZ : interior (⋃₀ 𝒮) = ∅ := by
    have hSc : IsClosed (⋃₀ 𝒮) := h𝒮.isClosed_sUnion hcl
    have hnow : IsNowhereDense (⋃₀ 𝒮) := by
      let _ : Finite 𝒮 := h𝒮.to_subtype
      have := IsNowhereDense.iUnion (f := fun B : 𝒮 => (B : Set E3)) (fun B => by
        rw [IsClosed.isNowhereDense_iff (hcl B B.2)]
        exact hint B B.2)
      simpa [Set.sUnion_eq_iUnion] using this
    rwa [IsNowhereDense, hSc.closure_eq] at hnow
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := hne
  have hsub : O ⊆ ⋃₀ 𝒮 := fun y hy => by
    obtain ⟨B, hB, hyB⟩ := hno y hy
    exact ⟨B, hB, hyB⟩
  have := interior_maximal hsub hO hx
  rw [hZ] at this
  exact this

theorem interior_affineSpan_eq_empty {s : Finset E3} (hs : s.card ≤ 3) :
    interior (affineSpan ℝ (s : Set E3) : Set E3) = ∅ := by
  classical
  rcases s.eq_empty_or_nonempty with h0 | hpos
  · subst h0
    simp
  have hsne : affineSpan ℝ (s : Set E3) ≠ ⊤ := by
    intro htop
    have hdir := congrArg AffineSubspace.direction htop
    rw [direction_affineSpan, AffineSubspace.direction_top] at hdir
    have hfin := congrArg (fun S : Submodule ℝ E3 => Module.finrank ℝ S) hdir
    simp only [finrank_top, finrank_euclideanSpace_fin] at hfin
    obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by
      have := Finset.card_pos.mpr hpos
      omega⟩
    have hle := finrank_vectorSpan_image_finset_le ℝ (id : E3 → E3) s hn
    rw [Finset.image_id] at hle
    omega
  exact AffineSubspace.interior_eq_empty hsne

theorem interior_setOf_inner_eq_eq_empty {n : E3} (hn : n ≠ 0) (c : ℝ) :
    interior {x : E3 | inner ℝ n x = c} = ∅ := by
  classical
  let p : E3 := (c / ‖n‖ ^ 2) • n
  have hp : inner ℝ n p = c := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)]
  let L : E3 →ₗ[ℝ] ℝ := innerₗ E3 n
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hnker : n ∈ LinearMap.ker L := by rw [htop]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hnker
    exact hn (by simpa [L, innerₗ_apply_apply] using hnker)
  have hs : AffineSubspace.mk' p (LinearMap.ker L) ≠ ⊤ := by
    intro htop
    apply hker
    have := congrArg AffineSubspace.direction htop
    simpa using this
  have hset : {x : E3 | inner ℝ n x = c} =
      (AffineSubspace.mk' p (LinearMap.ker L) : Set E3) := by
    ext x
    change inner ℝ n x = c ↔ x - p ∈ LinearMap.ker L
    change inner ℝ n x = c ↔ inner ℝ n (x - p) = 0
    rw [inner_sub_right, hp, sub_eq_zero]
  rw [hset]
  exact AffineSubspace.interior_eq_empty hs

theorem notMem_segment_of_notMem_affineSpan {u v e : E3} (hue : u ≠ e)
    (hv : v ∉ affineSpan ℝ ({u, e} : Set E3)) : e ∉ segment ℝ u v := by
  intro he
  rw [segment_eq_image'] at he
  obtain ⟨t, ⟨ht0, -⟩, heq⟩ := he
  rcases ht0.lt_or_eq with htpos | htz
  · apply hv
    have hv' : v = AffineMap.lineMap u e (1 / t) := by
      rw [AffineMap.lineMap_apply_module', ← heq]
      rw [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ htpos.ne', one_smul]
      abel
    rw [hv']
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · subst htz
    simp only [zero_smul, add_zero] at heq
    exact hue heq

theorem disjoint_segment_of_notMem_affineSpan {u v e₁ e₂ : E3}
    (hu : u ∉ affineSpan ℝ ({e₁, e₂} : Set E3))
    (hv : v ∉ affineSpan ℝ ({u, e₁, e₂} : Set E3)) :
    Disjoint (segment ℝ u v) (segment ℝ e₁ e₂) := by
  refine Set.disjoint_left.mpr fun x hxuv hxe => ?_
  have hxA : x ∈ affineSpan ℝ ({e₁, e₂} : Set E3) :=
    convexHull_subset_affineSpan _ (by rw [convexHull_pair]; exact hxe)
  rw [segment_eq_image'] at hxuv
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hxuv
  rcases ht0.lt_or_eq with htpos | htz
  · apply hv
    have hsub : affineSpan ℝ ({e₁, e₂} : Set E3) ≤ affineSpan ℝ ({u, e₁, e₂} : Set E3) :=
      affineSpan_mono ℝ (subset_insert _ _)
    have huA : u ∈ affineSpan ℝ ({u, e₁, e₂} : Set E3) :=
      mem_affineSpan ℝ (mem_insert _ _)
    have hv' : v = AffineMap.lineMap u (u + t • (v - u)) (1 / t) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, one_div,
        inv_mul_cancel₀ htpos.ne', one_smul]
      abel
    rw [hv']
    exact AffineMap.lineMap_mem _ huA (hsub hxA)
  · subst htz
    simp only [zero_smul, add_zero] at hxA
    exact hu hxA

theorem card_le_three_of_interior_eq_empty (L : Geometry.SimplicialComplex ℝ E3)
    (hint : interior L.space = ∅) {σ : Finset E3} (hσ : σ ∈ L.faces) : σ.card ≤ 3 := by
  have hind := L.indep hσ
  have hle := hind.card_le_finrank_succ
  have hle2 := (vectorSpan ℝ (range ((↑) : σ → E3))).finrank_le
  rw [Fintype.card_coe] at hle
  rw [finrank_euclideanSpace_fin] at hle2
  by_contra hgt
  have h4 : σ.card = Module.finrank ℝ E3 + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hopen := interior_convexHull_eq_openSimplex hind h4
  have hmem : σ.centroid ℝ id ∈ interior L.space :=
    interior_mono (L.convexHull_subset_space hσ) (hopen ▸ centroid_mem_openSimplex hne)
  rw [hint] at hmem
  exact hmem

theorem exists_card_eq_three_inter_ball_subset (L : Geometry.SimplicialComplex ℝ E3)
    [Finite L.faces] (hint : interior L.space = ∅) {p q x : E3} (hx : x ∈ L.space)
    (hxs : x ∈ segment ℝ p q)
    (hedge : ∀ σ ∈ L.faces, σ.card ≤ 2 → Disjoint (segment ℝ p q) (convexHull ℝ (σ : Set E3))) :
    ∃ τ ∈ L.faces, τ.card = 3 ∧ x ∈ convexHull ℝ (τ : Set E3) ∧
      ∃ ρ > 0, L.space ∩ ball x ρ ⊆ convexHull ℝ (τ : Set E3) := by
  classical
  obtain ⟨τ, hτ, hxτ⟩ := exists_face_mem_openSimplex L hx
  have hxτc : x ∈ convexHull ℝ (τ : Set E3) := openSimplex_subset_convexHull τ hxτ
  have hτ3 : τ.card = 3 := by
    have hle := card_le_three_of_interior_eq_empty L hint hτ
    by_contra hne
    exact Set.disjoint_left.mp (hedge τ hτ (by omega)) hxs hxτc
  set far := ⋃ σ ∈ {σ ∈ L.faces | x ∉ convexHull ℝ (σ : Set E3)}, convexHull ℝ (σ : Set E3)
    with hfar
  have hfarc : IsClosed far := by
    have hfin : {σ ∈ L.faces | x ∉ convexHull ℝ (σ : Set E3)}.Finite :=
      (Set.toFinite L.faces).subset fun σ hσ => hσ.1
    exact hfin.isClosed_biUnion fun σ _ =>
      (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hxfar : x ∉ far := by
    intro h
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp h
    exact hσ.2 hxσ
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hfarc.isOpen_compl x hxfar
  refine ⟨τ, hτ, hτ3, hxτc, ρ, hρ, ?_⟩
  rintro y ⟨hyL, hyb⟩
  obtain ⟨σ, hσ, hyσ⟩ := L.mem_space_iff.mp hyL
  have hxσ : x ∈ convexHull ℝ (σ : Set E3) := by
    by_contra hxσ
    exact hρsub hyb (mem_iUnion₂.mpr ⟨σ, ⟨hσ, hxσ⟩, hyσ⟩)
  have hτσ := face_subset_of_mem_openSimplex_of_mem_convexHull L hτ hσ hxτ hxσ
  have hσ3 := card_le_three_of_interior_eq_empty L hint hσ
  have heq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
  rw [heq]
  exact hyσ

theorem inter_ball_eq_of_frontier_subset_plane {X : Set E3} {a n q : E3} {ρ : ℝ}
    (hXc : IsClosed X) (hXcl : closure (interior X) = X) (ha : a ∈ frontier X) (hn : n ≠ 0)
    (hfr : frontier X ∩ ball a ρ ⊆ {x | inner ℝ n (x - a) = 0}) (hq : q ∈ ball a ρ)
    (hqn : 0 < inner ℝ n (q - a)) (hqX : q ∉ X) :
    X ∩ ball a ρ = {x | inner ℝ n (x - a) ≤ 0} ∩ ball a ρ := by
  exact DifferentialGeometry.Topology.Metric.inter_ball_eq_of_frontier_subset_plane
    hXc hXcl ha hn hfr hq hqn hqX

end DifferentialGeometry.Topology.PiecewiseLinear

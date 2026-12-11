/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Homology.CompactChainSupport
public import DifferentialGeometry.Topology.Homology.FirstHomologyProduct
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.Simplex.NormedBall
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereHomologyTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.TorusSubsurfaceCarrier
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitDerivedNeighborhoodDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.ExhaustionGeneral
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
public import DifferentialGeometry.Topology.Homology.HurewiczOne
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceBallVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomologyTopology
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleIntersection
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereDisk
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies
public import DifferentialGeometry.Topology.PiecewiseLinear.Product
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
public import DifferentialGeometry.Topology.Homology.FirstHomologyAdditiveMap
public import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorusComplementHomology
public import DifferentialGeometry.Topology.ThreeManifold.TorusCurve
public import DifferentialGeometry.Topology.PiecewiseLinear.DisjointRimDiskFamily
public import DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
public import DifferentialGeometry.Topology.PiecewiseLinear.OneManifoldClassification
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSpanningTrees

import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open Set Topology
open scoped BigOperators ContinuousMap

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {φ : E3 → Y} {S : Set Y}

open Classical in
theorem IsPLTorus.range_integralSingularHomologyMap_le_or_eq_bot_of_disjoint {ι : Type*} [Finite ι]
    {Θ K W : Set E3} {C : ι → Set E3} (hΘ : IsPLTorus Θ) (hK : IsPLSphere 1 K) (hKΘ : K ⊆ Θ)
    (hKsep : IsPreconnected (Θ \ K)) (hC : ∀ i, IsPLSphere 1 (C i)) (hCΘ : ∀ i, C i ⊆ Θ)
    (hCd : Pairwise fun i j => Disjoint (C i) (C j)) (hCK : ∀ i, Disjoint (C i) K)
    (hWΘ : W ⊆ Θ) (hWc : IsClosed W) (hWK : Disjoint W K)
    (hWfr : W ∩ closure (Θ \ W) ⊆ ⋃ i, C i) (hφ : ContinuousOn φ Θ) (hφi : InjOn φ Θ)
    (hS : φ '' Θ ⊆ S) :
    (∃ i, LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion ((image_mono hWΘ).trans hS), continuous_inclusion _⟩ : C(φ '' W, S))) ≤
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion ((image_mono (hCΘ i)).trans hS), continuous_inclusion _⟩ : C(φ '' C i, S)))) ∨
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion ((image_mono hWΘ).trans hS), continuous_inclusion _⟩ : C(φ '' W, S))) = ⊥ := by
  obtain ⟨L, hLfin, hL, hLc, hLT⟩ := hΘ.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hLo := hL.isOrientable_euclidean_three L hLc
  have hβ := hΘ.bettiOne_le_two
  rw [← hLT] at hβ
  have hχ := hL.eulerChar_eq_two_sub_bettiOne_of_isOrientable L hLc hLo
  have hKL : K ⊆ L.space := by
    rw [hLT]
    exact hKΘ
  have hKsep' : IsPreconnected (L.space \ K) := by
    rw [hLT]
    exact hKsep
  have hZc : IsClosed (W ∪ ⋃ i, C i) :=
    hWc.union (isClosed_iUnion_of_finite fun i => (hC i).isPolyhedron.isClosed)
  have hKZ : K ⊆ (W ∪ ⋃ i, C i)ᶜ := by
    rintro x hxK (hxW | hxC)
    · exact disjoint_left.mp hWK hxW hxK
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxC
      exact disjoint_left.mp (hCK i) hi hxK
  have hU : L.space \ (W ∪ ⋃ i, C i) ∈ 𝓝ˢ[L.space] K :=
    mem_nhdsSetWithin.mpr ⟨_, hZc.isOpen_compl, hKZ, fun x hx => ⟨hx.2, hx.1⟩⟩
  obtain ⟨R, hRfin, hR, -, hRc, hRχ, N, ρ, -, -, hNU, -, hρ, -, -, -, hRbd, -, hcover,
      hKm, hKp, hdis⟩ := hL.exists_connected_annulus_complement L hLo hK hKL hKsep' hU
  let _ : Finite R.faces := hRfin.to_subtype
  have hRbd' := hRbd.trans (show ρ '' (K ×ˢ {(-1 : ℝ), 1}) =
      ρ '' (K ×ˢ {(-1 : ℝ)}) ∪ ρ '' (K ×ˢ {(1 : ℝ)}) by
    rw [← singleton_union, prod_union, image_union])
  have hRχ0 : eulerChar R = 0 := by
    have hle := hR.eulerChar_nonpos_of_boundary_eq_union R hRc hKm hKp hdis hRbd'
    omega
  obtain ⟨h, hh, hh0, hh1⟩ :=
    hR.exists_isPLHomeomorphOn_annulus_of_eulerChar_eq_zero R hRc hRχ0 hKm hKp hdis hRbd'
  have hρN : ρ '' (K ×ˢ Icc (-1 : ℝ) 1) = N := hρ.image_eq
  have hKIcc : ∀ t ∈ ({(-1 : ℝ), 1} : Set ℝ), t ∈ Icc (-1 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
  have hbdN : ρ '' (K ×ˢ {(-1 : ℝ)}) ∪ ρ '' (K ×ˢ {(1 : ℝ)}) ⊆ N := by
    rw [← hρN]
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨y, ⟨hy.1, hKIcc _ (Or.inl hy.2)⟩, rfl⟩
    · exact ⟨y, ⟨hy.1, hKIcc _ (Or.inr hy.2)⟩, rfl⟩
  have hRΘ : R.space ⊆ Θ := by
    intro x hx
    have hxL : x ∈ L.space := by
      rw [← hcover]
      exact Or.inr hx
    rwa [hLT] at hxL
  have hNΘ : N ⊆ Θ := by
    intro x hx
    have hxL : x ∈ L.space := by
      rw [← hcover]
      exact Or.inl hx
    rwa [hLT] at hxL
  have hsubR : ∀ X ⊆ Θ, Disjoint X N → X ⊆ R.space := by
    intro X hXΘ hXN x hx
    have hxL : x ∈ L.space := by
      rw [hLT]
      exact hXΘ hx
    rw [← hcover] at hxL
    exact hxL.resolve_left (disjoint_left.mp hXN hx)
  have hWN : Disjoint W N := disjoint_left.mpr fun x hxW hxN => (hNU hxN).2 (Or.inl hxW)
  have hCN : ∀ i, Disjoint (C i) N := fun i =>
    disjoint_left.mpr fun x hxC hxN => (hNU hxN).2 (Or.inr (mem_iUnion.mpr ⟨i, hxC⟩))
  have hWR : W ⊆ R.space := hsubR W hWΘ hWN
  have hCR : ∀ i, C i ⊆ R.space := fun i => hsubR (C i) (hCΘ i) (hCN i)
  have hhs : IsPLHomeomorphOn (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
      R.space (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := hh.symm
  have hopen : ∀ x ∈ R.space, x ∉ N →
      Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) x ∈
        stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1 := by
    intro x hxR hxN
    have hyA := hhs.bijOn.mapsTo hxR
    have hhy := hh.bijOn.invOn_invFunOn.2 hxR
    refine ⟨hyA.1, lt_of_le_of_ne hyA.2.1 fun h0 => hxN ?_,
      lt_of_le_of_ne hyA.2.2 fun h1 => hxN ?_⟩
    · have hx0 : x ∈ h '' (stdSimplexBoundary 2 ×ˢ ({0} : Set ℝ)) := ⟨_, ⟨hyA.1, h0.symm⟩, hhy⟩
      rw [hh0] at hx0
      exact hbdN (Or.inl hx0)
    · have hx1 : x ∈ h '' (stdSimplexBoundary 2 ×ˢ ({1} : Set ℝ)) := ⟨_, ⟨hyA.1, h1⟩, hhy⟩
      rw [hh1] at hx1
      exact hbdN (Or.inr hx1)
  have hC' : ∀ i,
      IsPLSphere 1 (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C i) :=
    fun i => (hC i).of_isPLHomeomorphOn (hhs.restrict (hC i).isPolyhedron (hCR i))
  have hhC' : ∀ i,
      h '' (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C i) = C i :=
    fun i => LeftInvOn.image_image (hh.bijOn.invOn_invFunOn.2.mono (hCR i))
  have hC'A : ∀ i, Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C i ⊆
      stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1 := by
    rintro i _ ⟨x, hx, rfl⟩
    exact hopen x (hCR i hx) (disjoint_left.mp (hCN i) hx)
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hBcpt : IsCompact (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact (isPolyhedron_space _).isCompact
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hhΘ : ∀ p ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, h p ∈ Θ :=
    fun p hp => hRΘ (hh.bijOn.mapsTo hp)
  have hKmΘ : ρ '' (K ×ˢ {(-1 : ℝ)}) ⊆ Θ := fun x hx => hNΘ (hbdN (Or.inl hx))
  have hWcpt : IsCompact W := hΘ.1.isCompact.of_isClosed_subset hWc hWΘ
  have hKmle : LinearMap.range (integralSingularHomologyMap 1
      (⟨inclusion ((image_mono hWΘ).trans hS), continuous_inclusion _⟩ : C(φ '' W, S))) ≤
    LinearMap.range (integralSingularHomologyMap 1
      (⟨inclusion ((image_mono hKmΘ).trans hS), continuous_inclusion _⟩ :
        C(φ '' (ρ '' (K ×ˢ {(-1 : ℝ)})), S))) := by
    have hmemA : ∀ q ∈ W ×ˢ Icc (0 : ℝ) 1,
        ((Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) q.1).1,
          (1 - q.2) * (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) q.1).2) ∈
            stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
      intro q hq
      have hyA := hhs.bijOn.mapsTo (hWR hq.1)
      have ht := hq.2
      refine ⟨hyA.1, mul_nonneg (by linarith [ht.2]) hyA.2.1, ?_⟩
      nlinarith [ht.1, ht.2, hyA.2.1, hyA.2.2, mul_nonneg ht.1 hyA.2.1]
    have hc1 : ContinuousOn (fun q : E3 × ℝ =>
        Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) q.1) (W ×ˢ Icc (0 : ℝ) 1) :=
      (hhs.isPiecewiseAffineOn.continuousOn.mono hWR).comp continuousOn_fst fun q hq => hq.1
    have hc2 : ContinuousOn (fun q : E3 × ℝ =>
        ((Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) q.1).1,
          (1 - q.2) * (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) q.1).2))
        (W ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_fst.comp_continuousOn hc1).prodMk
        ((continuousOn_const.sub continuousOn_snd).mul (continuous_snd.comp_continuousOn hc1))
    have hFc : ContinuousOn (fun q : E3 × ℝ => φ (h
        ((Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) q.1).1,
          (1 - q.2) * (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) q.1).2)))
        (W ×ˢ Icc (0 : ℝ) 1) :=
      hφ.comp (hh.isPiecewiseAffineOn.continuousOn.comp hc2 hmemA) fun q hq => hhΘ _ (hmemA q hq)
    have hF0 : ∀ p ∈ W, φ (h ((Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) p).1,
        (1 - 0) * (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) p).2)) = φ p := by
      intro p hp
      rw [sub_zero, one_mul, Prod.mk.eta, hh.bijOn.invOn_invFunOn.2 (hWR hp)]
    have hle := range_integralSingularHomologyMap_le_of_continuousOn
      (F := fun q : E3 × ℝ => φ (h
        ((Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) q.1).1,
          (1 - q.2) * (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) q.1).2)))
      hWcpt ((image_mono hWΘ).trans hS) ((image_mono hKmΘ).trans hS) hFc
      (fun q hq => hS (mem_image_of_mem φ (hhΘ _ (hmemA q hq))))
      (fun a ha b hb hab => hφi (hWΘ ha) (hWΘ hb) ((hF0 a ha).symm.trans (hab.trans (hF0 b hb))))
      (image_congr fun p hp => hF0 p hp)
      (fun p hp => by
        refine ⟨h ((Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) p).1, 0), ?_, ?_⟩
        · rw [← hh0]
          exact ⟨((Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) p).1, 0),
            ⟨(hhs.bijOn.mapsTo (hWR hp)).1, rfl⟩, rfl⟩
        · simp)
    exact hle
  by_cases hall : ∀ i, ∃ (D : Set ((Fin 3 → ℝ) × ℝ)) (r : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ∧
        r '' stdSimplexBoundary 2 =
          Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C i
  · right
    choose D' r hr hDA hrb using hall
    obtain ⟨Sg, hSgdef⟩ : ∃ Sg : Set ((Fin 3 → ℝ) × ℝ),
        Sg = Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨_, rfl⟩
    have hSg : IsPLSphere 2 Sg := by
      rw [hSgdef]
      exact isPLSphere_stdSimplex_prism_boundary
    have hASg : stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ⊆ Sg := by
      rw [hSgdef]
      exact subset_union_right
    have hcΔ : (fun _ : Fin 3 => (1 / 3 : ℝ)) ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) :=
      ⟨fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
    have hcB : (fun _ : Fin 3 => (1 / 3 : ℝ)) ∉ stdSimplexBoundary 2 := by
      rintro ⟨-, i, hi⟩
      norm_num at hi
    have hptSg : ((fun _ : Fin 3 => (1 / 3 : ℝ)), (0 : ℝ)) ∈ Sg := by
      rw [hSgdef]
      exact Or.inl ⟨hcΔ, Or.inl rfl⟩
    have hptA : ((fun _ : Fin 3 => (1 / 3 : ℝ)), (0 : ℝ)) ∉
        stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := fun hp => hcB hp.1
    have hDSg : ∀ i, D' i ⊆ Sg := fun i => (hDA i).trans hASg
    have hDc : ∀ i, IsClosed (D' i) := fun i => (IsPLBall.isPolyhedron ⟨r i, hr i⟩).isClosed
    have hfr : ∀ i, D' i ∩ closure (Sg \ D' i) =
        Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C i := fun i => by
      rw [← hrb i]
      exact hSg.inter_closure_sdiff_eq_image_stdSimplexBoundary (hr i) (hDSg i)
    have hin : ∀ i, ∀ x ∈ Sg, x ∉ closure (Sg \ D' i) → x ∈ D' i := fun i x hx hxc => by
      by_contra hxD
      exact hxc (subset_closure ⟨hx, hxD⟩)
    have hside : ∀ i (Z : Set ((Fin 3 → ℝ) × ℝ)), Z ⊆ Sg → IsPreconnected Z →
        Disjoint Z (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C i) →
        Z ⊆ (closure (Sg \ D' i))ᶜ ∨ Disjoint Z (D' i) := by
      intro i Z hZSg hZ hZC
      have hcov : Z ⊆ (closure (Sg \ D' i))ᶜ ∪ (D' i)ᶜ := by
        intro z hz
        by_cases hzD : z ∈ D' i
        · refine Or.inl fun hcl => disjoint_left.mp hZC hz ?_
          rw [← hfr i]
          exact ⟨hzD, hcl⟩
        · exact Or.inr hzD
      have hemp : Z ∩ ((closure (Sg \ D' i))ᶜ ∩ (D' i)ᶜ) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z hz => hz.2.1 (subset_closure ⟨hZSg hz.1, hz.2.2⟩)
      rcases isPreconnected_iff_subset_of_disjoint.mp hZ _ _ isClosed_closure.isOpen_compl
        (hDc i).isOpen_compl hcov hemp with hsub | hsub
      · exact Or.inl hsub
      · exact Or.inr (disjoint_left.mpr fun z hz hzD => hsub hz hzD)
    have hC'conn : ∀ i,
        IsPreconnected (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C i) :=
      fun i => (hC' i).isPathConnected_one.isConnected.isPreconnected
    have hDconn : ∀ i, IsPreconnected (D' i) :=
      fun i => (IsPLBall.isConnected ⟨r i, hr i⟩).isPreconnected
    have hC'D : ∀ i, Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C i ⊆ D' i :=
      fun i => by
        rw [← hrb i, ← (hr i).image_eq]
        exact image_mono fun x hx => hx.1
    have hC'disj : ∀ i j, i ≠ j →
        Disjoint (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C i)
          (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C j) := by
      intro i j hij
      refine disjoint_left.mpr ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have hba := hhs.bijOn.injOn (hCR j hb) (hCR i ha) hab
      exact disjoint_left.mp (hCd hij) ha (hba ▸ hb)
    have hnest : ∀ i j, D' i ⊆ D' j ∨ D' j ⊆ D' i ∨ Disjoint (D' i) (D' j) := by
      intro i j
      rcases eq_or_ne i j with rfl | hij
      · exact Or.inl Subset.rfl
      have hCC := hC'disj i j hij
      rcases hside i _ ((hC'D j).trans (hDSg j)) (hC'conn j) hCC.symm with hα | hβ
      · rcases hside j _ ((hC'D i).trans (hDSg i)) (hC'conn i) hCC with hγ | hδ
        · exfalso
          have hZ := (hSg.isConnected_sdiff_of_isPLBall_two ⟨r i, hr i⟩ (hDSg i)).isPreconnected
          have hZC : Disjoint (Sg \ D' i)
              (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' C j) :=
            disjoint_left.mpr fun z hz hzC =>
              hz.2 (hin i z ((hC'D j).trans (hDSg j) hzC) (hα hzC))
          rcases hside j _ sdiff_subset hZ hZC with h1 | h1
          · have hpt : ((fun _ : Fin 3 => (1 / 3 : ℝ)), (0 : ℝ)) ∈ Sg \ D' i :=
              ⟨hptSg, fun hp => hptA (hDA i hp)⟩
            exact hptA (hDA j (hin j _ hptSg (h1 hpt)))
          · obtain ⟨x, hx⟩ := (hC' i).nonempty
            have hx' := hx
            rw [← hfr i] at hx'
            obtain ⟨z, hzu, hzZ⟩ :=
              mem_closure_iff.mp hx'.2 _ isClosed_closure.isOpen_compl (hγ hx)
            exact disjoint_left.mp h1 hzZ (hin j z hzZ.1 hzu)
        · rcases hside i _ (hDSg j) (hDconn j) hδ.symm with h2 | h2
          · exact Or.inr (Or.inl fun x hx => hin i x (hDSg j hx) (h2 hx))
          · exfalso
            obtain ⟨x, hx⟩ := (hC' j).nonempty
            exact disjoint_left.mp h2 (hC'D j hx)
              (hin i x ((hC'D j).trans (hDSg j) hx) (hα hx))
      · rcases hside j _ ((hC'D i).trans (hDSg i)) (hC'conn i) hCC with hγ | hδ
        · rcases hside j _ (hDSg i) (hDconn i) hβ.symm with h2 | h2
          · exact Or.inl fun x hx => hin j x (hDSg i hx) (h2 hx)
          · exfalso
            obtain ⟨x, hx⟩ := (hC' i).nonempty
            exact disjoint_left.mp h2 (hC'D i hx)
              (hin j x ((hC'D i).trans (hDSg i) hx) (hγ hx))
        · rcases hside j _ (hDSg i) (hDconn i) hβ.symm with h2 | h2
          · exfalso
            obtain ⟨x, hx⟩ := (hC' i).nonempty
            exact disjoint_left.mp hδ hx
              (hin j x ((hC'D i).trans (hDSg i) hx) (h2 (hC'D i hx)))
          · exact Or.inr (Or.inr h2)
    have hfinD : (range D').Finite := finite_range D'
    obtain ⟨M, hMdef⟩ : ∃ M : Set (Set ((Fin 3 → ℝ) × ℝ)),
        M = {b | Maximal (· ∈ range D') b} := ⟨_, rfl⟩
    have hMmax : ∀ b ∈ M, Maximal (· ∈ range D') b := by
      rw [hMdef]
      exact fun b hb => hb
    have hMmem : ∀ b, Maximal (· ∈ range D') b → b ∈ M := by
      rw [hMdef]
      exact fun b hb => hb
    have hMfin : M.Finite := hfinD.subset fun b hb => (hMmax b hb).1
    have hMdisj : ∀ b₁ ∈ M, ∀ b₂ ∈ M, b₁ ≠ b₂ → Disjoint b₁ b₂ := by
      intro b₁ hb₁ b₂ hb₂ hne
      obtain ⟨i, rfl⟩ := (hMmax b₁ hb₁).1
      obtain ⟨j, rfl⟩ := (hMmax b₂ hb₂).1
      rcases hnest i j with h1 | h1 | h1
      · exact absurd (Subset.antisymm h1 ((hMmax _ hb₁).2 (hMmax _ hb₂).1 h1)) hne
      · exact absurd (Subset.antisymm ((hMmax _ hb₂).2 (hMmax _ hb₁).1 h1) h1) hne
      · exact h1
    have hMD : ∀ b : M, ∃ i, D' i = (b : Set ((Fin 3 → ℝ) × ℝ)) := fun b => (hMmax b b.2).1
    have : Finite M := hMfin.to_subtype
    have hMball : ∀ b : M, IsPLBall 2 (b : Set ((Fin 3 → ℝ) × ℝ)) := fun b => by
      obtain ⟨i, hi⟩ := hMD b
      rw [← hi]
      exact ⟨r i, hr i⟩
    have hMA : ∀ b : M, (b : Set ((Fin 3 → ℝ) × ℝ)) ⊆ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 :=
      fun b => by
        obtain ⟨i, hi⟩ := hMD b
        rw [← hi]
        exact hDA i
    have hQ := hSg.isConnected_sdiff_iUnion_of_isPLBall_two hMball (fun b => (hMA b).trans hASg)
      (fun b₁ b₂ hne => hMdisj _ b₁.2 _ b₂.2 (Subtype.coe_injective.ne hne))
    have hunion : ∀ x, x ∈ (⋃ b : M, (b : Set ((Fin 3 → ℝ) × ℝ))) ↔ x ∈ ⋃ i, D' i := by
      intro x
      constructor
      · intro hx
        obtain ⟨b, hxb⟩ := mem_iUnion.mp hx
        obtain ⟨i, hi⟩ := hMD b
        exact mem_iUnion.mpr ⟨i, hi ▸ hxb⟩
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        obtain ⟨b, hib, hb⟩ := hfinD.exists_le_maximal (mem_range_self i)
        exact mem_iUnion.mpr ⟨⟨b, hMmem b hb⟩, (show D' i ⊆ b from hib) hi⟩
    have hW'A : Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' W ⊆
        stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact hhs.bijOn.mapsTo (hWR hx)
    have hW'c : IsClosed (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' W) :=
      (hWcpt.image_of_continuousOn (hhs.isPiecewiseAffineOn.continuousOn.mono hWR)).isClosed
    have hloc : ∀ p ∈ W, Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) p ∉
        ⋃ i, D' i → Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) p ∉
          closure (Sg \ Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' W) := by
      intro p hpW hxD hcl
      have hpcl : p ∉ closure (Θ \ W) := fun hp => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hWfr ⟨hpW, hp⟩)
        exact hxD (mem_iUnion.mpr ⟨i, hC'D i ⟨p, hi, rfl⟩⟩)
      have hyA := hhs.bijOn.mapsTo (hWR hpW)
      have hyo := hopen p (hWR hpW) (disjoint_left.mp hWN hpW)
      have hhy : h (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) p) = p :=
        hh.bijOn.invOn_invFunOn.2 (hWR hpW)
      have hpre : h ⁻¹' (closure (Θ \ W))ᶜ ∈ 𝓝[stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1]
          (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) p) :=
        (hh.isPiecewiseAffineOn.continuousOn _ hyA).preimage_mem_nhdsWithin
          (isClosed_closure.isOpen_compl.mem_nhds (by rw [hhy]; exact hpcl))
      obtain ⟨V, hV, hyV, hVA⟩ := mem_nhdsWithin.mp hpre
      have hV2 : IsOpen (V ∩ ({z : (Fin 3 → ℝ) × ℝ | 0 < z.2} ∩
          {z : (Fin 3 → ℝ) × ℝ | z.2 < 1})) :=
        hV.inter ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
      obtain ⟨z, ⟨hzV, hz0, hz1⟩, hzSg, hzW⟩ :=
        mem_closure_iff.mp hcl _ hV2 ⟨hyV, hyo.2.1, hyo.2.2⟩
      have hzA : z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
        rw [hSgdef] at hzSg
        rcases hzSg with ⟨-, h0 | h1⟩ | hzA
        · exact absurd h0 (ne_of_gt hz0)
        · exact absurd h1 (ne_of_lt hz1)
        · exact hzA
      have hhzW : h z ∈ W := by
        by_contra hhzW
        exact hVA ⟨hzV, hzA⟩ (subset_closure ⟨hhΘ z hzA, hhzW⟩)
      exact hzW ⟨h z, hhzW, hh.bijOn.invOn_invFunOn.1 hzA⟩
    have hW'D : Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' W ⊆
        ⋃ i, D' i := by
      have hcov : Sg \ ⋃ b : M, (b : Set ((Fin 3 → ℝ) × ℝ)) ⊆
          (closure (Sg \ Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' W))ᶜ ∪
            (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' W)ᶜ := by
        intro x hx
        by_cases hxW : x ∈ Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' W
        · obtain ⟨p, hpW, rfl⟩ := hxW
          exact Or.inl (hloc p hpW fun hxD => hx.2 ((hunion _).mpr hxD))
        · exact Or.inr hxW
      have hemp : (Sg \ ⋃ b : M, (b : Set ((Fin 3 → ℝ) × ℝ))) ∩
          ((closure (Sg \ Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' W))ᶜ ∩
            (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) '' W)ᶜ) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => hx.2.1 (subset_closure ⟨hx.1.1, hx.2.2⟩)
      rcases isPreconnected_iff_subset_of_disjoint.mp hQ.isPreconnected _ _
        isClosed_closure.isOpen_compl hW'c.isOpen_compl hcov hemp with hsub | hsub
      · exfalso
        have hptQ : ((fun _ : Fin 3 => (1 / 3 : ℝ)), (0 : ℝ)) ∈
            Sg \ ⋃ b : M, (b : Set ((Fin 3 → ℝ) × ℝ)) := by
          refine ⟨hptSg, fun hp => ?_⟩
          obtain ⟨i, hi⟩ := mem_iUnion.mp ((hunion _).mp hp)
          exact hptA (hDA i hi)
        exact hsub hptQ (subset_closure ⟨hptSg, fun hp => hptA (hW'A hp)⟩)
      · intro x hx
        by_contra hxD
        exact hsub ⟨hASg (hW'A hx), fun hxM => hxD ((hunion x).mp hxM)⟩ hx
    have hhbΘ : ∀ b : M, h '' (b : Set ((Fin 3 → ℝ) × ℝ)) ⊆ Θ := by
      rintro b _ ⟨y, hy, rfl⟩
      exact hhΘ y (hMA b hy)
    have hWsub : φ '' W ⊆ ⋃ b : M, φ '' (h '' (b : Set ((Fin 3 → ℝ) × ℝ))) := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨b, hpb⟩ := mem_iUnion.mp ((hunion _).mpr (hW'D ⟨p, hp, rfl⟩))
      have hhy : h (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) p) = p :=
        hh.bijOn.invOn_invFunOn.2 (hWR hp)
      exact mem_iUnion.mpr ⟨b, ⟨_, ⟨_, hpb, rfl⟩, congrArg φ hhy⟩⟩
    have hsubS : (⋃ b : M, φ '' (h '' (b : Set ((Fin 3 → ℝ) × ℝ)))) ⊆ S :=
      iUnion_subset fun b => (image_mono (hhbΘ b)).trans hS
    have hsing : Subsingleton (integralSingularHomology 1
        (⋃ b : M, φ '' (h '' (b : Set ((Fin 3 → ℝ) × ℝ))))) := by
      refine (carriesFirstHomologyOnto_self _).subsingleton_of_iUnion
        (fun b => ?_) (fun b₁ b₂ hne => ?_) (fun b => ?_)
      · exact (((hMball b).isPolyhedron.isCompact.image_of_continuousOn
          (hh.isPiecewiseAffineOn.continuousOn.mono (hMA b))).image_of_continuousOn
            (hφ.mono (hhbΘ b))).isClosed
      · have hbd := hMdisj _ b₁.2 _ b₂.2 (Subtype.coe_injective.ne hne)
        refine disjoint_left.mpr ?_
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨c, hc, rfl⟩, hac⟩
        have hca := hh.bijOn.injOn (hMA b₂ hc) (hMA b₁ ha)
          (hφi (hhΘ c (hMA b₂ hc)) (hhΘ a (hMA b₁ ha)) hac)
        exact disjoint_left.mp hbd ha (hca ▸ hc)
      · obtain ⟨i, hi⟩ := hMD b
        rw [← hi, ← (hr i).image_eq, image_image, image_image]
        have hmaps : ∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), r i x ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 :=
          fun x hx => hDA i ((hr i).bijOn.mapsTo hx)
        exact subsingleton_integralSingularHomology_image_of_convex
          (f := fun x => φ (h (r i x))) (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin 3))
          (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)) ⟨_, Convexity.StdSimplex.single_mem_coordinateSet ℝ (0 : Fin 3)⟩
          (hφ.comp (hh.isPiecewiseAffineOn.continuousOn.comp (hr i).isPiecewiseAffineOn.continuousOn
            hmaps) fun x hx => hhΘ _ (hmaps x hx))
          (fun x hx y hy hxy => (hr i).bijOn.injOn hx hy (hh.bijOn.injOn (hmaps x hx) (hmaps y hy)
            (hφi (hhΘ _ (hmaps x hx)) (hhΘ _ (hmaps y hy)) hxy)))
    have hle := range_integralSingularHomologyMap_inclusion_mono
      ((image_mono hWΘ).trans hS) hsubS hWsub
    refine le_antisymm (hle.trans ?_) bot_le
    rintro _ ⟨a, rfl⟩
    have ha : a = 0 := @Subsingleton.elim _ hsing a 0
    rw [ha, map_zero]
    exact Submodule.zero_mem _
  · left
    obtain ⟨i, hi⟩ := not_forall.mp hall
    rcases (hC' i).exists_disk_or_annulus_of_subset_prism_lateral (hC'A i) with
      hd | ⟨ψ, hψ, hψA, hψ0, hψ1⟩
    · exact absurd hd hi
    have hi0 : InjOn (fun x => φ (h (ψ (x, 0)))) (stdSimplexBoundary 2) := by
      intro a ha b hb hab
      have hma : (a, (0 : ℝ)) ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := ⟨ha, h0mem⟩
      have hmb : (b, (0 : ℝ)) ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := ⟨hb, h0mem⟩
      simp only [hψ0 a ha, hψ0 b hb] at hab
      exact congrArg Prod.fst (hh.bijOn.injOn hma hmb (hφi (hhΘ _ hma) (hhΘ _ hmb) hab))
    have hi1 : InjOn (fun x => φ (h (ψ (x, 1)))) (stdSimplexBoundary 2) := by
      intro a ha b hb hab
      have hma : (a, (1 : ℝ)) ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := ⟨ha, h1mem⟩
      have hmb : (b, (1 : ℝ)) ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := ⟨hb, h1mem⟩
      have hψa := hψA ⟨_, hma, rfl⟩
      have hψb := hψA ⟨_, hmb, rfl⟩
      have hab' := hh.bijOn.injOn hψa hψb (hφi (hhΘ _ hψa) (hhΘ _ hψb) hab)
      exact congrArg Prod.fst (hψ.bijOn.injOn hma hmb hab')
    have hc0 : (fun x => φ (h (ψ (x, 0)))) '' stdSimplexBoundary 2 =
        φ '' (ρ '' (K ×ˢ {(-1 : ℝ)})) := by
      rw [← hh0, prod_singleton, image_image, image_image]
      exact image_congr fun x hx => by rw [hψ0 x hx]
    have hc1 : (fun x => φ (h (ψ (x, 1)))) '' stdSimplexBoundary 2 = φ '' C i := by
      rw [← hhC' i, ← hψ1, prod_singleton, image_image, image_image, image_image]
    have heq := range_integralSingularHomologyMap_eq_of_continuousOn
      (F := fun p => φ (h (ψ p))) hBcpt ((image_mono hKmΘ).trans hS)
      ((image_mono (hCΘ i)).trans hS)
      (hφ.comp (hh.isPiecewiseAffineOn.continuousOn.comp hψ.isPiecewiseAffineOn.continuousOn
        fun p hp => hψA ⟨p, hp, rfl⟩) fun p hp => hhΘ _ (hψA ⟨p, hp, rfl⟩))
      (fun p hp => hS (mem_image_of_mem φ (hhΘ _ (hψA ⟨p, hp, rfl⟩)))) hi0 hi1 hc0 hc1
    exact ⟨i, hKmle.trans heq.le⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.exists_isPLBall_surface_disk_neighborhood
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {D U : Set E}
    (hD : IsPLBall 2 D) (hDK : D ⊆ K.space) (hU : U ∈ 𝓝ˢ[K.space] D) :
    ∃ N : Set E, IsPLBall 2 N ∧ N ⊆ K.space ∩ U ∧ N ∈ 𝓝ˢ[K.space] D := by
  classical
  obtain ⟨O, hO, hDO, hOU⟩ := mem_nhdsSetWithin.mp hU
  obtain ⟨K', M, hK', hK'fin, hMK', hM, hMO, hMnhds⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_isSubdivision_neighborhood
      hD.isPolyhedron.isCompact hDK hO hDO
  let _ : Finite M.faces := (hK'fin.subset hMK').to_subtype
  have hDM : D ⊆ M.space := fun x hx => mem_of_mem_nhdsWithin (hDK hx) (hMnhds x hx)
  have hMK : M.space ⊆ K.space := hK'.space_eq ▸ space_mono_of_faces_subset hMK'
  obtain ⟨R, A, L, φ, ψ, hR, hRfin, hAR, hAfin, hAD, hLfin, hL, hIso, -⟩ :=
    exists_isSubdivision_subcomplex_isGlueIso_planar M hD hDM
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let N := (PiecewiseLinear.derivedNeighborhood R A).space
  have hN : IsPLBall 2 N :=
    (hM.of_isSubdivision hR).isPLBall_derivedNeighborhood_of_isGlueIso_planar_subcomplex_in_surface
      hAR hL hIso
  have hNM : N ⊆ M.space := (derivedNeighborhood_space_subset R A).trans hR.space_eq.subset
  refine ⟨N, hN, fun x hx => ⟨hMK (hNM hx), hOU ⟨hMO (hNM hx), hMK (hNM hx)⟩⟩, ?_⟩
  have hlocal : ∀ x ∈ D, N ∈ 𝓝[K.space] x := by
    intro x hx
    have hNR : N ∈ 𝓝[R.space] x := derivedNeighborhood_mem_nhdsWithin hAR (hAD.symm ▸ hx)
    rw [hR.space_eq] at hNR
    exact nhdsWithin_le_of_mem (hMnhds x hx) hNR
  have hpre : (Subtype.val : K.space → E) ⁻¹' N ∈
      𝓝ˢ ((Subtype.val : K.space → E) ⁻¹' D) :=
    mem_nhdsSet_iff_forall.mpr fun x hx => preimage_coe_mem_nhds_subtype.mpr (hlocal x hx)
  have h := mem_nhdsSet_subtype_iff_nhdsSetWithin.mp hpre
  simpa only [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hDK,
    inter_eq_left.mpr (hNM.trans hMK)] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_extension_of_eqOn_id
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] {N : Set E} {f : E → E}
    (hfix : EqOn f id N) :
    ∃ F, IsPLHomeomorphOn F K.space K.space ∧ EqOn F f N ∧ EqOn F id (K.space \ N) ∧
      ∃ H : unitInterval × K.space → E, Continuous H ∧
        (∀ x, H (0, x) = x.val) ∧ (∀ x, H (1, x) = F x.val) ∧
        ∀ w, H w ∈ K.space := by
  refine ⟨id, (isPolyhedron_space K).isPLHomeomorphOn_id, ?_, ?_,
    fun w => w.2.val, continuous_subtype_val.comp continuous_snd, ?_, ?_, ?_⟩
  · intro x hx
    exact (hfix hx).symm
  · intro x hx
    rfl
  · intro x
    rfl
  · intro x
    rfl
  · intro w
    exact w.2.property

open Classical in
theorem IsPLHomeomorphOn.exists_extension_of_isPLBall
    {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold n K) {N : Set E}
    {r : (Fin (n + 1) → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) N)
    (hNK : N ⊆ K.space) {f : E → E} (hf : IsPLHomeomorphOn f N N)
    (hfix : EqOn f id (r '' stdSimplexBoundary n)) :
    ∃ F, IsPLHomeomorphOn F K.space K.space ∧ EqOn F f N ∧ EqOn F id (K.space \ N) ∧
      ∃ H : unitInterval × K.space → E, Continuous H ∧
        (∀ x, H (0, x) = x.val) ∧ (∀ x, H (1, x) = F x.val) ∧
        ∀ w, H w ∈ K.space := by
  classical
  rcases n with _ | m
  · have hsub : Subsingleton N := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, ha, hxa⟩ := hr.bijOn.surjOn x.property
      obtain ⟨b, hb, hxb⟩ := hr.bijOn.surjOn y.property
      have hab : a = b := stdSimplex_fin_one_subsingleton ha hb
      exact Subtype.ext (hxa.symm.trans (hab ▸ hxb))
    refine exists_extension_of_eqOn_id fun x hx => ?_
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨f x, hf.bijOn.mapsTo hx⟩ : N) ⟨x, hx⟩)
  · have hN : IsPLBall (m + 1) N := ⟨r, hr⟩
    let Q := closure (K.space \ N)
    have hQ : IsPolyhedron Q := (isPolyhedron_space K).closure_sdiff hN.isPolyhedron
    have hQK : Q ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
    have hmeet : N ∩ Q = r '' stdSimplexBoundary (m + 1) :=
      hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr hNK
    have hfixQ : EqOn f id (N ∩ Q) := fun x hx => hfix (hmeet.subset hx)
    have hcover : N ∪ Q = K.space := by
      apply Subset.antisymm (union_subset hNK hQK)
      intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inl hxN
      · exact Or.inr (subset_closure ⟨hx, hxN⟩)
    let F := N.piecewise f id
    have hF : IsPLHomeomorphOn F K.space K.space := by
      rw [← hcover]
      exact hf.piecewise hQ.isPLHomeomorphOn_id hN.isPolyhedron hQ hfixQ
        (hfixQ.image_eq.trans (image_id _))
    let q := Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2)))
    have hqr : ∀ x ∈ N, r (q x) = x := hr.bijOn.invOn_invFunOn.2
    have hqN : MapsTo q N (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) :=
      hr.bijOn.surjOn.mapsTo_invFunOn
    let V : Set (unitInterval × K.space) := {w | w.2.val ∈ N}
    let a : unitInterval × K.space → Fin (m + 2) → ℝ := fun w =>
      (1 - (w.1 : ℝ)) • q w.2.val + (w.1 : ℝ) • q (f w.2.val)
    let J : unitInterval × K.space → E := fun w => r (a w)
    have ha : MapsTo a V (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) := fun w hw =>
      (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (m + 2))) (hqN hw)
        (hqN (hf.bijOn.mapsTo hw)) (sub_nonneg.mpr w.1.2.2) w.1.2.1 (sub_add_cancel _ _)
    have ht : Continuous (fun w : unitInterval × K.space => (w.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun w : unitInterval × K.space => w.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hqx : ContinuousOn (fun w : unitInterval × K.space => q w.2.val) V :=
      hr.isPiecewiseAffineOn_invFunOn.continuousOn.comp hx.continuousOn (fun _ hw => hw)
    have hqf : ContinuousOn (fun w : unitInterval × K.space => q (f w.2.val)) V :=
      hr.isPiecewiseAffineOn_invFunOn.continuousOn.comp
        (hf.isPiecewiseAffineOn.continuousOn.comp hx.continuousOn (fun _ hw => hw))
        (fun _ hw => hf.bijOn.mapsTo hw)
    have hJ : ContinuousOn J V := hr.isPiecewiseAffineOn.continuousOn.comp
      (((continuous_const.sub ht).continuousOn.smul hqx).add (ht.continuousOn.smul hqf)) ha
    have hV : IsClosed V := hN.isPolyhedron.isClosed.preimage hx
    have hfront' : frontier ((Subtype.val : K.space → E) ⁻¹' N) =
        (Subtype.val : K.space → E) ⁻¹' (r '' stdSimplexBoundary (m + 1)) := by
      rw [frontier_eq_closure_inter_closure,
        (hN.isPolyhedron.isClosed.preimage continuous_subtype_val).closure_eq, ← preimage_compl,
        Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
        Subtype.image_preimage_coe, ← preimage_inter]
      exact congrArg (preimage (Subtype.val : K.space → E)) hmeet
    have hJfix : EqOn J (fun w => w.2.val) (frontier V) := by
      intro w hw
      have hb := continuous_snd.frontier_preimage_subset
        ((Subtype.val : K.space → E) ⁻¹' N) hw
      rw [hfront'] at hb
      have hxN := hV.frontier_subset hw
      change r ((1 - (w.1 : ℝ)) • q w.2.val + (w.1 : ℝ) • q (f w.2.val)) = w.2.val
      rw [hfix hb, id_eq, ← add_smul, sub_add_cancel, one_smul, hqr _ hxN]
    let H : unitInterval × K.space → E := V.piecewise J (fun w => w.2.val)
    have hH : Continuous H := continuous_piecewise hJfix
      (by simpa only [hV.closure_eq] using hJ) hx.continuousOn
    refine ⟨F, hF, N.piecewise_eqOn f id,
      fun x hx => N.piecewise_eq_of_notMem f id hx.2, H, hH, ?_, ?_, ?_⟩
    · intro x
      by_cases hxN : x.val ∈ N
      · rw [show H (0, x) = J (0, x) from ite_eq_left hxN]
        change r ((1 - (0 : ℝ)) • q x.val + (0 : ℝ) • q (f x.val)) = x.val
        simp only [sub_zero, one_smul, zero_smul, add_zero, hqr _ hxN]
      · exact ite_eq_right hxN
    · intro x
      by_cases hxN : x.val ∈ N
      · rw [show H (1, x) = J (1, x) from ite_eq_left hxN]
        change r ((1 - (1 : ℝ)) • q x.val + (1 : ℝ) • q (f x.val)) = F x.val
        simp only [sub_self, zero_smul, one_smul, zero_add, hqr _ (hf.bijOn.mapsTo hxN)]
        exact (N.piecewise_eq_of_mem f id hxN).symm
      · exact (ite_eq_right hxN).trans (N.piecewise_eq_of_notMem f id hxN).symm
    · intro w
      by_cases hw : w.2.val ∈ N
      · rw [show H w = J w from ite_eq_left hw]
        exact hNK (hr.bijOn.mapsTo (ha hw))
      · rw [show H w = w.2.val from ite_eq_right hw]
        exact w.2.property

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_disk_in_surface_disk_off_circle
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {N J : Set E}
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N)
    (hNK : N ⊆ K.space) (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space) :
    ∃ B : Set E, IsPLBall 2 B ∧ B ⊆ N \ r '' stdSimplexBoundary 2 ∧ Disjoint B J := by
  classical
  have hN : IsPLBall 2 N := ⟨r, hr⟩
  let P : Bool → Set E := fun b => if b then J else N
  have hP : ∀ b, IsPolyhedron (P b) := by
    intro b
    cases b
    · exact hN.isPolyhedron
    · exact hJ.isPolyhedron
  have hPK : ∀ b, P b ⊆ K.space := by
    intro b
    cases b
    · exact hNK
    · exact hJK
  obtain ⟨R, hR, hRfin, hRP⟩ := exists_isSubdivision_subcomplexes K P hP hPK
  let _ : Finite R.faces := hRfin.to_subtype
  let A := restrict R N
  let C := restrict R J
  let _ : Finite A.faces := (restrict_faces_finite R N).to_subtype
  let _ : Finite C.faces := (restrict_faces_finite R J).to_subtype
  have hAN : A.space = N := restrict_space_of_eq_biUnion R N (hRP false)
  have hCJ : C.space = J := restrict_space_of_eq_biUnion R J (hRP true)
  have hA : IsPLBall 2 A.space := hAN.symm ▸ hN
  have hC : IsPLSphere 1 C.space := hCJ.symm ▸ hJ
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨s, hs, -⟩ := A.mem_space_iff.mp hx
  obtain ⟨t, ht, -, htc⟩ := exists_face_superset_card_eq_of_isPLBall A hA hs
  let p := t.centroid ℝ id
  have hpt : p ∈ Analysis.Convex.openSimplex t := centroid_mem_openSimplex_of_mem_faces A t ht
  have hpN : p ∈ N := hAN ▸ A.convexHull_subset_space ht (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull t hpt)
  have hpJ : p ∉ J := by
    rw [← hCJ]
    apply notMem_space_of_notMem_faces (restrict_faces_subset R J) ht.1 ?_ hpt
    intro htC
    have := card_le_of_isPLSphere C hC htC
    omega
  have hpB : p ∉ (boundaryComplex 2 A).space := by
    apply notMem_space_of_notMem_faces (boundaryComplex_faces_subset 2 A) ht ?_ hpt
    intro htb
    obtain ⟨-, u, -, htu, huc, -⟩ := (mem_boundaryComplex_faces_iff 2 A).mp htb
    have := Finset.card_le_card htu
    omega
  have hb : (boundaryComplex 2 A).space = r '' stdSimplexBoundary 2 := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex A (hAN.symm ▸ hr),
      simplexBoundary_stdVertices_space]
  have hpQ : p ∉ closure (K.space \ N) := by
    intro hpQ
    exact hpB (hb.symm ▸ (hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr hNK ▸
      ⟨hpN, hpQ⟩))
  obtain ⟨B, hB, hBK, -⟩ := hK.exists_isPLBall_subset_of_mem_nhds (hNK hpN)
    ((hJ.isPolyhedron.isClosed.isOpen_compl.inter isClosed_closure.isOpen_compl).mem_nhds
      ⟨hpJ, hpQ⟩)
  refine ⟨B, hB, ?_, disjoint_left.mpr fun x hx => (hBK hx).2.1⟩
  intro x hx
  have hxK := (hBK hx).1
  have hxQ := (hBK hx).2.2
  have hxN : x ∈ N := by
    by_contra hn
    exact hxQ (subset_closure ⟨hxK, hn⟩)
  refine ⟨hxN, ?_⟩
  intro hxb
  exact hxQ ((hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr hNK).symm ▸ hxb).2

theorem IsCombinatorialManifold.exists_isPLSphere_one_avoiding_disk
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {D J S U : Set E}
    (hD : IsPLBall 2 D) (hDK : D ⊆ K.space) (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hKS : K.space ⊆ S) (hJS : CarriesFirstHomologyOnto J S)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ J' : Set E, IsPLSphere 1 J' ∧ J' ⊆ K.space ∧ Disjoint J' D ∧
      J' ⊆ J ∪ U ∧ CarriesFirstHomologyOnto J' S := by
  classical
  obtain ⟨N, hN, hNKU, hNnhds⟩ := hK.exists_isPLBall_surface_disk_neighborhood hD hDK
    (mem_nhdsSetWithin.mpr ⟨U, hU, hDU, inter_subset_left⟩)
  have hNK : N ⊆ K.space := hNKU.trans inter_subset_left
  have hNU : N ⊆ U := hNKU.trans inter_subset_right
  obtain ⟨r, hr⟩ := id hN
  obtain ⟨O, hO, hDO, hON⟩ := mem_nhdsSetWithin.mp hNnhds
  have hDN : D ⊆ N \ r '' stdSimplexBoundary 2 := by
    intro x hx
    refine ⟨hON ⟨hDO hx, hDK hx⟩, ?_⟩
    intro hxb
    have hxcl := ((hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr hNK).symm ▸ hxb).2
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.mp hxcl O hO (hDO hx)
    exact hy.2 (hON ⟨hyO, hy.1⟩)
  obtain ⟨B, hB, hBN, hBJ⟩ := exists_disk_in_surface_disk_off_circle hK hr hNK hJ hJK
  obtain ⟨f, hf, hfB, hfix⟩ :=
    exists_isPLHomeomorphOn_map_disk_eqOn_boundary hr hB hD hBN hDN
  obtain ⟨F, hF, hFf, hFfix, H, hH, hH0, hH1, hHK⟩ :=
    IsPLHomeomorphOn.exists_extension_of_isPLBall hK hr hNK hf hfix
  have hFJ : IsPLHomeomorphOn F J (F '' J) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJ.isPolyhedron
      (hF.isPiecewiseAffineOn.mono_of_isPolyhedron hJ.isPolyhedron hJK)
      (hF.bijOn.injOn.mono hJK).bijOn_image
  have hJK' : F '' J ⊆ K.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact hF.bijOn.mapsTo (hJK hx)
  have hJS' : F '' J ⊆ S := hJK'.trans hKS
  refine ⟨F '' J, hJ.of_isPLHomeomorphOn hFJ, hJK', ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxD
    obtain ⟨b, hb, hbf⟩ := hfB.symm ▸ hxD
    have hbN := (hBN hb).1
    have hxb : x = b := hF.bijOn.injOn (hJK hx) (hNK hbN)
      ((hFf hbN).trans hbf).symm
    exact disjoint_left.mp hBJ (hxb ▸ hb) hx
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxN : x ∈ N
    · exact Or.inr (hNU ((hFf hxN).symm ▸ hf.bijOn.mapsTo hxN))
    · exact Or.inl ((hFfix ⟨hJK hx, hxN⟩).symm ▸ hx)
  · let g : C(J, F '' J) :=
      ⟨fun x => ⟨F x.val, x.val, x.property, rfl⟩,
        ((hF.isPiecewiseAffineOn.continuousOn.mono hJK).domRestrict).subtype_mk _⟩
    apply hJS.of_homotopic hJS' g
    refine ⟨{ toFun := fun w => ⟨H (w.1, inclusion hJK w.2), hKS (hHK _)⟩
              continuous_toFun := ?_
              map_zero_left := fun x => Subtype.ext (hH0 (inclusion hJK x))
              map_one_left := fun x => Subtype.ext (hH1 (inclusion hJK x)) }⟩
    exact (hH.comp (continuous_fst.prodMk
      ((continuous_inclusion hJK).comp continuous_snd))).subtype_mk _

theorem IsCombinatorialManifold.exists_isPLSphere_one_avoiding_disjoint_disks
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {ι : Type*} [Finite ι]
    (D : ι → Set E) (hD : ∀ i, IsPLBall 2 (D i)) (hDK : ∀ i, D i ⊆ K.space)
    (hdis : Pairwise (fun i j => Disjoint (D i) (D j))) {J S : Set E}
    (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space) (hKS : K.space ⊆ S)
    (hJS : CarriesFirstHomologyOnto J S) :
    ∃ J' : Set E, IsPLSphere 1 J' ∧ J' ⊆ K.space ∧ Disjoint J' (⋃ i, D i) ∧
      CarriesFirstHomologyOnto J' S := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hstep : ∀ s : Finset ι, ∃ J' : Set E, IsPLSphere 1 J' ∧ J' ⊆ K.space ∧
      Disjoint J' (⋃ i ∈ s, D i) ∧ CarriesFirstHomologyOnto J' S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨J, hJ, hJK, by simp, hJS⟩
    | @insert i s hi ih =>
      obtain ⟨J₀, hJ₀, hJ₀K, hJ₀dis, hJ₀S⟩ := ih
      let A := ⋃ j ∈ s, D j
      have hA : IsClosed A := isClosed_biUnion_finset fun j _ => (hD j).isPolyhedron.isClosed
      have hiA : D i ⊆ Aᶜ := by
        intro x hx hxA
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxA
        exact disjoint_left.mp (hdis (fun hij : i = j => hi (hij.symm ▸ hj))) hx hxj
      obtain ⟨J₁, hJ₁, hJ₁K, hJ₁i, hJ₁sub, hJ₁S⟩ :=
        hK.exists_isPLSphere_one_avoiding_disk (hD i) (hDK i) hJ₀ hJ₀K hKS hJ₀S
          hA.isOpen_compl hiA
      refine ⟨J₁, hJ₁, hJ₁K, disjoint_left.mpr ?_, hJ₁S⟩
      intro x hx hxD
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxD
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact disjoint_left.mp hJ₁i hx hxj
      · have hxA : x ∈ A := mem_iUnion₂.mpr ⟨j, hj, hxj⟩
        exact (hJ₁sub hx).elim (fun hxJ => disjoint_left.mp hJ₀dis hxJ hxA) (fun hn => hn hxA)
  simpa only [Finset.mem_univ, iUnion_true] using hstep Finset.univ

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLSphere_one_range_of_piecewiseAffine_circle {f : loopCircle → E}
    (hinj : Function.Injective f)
    (hpl : IsPiecewiseAffineOn (fun t : ℝ => f (t : loopCircle)) univ) :
    IsPLSphere 1 (range f) := by
  let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap 0 (1 / 2)
  let B : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap 1 (1 / 2)
  have hA (t : ℝ) : A t = t / 2 := by
    simp [A, AffineMap.lineMap_apply_module, smul_eq_mul, div_eq_mul_inv]
  have hB (t : ℝ) : B t = 1 - t / 2 := by
    dsimp [B]
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    ring
  let γ : ℝ → E := fun t => f (A t : loopCircle)
  let δ : ℝ → E := fun t => f (B t : loopCircle)
  have hγ : IsPiecewiseAffineOn γ (Icc (0 : ℝ) 1) := by
    have h := hpl.comp (isPiecewiseAffineOn_of_affine_of_isHPolytope
      A (isHPolytope_Icc (a := 0) (b := 1)))
    simpa [γ, Function.comp_def] using h
  have hδ : IsPiecewiseAffineOn δ (Icc (0 : ℝ) 1) := by
    have h := hpl.comp (isPiecewiseAffineOn_of_affine_of_isHPolytope
      B (isHPolytope_Icc (a := 0) (b := 1)))
    simpa [δ, Function.comp_def] using h
  have hγinj : InjOn γ (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hinj hst
    change (A s : loopCircle) = (A t : loopCircle) at heq
    have hAs : A s ∈ Ico (0 : ℝ) (0 + 1) := by rw [hA]; constructor <;> linarith [hs.1, hs.2]
    have hAt : A t ∈ Ico (0 : ℝ) (0 + 1) := by rw [hA]; constructor <;> linarith [ht.1, ht.2]
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico hAs hAt).mp heq
    rw [hA, hA] at h
    linarith
  have hδinj : InjOn δ (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hinj hst
    change (B s : loopCircle) = (B t : loopCircle) at heq
    have hBs : B s ∈ Ioc (0 : ℝ) (0 + 1) := by rw [hB]; constructor <;> linarith [hs.1, hs.2]
    have hBt : B t ∈ Ioc (0 : ℝ) (0 + 1) := by rw [hB]; constructor <;> linarith [ht.1, ht.2]
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hBs hBt).mp heq
    rw [hB, hB] at h
    linarith
  have hγpl := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hγ hγinj.bijOn_image
  have hδpl := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hδ hδinj.bijOn_image
  have hδ0 : δ 0 = γ 0 := by
    dsimp [δ, γ]
    rw [hB, hA]
    norm_num [AddCircle.coe_period, AddCircle.coe_zero]
  have hδ1 : δ 1 = γ 1 := by
    dsimp [δ, γ]
    rw [hB, hA]
    norm_num
  have hinter : γ '' Icc (0 : ℝ) 1 ∩ δ '' Icc (0 : ℝ) 1 = {γ 0, γ 1} := by
    apply Subset.antisymm
    · rintro y ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
      by_cases ht0 : t = 0
      · subst t
        exact Or.inl (hts.symm.trans hδ0)
      · have heq := hinj hts
        change (B t : loopCircle) = (A s : loopCircle) at heq
        have hBt : B t ∈ Ico (0 : ℝ) (0 + 1) := by
          rw [hB]
          constructor <;> linarith [ht.1, ht.2, lt_of_le_of_ne ht.1 (Ne.symm ht0)]
        have hAs : A s ∈ Ico (0 : ℝ) (0 + 1) := by
          rw [hA]
          constructor <;> linarith [hs.1, hs.2]
        have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico hBt hAs).mp heq
        rw [hB, hA] at h
        have hs1 : s = 1 := by linarith [hs.2, ht.2]
        exact Or.inr (congrArg γ hs1)
    · rintro y (rfl | rfl)
      · exact ⟨⟨0, by norm_num, rfl⟩, ⟨0, by norm_num, hδ0⟩⟩
      · exact ⟨⟨1, by norm_num, rfl⟩, ⟨1, by norm_num, hδ1⟩⟩
  have hcover : γ '' Icc (0 : ℝ) 1 ∪ δ '' Icc (0 : ℝ) 1 = range f := by
    apply Subset.antisymm
    · rintro y (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
      · exact ⟨(A t : loopCircle), rfl⟩
      · exact ⟨(B t : loopCircle), rfl⟩
    · rintro y ⟨x, rfl⟩
      let t : ℝ := AddCircle.equivIco (1 : ℝ) 0 x
      have ht : t ∈ Ico (0 : ℝ) 1 := by
        simpa [t] using (AddCircle.equivIco (1 : ℝ) 0 x).2
      have htx : (t : loopCircle) = x := AddCircle.coe_equivIco
      by_cases ht2 : t ≤ 1 / 2
      · refine Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        dsimp [γ]
        rw [hA, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), htx]
      · refine Or.inr ⟨2 * (1 - t), ⟨by linarith [ht.2], by linarith⟩, ?_⟩
        dsimp [δ]
        rw [hB, show 1 - 2 * (1 - t) / 2 = t by ring, htx]
  rw [← hcover]
  exact isPLSphere_one_union_of_isPLHomeomorphOn_Icc hγpl hδpl hδ0 hδ1 hinter

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem stdTriangleLoop_endpoints : stdTriangleLoop 0 = stdTriangleLoop 1 := by
  norm_num [stdTriangleLoop]

noncomputable def triangleCircleMap : loopCircle → (Fin 3 → ℝ) :=
  AddCircle.liftIco (1 : ℝ) 0 stdTriangleLoop

private theorem triangleCircleMap_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    triangleCircleMap (t : loopCircle) = stdTriangleLoop t := by
  by_cases ht1 : t = 1
  · subst t
    rw [show ((1 : ℝ) : loopCircle) = ((0 : ℝ) : loopCircle) by
      rw [AddCircle.coe_period, AddCircle.coe_zero]]
    exact (AddCircle.liftIco_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 (0 + 1))).trans
      stdTriangleLoop_endpoints
  · exact AddCircle.liftIco_coe_apply ⟨ht.1, by simpa using lt_of_le_of_ne ht.2 ht1⟩

theorem triangleCircleMap_continuous : Continuous triangleCircleMap :=
  AddCircle.liftIco_continuous (by simpa using stdTriangleLoop_endpoints)
    (by simpa using continuous_stdTriangleLoop.continuousOn)

theorem triangleCircleMap_mem (x : loopCircle) :
    triangleCircleMap x ∈ stdSimplexBoundary 2 := by
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2
  apply stdTriangleLoop_image.subset
  exact ⟨_, ⟨hx.1, by simpa using hx.2.le⟩, rfl⟩

theorem triangleCircleMap_bijective :
    Function.Bijective (fun x : loopCircle =>
      (⟨triangleCircleMap x, triangleCircleMap_mem x⟩ : stdSimplexBoundary 2)) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    apply (AddCircle.equivIco (1 : ℝ) 0).injective
    apply Subtype.ext
    exact injOn_stdTriangleLoop
      (by simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2)
      (by simpa using (AddCircle.equivIco (1 : ℝ) 0 y).2) (congrArg Subtype.val h)
  · intro x
    obtain ⟨t, ht, htx⟩ := stdTriangleLoop_image.symm.subset x.2
    exact ⟨(t : loopCircle), Subtype.ext ((triangleCircleMap_coe ht).trans htx)⟩

noncomputable def stdTriangleCircleHomeomorph : loopCircle ≃ₜ stdSimplexBoundary 2 :=
  (triangleCircleMap_continuous.subtype_mk triangleCircleMap_mem).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ triangleCircleMap_bijective)

theorem stdTriangleCircleHomeomorph_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (stdTriangleCircleHomeomorph (t : loopCircle) : Fin 3 → ℝ) = stdTriangleLoop t :=
  triangleCircleMap_coe ht

private theorem triangleCircleMap_shift (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    triangleCircleMap (t : loopCircle) = stdTriangleLoop (t - k) := by
  have hk : ((k : ℝ) : loopCircle) = 0 := by
    have h := @AddCircle.coe_zsmul ℝ _ (1 : ℝ) k 1
    simpa only [zsmul_eq_mul, mul_one, AddCircle.coe_period, smul_zero] using h
  have ht' : t - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq : ((t - k : ℝ) : loopCircle) = (t : loopCircle) := by
    rw [AddCircle.coe_sub, hk, sub_zero]
  rw [← heq]
  exact triangleCircleMap_coe ht'

private theorem triangleCircleMap_piecewiseAffine_interval (k : ℤ) :
    IsPiecewiseAffineOn (fun t : ℝ => triangleCircleMap (t : loopCircle))
      (Icc (k : ℝ) ((k : ℝ) + 1)) := by
  let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (-(k : ℝ)) (1 - k)
  have hA (t : ℝ) : A t = t - k := by
    dsimp [A]
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    ring
  have ha : IsPiecewiseAffineOn A (Icc (k : ℝ) ((k : ℝ) + 1)) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope A isHPolytope_Icc
  have hcomp := isPiecewiseAffineOn_stdTriangleLoop.comp ha
  have hmaps : Icc (k : ℝ) ((k : ℝ) + 1) ⊆ A ⁻¹' Icc (0 : ℝ) 1 := by
    intro t ht
    change A t ∈ Icc (0 : ℝ) 1
    rw [hA]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [inter_eq_left.mpr hmaps] at hcomp
  exact hcomp.congr fun t ht => by
    rw [triangleCircleMap_shift k ht]
    exact congrArg stdTriangleLoop (hA t).symm

theorem isPiecewiseAffineOn_stdTriangleCircleCover :
    IsPiecewiseAffineOn (fun t : ℝ =>
      (stdTriangleCircleHomeomorph (t : loopCircle) : Fin 3 → ℝ)) univ := by
  intro x hx
  let k : ℤ := ⌊x⌋
  have hleft := triangleCircleMap_piecewiseAffine_interval (k - 1)
  have hright := triangleCircleMap_piecewiseAffine_interval k
  have hcast : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by norm_cast
  rw [hcast, sub_add_cancel] at hleft
  have h := hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h
  have hk₀ : (k : ℝ) ≤ x := Int.floor_le x
  have hk₁ : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hmem : Icc ((k : ℝ) - 1) ((k : ℝ) + 1) ∈ nhds x :=
    Icc_mem_nhds (by linarith) hk₁
  have hh := h x ⟨by linarith, hk₁.le⟩
  exact (show IsPiecewiseAffineWithinAt
    (fun t : ℝ => triangleCircleMap (t : loopCircle))
    (univ ∩ Icc ((k : ℝ) - 1) ((k : ℝ) + 1)) x by simpa using hh).of_inter_of_mem_nhds hmem

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLHomeomorphOn.exists_polygonal_circle_product_coordinates
    {T J Q : Set E3} {f : E3 × E3 → E3} (hf : IsPLHomeomorphOn f (J ×ˢ Q) T)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q) :
    ∃ e : (loopCircle × loopCircle) ≃ₜ T, ∀ m n u v : ℤ, u * m + v * n = 1 →
      IsPLSphere 1 (range fun t : loopCircle => (e (m • t, n • t) : E3)) := by
  obtain ⟨α, hα⟩ := hJ
  obtain ⟨β, hβ⟩ := hQ
  let eJ := stdTriangleCircleHomeomorph.trans hα.homeomorph
  let eQ := stdTriangleCircleHomeomorph.trans hβ.homeomorph
  let e : (loopCircle × loopCircle) ≃ₜ T := (eJ.prodCongr eQ).trans
    ((Homeomorph.Set.prod J Q).symm.trans hf.homeomorph)
  refine ⟨e, fun m n u v hbez => ?_⟩
  apply isPLSphere_one_range_of_piecewiseAffine_circle
  · intro x y hxy
    have h := e.injective (Subtype.ext hxy)
    have hm := congrArg Prod.fst h
    have hn := congrArg Prod.snd h
    change m • x = m • y at hm
    change n • x = n • y at hn
    calc x = (u * m + v * n) • x := by rw [hbez, one_smul]
      _ = u • (m • x) + v • (n • x) := by rw [add_smul, mul_smul, mul_smul]
      _ = u • (m • y) + v • (n • y) := by rw [hm, hn]
      _ = (u * m + v * n) • y := by rw [add_smul, mul_smul, mul_smul]
      _ = y := by rw [hbez, one_smul]
  · let A : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap 0 ((m : ℝ), (n : ℝ))
    have hA (t : ℝ) : A t = ((m : ℝ) * t, (n : ℝ) * t) := by
      simp only [A, AffineMap.lineMap_apply_module]
      apply Prod.ext <;> simp [smul_eq_mul, mul_comm]
    let c : ℝ → Fin 3 → ℝ := fun t => stdTriangleCircleHomeomorph (t : loopCircle)
    have hc : IsPiecewiseAffineOn c univ := isPiecewiseAffineOn_stdTriangleCircleCover
    have hp := (hc.prodMap hc).comp (isPiecewiseAffineOn_of_affine A isOpen_univ)
    have hp' : IsPiecewiseAffineOn (fun t : ℝ =>
        (c ((m : ℝ) * t), c ((n : ℝ) * t))) univ := by
      simpa only [univ_prod_univ, preimage_univ, inter_univ, Function.comp_def,
        Prod.map_apply, hA] using hp
    let g : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun t => (c ((m : ℝ) * t), c ((n : ℝ) * t))
    have hgmaps : univ ⊆ g ⁻¹' (stdSimplexBoundary 2 ×ˢ stdSimplexBoundary 2) :=
      fun t _ => ⟨(stdTriangleCircleHomeomorph _).2, (stdTriangleCircleHomeomorph _).2⟩
    have hαβ := (hα.prodMap hβ).isPiecewiseAffineOn.comp hp'
    change IsPiecewiseAffineOn (Prod.map α β ∘ g)
      (univ ∩ g ⁻¹' (stdSimplexBoundary 2 ×ˢ stdSimplexBoundary 2)) at hαβ
    rw [inter_eq_left.mpr hgmaps] at hαβ
    have hfmap : univ ⊆ (Prod.map α β ∘ g) ⁻¹' (J ×ˢ Q) := by
      intro t _
      exact ⟨hα.bijOn.mapsTo (hgmaps (mem_univ t)).1,
        hβ.bijOn.mapsTo (hgmaps (mem_univ t)).2⟩
    have hresult := hf.isPiecewiseAffineOn.comp hαβ
    rw [inter_eq_left.mpr hfmap] at hresult
    apply hresult.congr
    intro t _
    change f (α (stdTriangleCircleHomeomorph (m • (t : loopCircle))),
      β (stdTriangleCircleHomeomorph (n • (t : loopCircle)))) =
        f (α (stdTriangleCircleHomeomorph (((m : ℝ) * t : ℝ) : loopCircle)),
          β (stdTriangleCircleHomeomorph (((n : ℝ) * t : ℝ) : loopCircle)))
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul]

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "C2" => Metric.sphere (0 : E2) 1

private noncomputable def boundarySphereHomeomorph (n : ℕ) :
    stdSimplexBoundary (n + 1) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  let β : stdSimplexBoundary (n + 1) ≃ₜ DifferentialGeometry.Simplex.boundary (Fin (n + 2)) :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk fun z => z.2.1).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact β.trans (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm)

private theorem nonempty_solidTorus_firstHomology_equiv_int {S : Set E3}
    (hS : IsTopologicalSolidTorus S) :
    Nonempty (integralSingularHomology 1 S ≃ₗ[ℤ] ℤ) := by
  obtain ⟨φ⟩ := hS
  let D := Metric.closedBall (0 : E2) 1
  let p : D := ⟨0, by simp [D]⟩
  let e : S ≃ₕ C2 := φ.toHomotopyEquiv.trans
    ((Homeomorph.prodComm D C2).toHomotopyEquiv.trans
      (DifferentialGeometry.Topology.Homotopy.HomotopyEquiv.productConvex C2 (convex_closedBall _ _) p))
  exact ⟨(integralSingularHomologyHomotopyEquiv 1 e).trans
    (integralSphereTopHomologyEquiv 0 E2 (by simp))⟩

private theorem exists_nonseparating_polygon_of_isPLTorus {T : Set E3} (hT : IsPLTorus T) :
    ∃ G : Set E3, IsPLSphere 1 G ∧ G ⊆ T ∧ IsPreconnected (T \ G) := by
  obtain ⟨L, hLfin, hL, hLc, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hχ : eulerChar L ≠ 2 := by
    intro hχ
    have hs := hL.isPLSphere_two_of_faceEulerChar_eq_two L hLc hχ
    rw [hLT] at hs
    obtain ⟨r, hr⟩ := hs
    let eS := hr.homeomorph.symm.trans (boundarySphereHomeomorph 2)
    let _ := integralSphereHomology_subsingleton 2 1 E3 (by simp) one_ne_zero (by norm_num)
    let _ : Subsingleton (integralSingularHomology 1 T) :=
      (integralSingularHomologyHomotopyEquiv 1 eS.toHomotopyEquiv).toEquiv.subsingleton
    obtain ⟨e⟩ := hT.2
    let _ : PathConnectedSpace C2 := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    let q := integralSphereTopHomologyEquiv 0 E2 (by simp)
    let eH : integralSingularHomology 1 T ≃ₗ[ℤ] (ℤ × ℤ) :=
      (((integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv).toAddEquiv.trans
        integralSingularHomologyOneProdEquiv.toAddEquiv).trans
          (q.toAddEquiv.prodCongr q.toAddEquiv)).toIntLinearEquiv
    have h := congrArg eH
      (Subsingleton.elim (eH.symm (0, 0)) (eH.symm (1, 0)))
    have hz := congrArg Prod.fst h
    simp only [LinearEquiv.apply_symm_apply] at hz
    exact zero_ne_one hz
  obtain ⟨G, hG, hGL, hnonsep⟩ :=
    hL.exists_isPLSphere_one_isPreconnected_sdiff L hLc hχ
  exact ⟨G, hG, hGL.trans hLT.subset, by rwa [hLT] at hnonsep⟩

private theorem exists_primitive_polygon_coordinates {T : Set E3} (hT : IsPLTorus T) :
    ∃ e : (loopCircle × loopCircle) ≃ₜ T, ∀ m n u v : ℤ, u * m + v * n = 1 →
      IsPLSphere 1 (range fun t : loopCircle => (e (m • t, n • t) : E3)) := by
  obtain ⟨G, hG, hGT, hn⟩ := exists_nonseparating_polygon_of_isPLTorus hT
  obtain ⟨J, Q, f, -, hJ, hQ, hf, -, -⟩ :=
    ThreeManifold.exists_product_chart_nonseparating hT hG hGT hn
  exact hf.exists_polygonal_circle_product_coordinates hJ hQ

theorem IsCombinatorialSolidTorus.exists_isPLSphere_one_carriesFirstHomologyOnto_frontier
    {S : Set E3} (hS : IsCombinatorialSolidTorus S) :
    ∃ G : Set E3, IsPLSphere 1 G ∧ G ⊆ frontier S ∧ CarriesFirstHomologyOnto G S := by
  obtain ⟨e, he⟩ := exists_primitive_polygon_coordinates hS.isPLTorus_frontier
  obtain ⟨eS⟩ := nonempty_solidTorus_firstHomology_equiv_int hS.1
  let hCS := hS.isPolyhedron.isClosed.frontier_subset
  let i : C(frontier S, S) := ⟨inclusion hCS, continuous_inclusion hCS⟩
  let R : C(loopCircle × loopCircle, S) := i.comp ⟨e, e.continuous⟩
  have hi : Function.Surjective (integralSingularHomologyMap 1 i) := by
    intro a
    obtain ⟨x, hx⟩ := hS.bijective_integralSingularHomologyMap_frontier_pair.2 (a, 0)
    exact ⟨x, congrArg Prod.fst hx⟩
  have hR : Function.Surjective (integralSingularHomologyMap 1 R) := by
    change Function.Surjective (integralSingularHomologyMap 1
      (i.comp (⟨e, e.continuous⟩ : C(loopCircle × loopCircle, frontier S))))
    rw [integralSingularHomologyMap_comp]
    exact hi.comp (integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv).surjective
  let c := stdTriangleCircleHomeomorph.trans (boundarySphereHomeomorph 1)
  let _ : PathConnectedSpace C2 := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  let _ : PathConnectedSpace loopCircle := c.symm.surjective.pathConnectedSpace c.symm.continuous
  let eC : integralSingularHomology 1 loopCircle ≃ₗ[ℤ] ℤ :=
    (integralSingularHomologyHomotopyEquiv 1 c.toHomotopyEquiv).trans
      (integralSphereTopHomologyEquiv 0 E2 (by simp))
  let eP : integralSingularHomology 1 (loopCircle × loopCircle) ≃ₗ[ℤ] (ℤ × ℤ) :=
    (integralSingularHomologyOneProdEquiv.toAddEquiv.trans
      (eC.toAddEquiv.prodCongr eC.toAddEquiv)).toIntLinearEquiv
  let A : (ℤ × ℤ) →ₗ[ℤ] ℤ := eS.toLinearMap.comp
    ((integralSingularHomologyMap 1 R).comp eP.symm.toLinearMap)
  have hA : Function.Surjective A := eS.surjective.comp (hR.comp eP.symm.surjective)
  obtain ⟨x, hx⟩ := hA 1
  let m := x.1
  let n := x.2
  let u := A (1, 0)
  let v := A (0, 1)
  have hbez : u * m + v * n = 1 := by
    have hx' : x = m • (1, 0) + n • (0, 1) := by
      ext <;> simp [m, n]
    rw [hx', map_add, map_smul, map_smul] at hx
    simpa only [smul_eq_mul, mul_comm] using hx
  let p : C(loopCircle, loopCircle × loopCircle) :=
    ⟨fun t => (m • t, n • t),
      (continuous_id.zsmul m).prodMk (continuous_id.zsmul n)⟩
  let b := eC.symm 1
  have hp₁ : integralSingularHomologyMap 1 ContinuousMap.fst
      (integralSingularHomologyMap 1 p b) = m • b := by
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    change integralSingularHomologyMap 1 (m • ContinuousMap.id loopCircle) b = m • b
    rw [integralSingularHomologyMap_one_zsmul, integralSingularHomologyMap_id]
    rfl
  have hp₂ : integralSingularHomologyMap 1 ContinuousMap.snd
      (integralSingularHomologyMap 1 p b) = n • b := by
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    change integralSingularHomologyMap 1 (n • ContinuousMap.id loopCircle) b = n • b
    rw [integralSingularHomologyMap_one_zsmul, integralSingularHomologyMap_id]
    rfl
  have hmb : eC (m • b) = m • eC b := map_zsmul eC.toAddEquiv m b
  have hnb : eC (n • b) = n • eC b := map_zsmul eC.toAddEquiv n b
  have hpx : eP (integralSingularHomologyMap 1 p b) = x := by
    change (eC (integralSingularHomologyMap 1 ContinuousMap.fst
        (integralSingularHomologyMap 1 p b)),
      eC (integralSingularHomologyMap 1 ContinuousMap.snd
        (integralSingularHomologyMap 1 p b))) = x
    rw [hp₁, hp₂, hmb, hnb]
    simp [b, m, n]
  have hgen : integralSingularHomologyMap 1 R
      (integralSingularHomologyMap 1 p b) = eS.symm 1 := by
    apply eS.injective
    rw [LinearEquiv.apply_symm_apply]
    have hp' := congrArg eP.symm hpx
    rw [LinearEquiv.symm_apply_apply] at hp'
    rw [hp']
    exact hx
  let G : Set E3 := range fun t : loopCircle => (e (p t) : E3)
  have hG : IsPLSphere 1 G := he m n u v hbez
  have hGT : G ⊆ frontier S := by
    rintro y ⟨t, rfl⟩
    exact (e (p t)).2
  have hGS : G ⊆ S := hGT.trans hCS
  let q : C(loopCircle, G) :=
    ⟨fun t => ⟨e (p t), ⟨t, rfl⟩⟩,
      (continuous_subtype_val.comp (e.continuous.comp p.continuous)).subtype_mk _⟩
  refine ⟨G, hG, hGT, hGS, fun hsub a => ?_⟩
  let j : C(G, S) := ⟨inclusion hsub, continuous_inclusion hsub⟩
  have hj : j.comp q = R.comp p := by ext t; rfl
  have hjgen : integralSingularHomologyMap 1 j
      (integralSingularHomologyMap 1 q b) = eS.symm 1 := by
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hj,
      integralSingularHomologyMap_comp]
    exact hgen
  refine ⟨eS a • integralSingularHomologyMap 1 q b, ?_⟩
  change integralSingularHomologyMap 1 j (eS a • integralSingularHomologyMap 1 q b) = a
  have hscale : integralSingularHomologyMap 1 j
      (eS a • integralSingularHomologyMap 1 q b) =
      eS a • integralSingularHomologyMap 1 j (integralSingularHomologyMap 1 q b) :=
    map_zsmul (integralSingularHomologyMap 1 j).toAddMonoidHom (eS a) _
  rw [hscale, hjgen]
  apply eS.injective
  have hscaleS : eS (eS a • eS.symm 1) = eS a • eS (eS.symm 1) :=
    map_zsmul eS.toAddEquiv (eS a) _
  rw [hscaleS, LinearEquiv.apply_symm_apply]
  simp

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem disk_firstHomology_subsingleton {D : Set E3} (hD : IsPLBall 2 D) :
    Subsingleton (integralSingularHomology 1 D) := by
  let _ := hD.contractibleSpace
  exact integralSingularHomology_subsingleton_of_contractible 1 one_ne_zero D

private theorem separating_subsurface_dichotomy {S W J : Set E3}
    {ι : Type*} [Finite ι] {C : ι → Set E3} (hS : IsCombinatorialSolidTorus S)
    (hJ : IsPLSphere 1 J) (hJT : J ⊆ frontier S) (hJS : CarriesFirstHomologyOnto J S)
    (hW : W ⊆ frontier S) (hWc : IsClosed W) (hC : ∀ i, IsPLSphere 1 (C i))
    (hCW : ∀ i, C i ⊆ W) (hCd : Pairwise fun i j => Disjoint (C i) (C j))
    (hfr : W ∩ closure (frontier S \ W) ⊆ ⋃ i, C i)
    (hsep : ∀ i, ¬ IsPreconnected (frontier S \ C i)) :
    (∃ G, IsPLSphere 1 G ∧ G ⊆ W ∧ CarriesFirstHomologyOnto G S) ∨
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hW.trans hS.isPolyhedron.isClosed.frontier_subset),
          continuous_inclusion _⟩ : C(W, S))) = ⊥ := by
  classical
  by_cases hsing : Subsingleton (integralSingularHomology 1 S)
  · right
    apply le_antisymm _ bot_le
    intro a _
    rw [Submodule.mem_bot]
    exact hsing.elim _ _
  have hT := hS.isPLTorus_frontier
  have hTS := hS.isPolyhedron.isClosed.frontier_subset
  obtain ⟨K, hKfin, hK, hKc, hKT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite K.faces := hKfin.to_subtype
  have hKS : K.space ⊆ S := hKT.subset.trans hTS
  have hJK : J ⊆ K.space := hJT.trans hKT.symm.subset
  choose D r hr hDT hCr using fun i =>
    hT.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff (hC i)
      ((hCW i).trans hW) (hsep i)
  have hD : ∀ i, IsPLBall 2 (D i) := fun i => ⟨r i, hr i⟩
  have hDK : ∀ i, D i ⊆ K.space := fun i => (hDT i).trans hKT.symm.subset
  have hpair : ∀ i j, (K.space \ (D i ∪ D j)).Nonempty := by
    intro i j
    by_contra hne
    have hcover : K.space ⊆ D i ∪ D j := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hne)
    obtain ⟨J', -, hJ'K, hJ'D, -, hJ'S⟩ :=
      hK.exists_isPLSphere_one_avoiding_disk (hD i) (hDK i) hJ hJK hKS hJS
        isOpen_univ (subset_univ _)
    have hJ'Dj : J' ⊆ D j := fun x hx =>
      (hcover (hJ'K hx)).resolve_left (disjoint_left.mp hJ'D hx)
    exact hsing ((hJ'S.mono hJ'Dj ((hDT j).trans hTS)).subsingleton
      (disk_firstHomology_subsingleton (hD j)))
  have hdisr : Pairwise fun i j => Disjoint (r i '' stdSimplexBoundary 2)
      (r j '' stdSimplexBoundary 2) := by
    intro i j hij
    rw [← hCr i, ← hCr j]
    exact hCd hij
  obtain ⟨κ, hκ, B, hBD, hBd, hBunion⟩ :=
    hK.exists_disjoint_disk_subfamily_of_disjoint_boundaries hKc hr hDK hdisr hpair
  let _ : Finite κ := hκ
  have hB : ∀ b, IsPLBall 2 (B b) := fun b => by
    obtain ⟨i, hi⟩ := hBD b
    exact hi ▸ hD i
  have hBK : ∀ b, B b ⊆ K.space := fun b => by
    obtain ⟨i, hi⟩ := hBD b
    exact hi ▸ hDK i
  have hBU : (⋃ b, B b) ⊆ S := (iUnion_subset hBK).trans hKS
  have hCB : (⋃ i, C i) ⊆ ⋃ b, B b := by
    rw [hBunion]
    refine iUnion_mono fun i => ?_
    rw [hCr i, ← (hr i).image_eq]
    exact image_mono fun x hx => hx.1
  have hQ := hK.isConnected_sdiff_iUnion_of_isPLBall_two hKc hB hBK hBd
  have hcov : K.space \ ⋃ b, B b ⊆ (closure (frontier S \ W))ᶜ ∪ Wᶜ := by
    intro x hx
    by_cases hxW : x ∈ W
    · exact Or.inl fun hcl => hx.2 (hCB (hfr ⟨hxW, hcl⟩))
    · exact Or.inr hxW
  have hemp : (K.space \ ⋃ b, B b) ∩ ((closure (frontier S \ W))ᶜ ∩ Wᶜ) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx =>
      hx.2.1 (subset_closure ⟨hKT.subset hx.1.1, hx.2.2⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp hQ.isPreconnected _ _
    isClosed_closure.isOpen_compl hWc.isOpen_compl hcov hemp with hinside | houtside
  · left
    obtain ⟨G, hG, hGK, hGdis, hGS⟩ :=
      hK.exists_isPLSphere_one_avoiding_disjoint_disks B hB hBK hBd hJ hJK hKS hJS
    refine ⟨G, hG, ?_, hGS⟩
    intro x hx
    by_contra hxW
    exact hinside ⟨hGK hx, disjoint_left.mp hGdis hx⟩
      (subset_closure ⟨hKT.subset (hGK hx), hxW⟩)
  · right
    have hWB : W ⊆ ⋃ b, B b := by
      intro x hx
      by_contra hxB
      exact houtside ⟨hKT.symm.subset (hW hx), hxB⟩ hx
    have hzero : Subsingleton (integralSingularHomology 1 (⋃ b, B b)) :=
      (carriesFirstHomologyOnto_self _).subsingleton_of_iUnion
        (fun b => (hB b).isPolyhedron.isClosed) hBd
        (fun b => disk_firstHomology_subsingleton (hB b))
    have hle := range_integralSingularHomologyMap_inclusion_mono (hW.trans hTS) hBU hWB
    refine le_antisymm (hle.trans ?_) bot_le
    rintro _ ⟨a, rfl⟩
    rw [hzero.elim a 0, map_zero]
    exact Submodule.zero_mem _

theorem IsCombinatorialSolidTorus.exists_polygon_carrier_or_range_eq_bot_of_separating_boundary
    {S W : Set E3} {ι : Type*} [Finite ι] {C : ι → Set E3}
    (hS : IsCombinatorialSolidTorus S) (hW : W ⊆ frontier S) (hWc : IsClosed W)
    (hC : ∀ i, IsPLSphere 1 (C i)) (hCW : ∀ i, C i ⊆ W)
    (hCd : Pairwise fun i j => Disjoint (C i) (C j))
    (hfr : W ∩ closure (frontier S \ W) ⊆ ⋃ i, C i)
    (hsep : ∀ i, ¬ IsPreconnected (frontier S \ C i)) :
    (∃ G, IsPLSphere 1 G ∧ G ⊆ W ∧ CarriesFirstHomologyOnto G S) ∨
      LinearMap.range (integralSingularHomologyMap 1
        (⟨inclusion (hW.trans hS.isPolyhedron.isClosed.frontier_subset),
          continuous_inclusion _⟩ : C(W, S))) = ⊥ := by
  obtain ⟨J, hJ, hJT, hJS⟩ := hS.exists_isPLSphere_one_carriesFirstHomologyOnto_frontier
  exact separating_subsurface_dichotomy hS hJ hJT hJS hW hWc hC hCW hCd hfr hsep

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.exists_iUnion_isPLSphere_one
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) :
    ∃ (n : ℕ) (C : Fin n → Set E), (∀ i, IsPLSphere 1 (C i)) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ K.space = ⋃ i, C i := by
  classical
  let _ : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  let _ := Fintype.ofFinite (ConnectedComponents K.space)
  let e := (Fintype.equivFin (ConnectedComponents K.space)).symm
  refine ⟨_, fun i => (PiecewiseLinear.connectedComponentComplex K (e i)).space, ?_, ?_, ?_⟩
  · intro i
    let _ : Finite (PiecewiseLinear.connectedComponentComplex K (e i)).faces :=
      (connectedComponentComplex_faces_finite K (e i)).to_subtype
    exact isPLSphere_one_of_edgeGraph_connected _ (hK.connectedComponentComplex (e i))
      (edgeGraph_connected_of_isConnected_space _
        (isConnected_connectedComponentComplex_space K (e i)))
  · intro i j hij
    exact pairwise_disjoint_connectedComponentComplex_space K
      (fun heq => hij (e.injective heq))
  · change K.space = ⋃ i, (PiecewiseLinear.connectedComponentComplex K (e i)).space
    exact (iUnion_connectedComponentComplex_space K).symm.trans
      (e.surjective.iUnion_comp
        (fun c => (PiecewiseLinear.connectedComponentComplex K c).space)).symm

theorem IsCombinatorialManifold.exists_compact_subsurface_neighborhood
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {C U : Set E}
    (hC : IsCompact C) (hCK : C ⊆ K.space) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (_ : L.faces.Finite)
      (n : ℕ) (G : Fin n → Set E), IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ K.space ∩ U ∧ (∀ x ∈ C, L.space ∈ 𝓝[K.space] x) ∧
      (∀ i, IsPLSphere 1 (G i)) ∧ (Pairwise fun i j => Disjoint (G i) (G j)) ∧
      L.space ∩ closure (K.space \ L.space) = ⋃ i, G i := by
  classical
  obtain ⟨K', L, hK', hK'fin, hLK', hL, hLU, hLC⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_isSubdivision_neighborhood hC hCK hU hCU
  let _ : Finite K'.faces := hK'fin.to_subtype
  have hLfin := hK'fin.subset hLK'
  let _ : Finite L.faces := hLfin.to_subtype
  let _ : Finite (boundaryComplex 2 L).faces := (boundaryComplex_faces_finite 2 L).to_subtype
  obtain ⟨n, G, hG, hGdis, hGeq⟩ :=
    (isCombinatorialManifold_boundaryComplex L hL).exists_iUnion_isPLSphere_one
  refine ⟨L, hLfin, n, G, hL, ?_, hLC, hG, hGdis, ?_⟩
  · refine subset_inter ?_ hLU
    rw [← hK'.space_eq]
    exact space_mono_of_faces_subset hLK'
  · rw [← hK'.space_eq,
      inter_closure_sdiff_space_eq_boundaryComplex_of_isCombinatorialManifold K' L
        (hK.of_isSubdivision hK') hL hLK', hGeq]

end DifferentialGeometry.Topology.PiecewiseLinear
end

namespace DifferentialGeometry.Topology.PiecewiseLinear.PolygonCycleResolution

local notation "E3" => EuclideanSpace ℝ (Fin 3)

noncomputable def firstHomologyInclusion {A B : Set E3} (h : A ⊆ B) :
    integralSingularHomology 1 A →ₗ[ℤ] integralSingularHomology 1 B :=
  integralSingularHomologyMap 1 ⟨inclusion h, continuous_inclusion h⟩

private theorem firstHomologyInclusion_comp {A B C : Set E3} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (a : integralSingularHomology 1 A) :
    firstHomologyInclusion hBC (firstHomologyInclusion hAB a) =
      firstHomologyInclusion (hAB.trans hBC) a := by
  rw [firstHomologyInclusion, firstHomologyInclusion, ← LinearMap.comp_apply,
    ← integralSingularHomologyMap_comp]
  rfl

private theorem exists_compact_firstHomology_preimage {A : Set E3}
    (a : integralSingularHomology 1 A) :
    ∃ C : Set E3, IsCompact C ∧ ∃ hCA : C ⊆ A,
      ∃ b : integralSingularHomology 1 C, firstHomologyInclusion hCA b = a := by
  obtain ⟨c, rfl⟩ := integralOneCycleClass_surjective a
  let z := (integralSingularChainMap (singularSubspaceInclusion A)).f 1 c.val
  have hz : z ∈ integralSingularChainsIn 1 A := by
    rw [integralSingularChainsIn_eq_range]
    exact ⟨c.val, rfl⟩
  obtain ⟨C, hC, hCA, hzC⟩ := exists_isCompact_support_of_mem_integralSingularChainsIn 1 hz
  rw [integralSingularChainsIn_eq_range] at hzC
  obtain ⟨d, hd⟩ := hzC
  have hdc : (integralSingularChains C).d 1 0 d = 0 :=
    integralSingularChains_d_eq_zero_of_inclusion (by
      rw [hd]
      exact integralSingularChains_d_inclusion_eq_zero c.property)
  let dC : integralSingularCycles 0 C := ⟨d, hdc⟩
  refine ⟨C, hC, hCA, integralOneCycleClass dC, ?_⟩
  apply integralOneCycleClass_map
  apply integralSingularChainInclusion_injective 1 A
  rw [integralSingularChainMap_inclusion_apply]
  exact hd

private theorem exists_oriented_cycle_multiple {G : Set E3} (hG : IsPLSphere 1 G)
    (a : integralSingularHomology 1 G) :
    ∃ c : integralSingularCycles 0 G,
      AddSubgroup.zmultiples (integralOneCycleClass c) = ⊤ ∧
        ∃ m : ℤ, a = m • integralOneCycleClass c := by
  obtain ⟨e⟩ := hG.nonempty_integralSingularHomology_one_equiv_int
  obtain ⟨c, hc⟩ := integralOneCycleClass_surjective (e.symm 1)
  have hmul (b : integralSingularHomology 1 G) : b = e b • integralOneCycleClass c := by
    apply e.injective
    simp [hc]
  refine ⟨c, ?_, e a, hmul a⟩
  apply top_unique
  intro b _
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨e b, (hmul b).symm⟩

private theorem not_mem_closure_sdiff_of_mem_nhdsWithin {T W : Set E3} {x : E3}
    (hx : W ∈ 𝓝[T] x) : x ∉ closure (T \ W) := by
  obtain ⟨V, hV, hxV, hVT⟩ := mem_nhdsWithin.mp hx
  intro hcl
  obtain ⟨y, hyV, hyT, hyW⟩ := mem_closure_iff.mp hcl V hV hxV
  exact hyW (hVT ⟨hyV, hyT⟩)

private theorem firstHomologyInclusion_range_eq_of_eq {A B S : Set E3}
    (hAB : A = B) (hAS : A ⊆ S) (hBS : B ⊆ S) :
    LinearMap.range (firstHomologyInclusion hAS) =
      LinearMap.range (firstHomologyInclusion hBS) := by
  subst B
  rfl

private theorem exists_polygon_of_annular_compact_support {S U C K : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hU : IsOpen U) (hTS : frontier S ∩ U ⊆ S)
    (hC : IsCompact C) (hCTU : C ⊆ frontier S ∩ U)
    (a : integralSingularHomology 1 S)
    (haC : a ∈ LinearMap.range (firstHomologyInclusion (hCTU.trans hTS))) (haz : a ≠ 0)
    (hK : IsPLSphere 1 K) (hKT : K ⊆ frontier S)
    (hKsep : IsPreconnected (frontier S \ K)) (hCK : Disjoint C K) :
    ∃ (G : Set E3) (_ : IsPLSphere 1 G) (hGU : G ⊆ frontier S ∩ U),
      a ∈ LinearMap.range (firstHomologyInclusion (hGU.trans hTS)) := by
  have hT : IsPLTorus (frontier S) := hS.isPLTorus_frontier
  obtain ⟨L, hLfin, hL, -, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hCL : C ⊆ L.space := hLT.symm ▸ (hCTU.trans inter_subset_left)
  have hCUK : C ⊆ U \ K := fun x hx =>
    ⟨(hCTU hx).2, disjoint_left.mp hCK hx⟩
  obtain ⟨W, hWfin, n, G, -, hWU, hCW, hG, hGdis, hfr⟩ :=
    hL.exists_compact_subsurface_neighborhood hC hCL (hU.sdiff hK.isPolyhedron.isClosed) hCUK
  let _ : Finite W.faces := hWfin.to_subtype
  have hCWsub : C ⊆ W.space := fun x hx => mem_of_mem_nhdsWithin (hCL hx) (hCW x hx)
  rw [hLT] at hWU hfr
  have hWT : W.space ⊆ frontier S := hWU.trans inter_subset_left
  have hWTU : W.space ⊆ frontier S ∩ U := fun x hx => ⟨(hWU hx).1, (hWU hx).2.1⟩
  have hGW : ∀ i, G i ⊆ W.space := fun i x hx =>
    ((hfr.symm ▸ (mem_iUnion.mpr ⟨i, hx⟩)) : x ∈ W.space ∩ closure
      (frontier S \ W.space)).1
  have hGT : ∀ i, G i ⊆ frontier S := fun i => (hGW i).trans hWT
  have hGKU : ∀ i, G i ⊆ frontier S ∩ U := fun i => (hGW i).trans hWTU
  have hWK : Disjoint W.space K := disjoint_left.mpr fun x hx hxK => (hWU hx).2.2 hxK
  have hGK : ∀ i, Disjoint (G i) K := fun i => hWK.mono_left (hGW i)
  have himage : id '' frontier S ⊆ S := by
    simpa only [image_id] using hS.isPolyhedron.isClosed.frontier_subset
  have hWr : LinearMap.range (integralSingularHomologyMap 1
      (⟨inclusion ((image_mono hWT).trans himage), continuous_inclusion _⟩ :
        C(id '' W.space, S))) =
      LinearMap.range (firstHomologyInclusion (hWTU.trans hTS)) :=
    firstHomologyInclusion_range_eq_of_eq (image_id W.space) _ _
  have hGr (i : Fin n) : LinearMap.range (integralSingularHomologyMap 1
      (⟨inclusion ((image_mono (hGT i)).trans himage), continuous_inclusion _⟩ :
        C(id '' G i, S))) =
      LinearMap.range (firstHomologyInclusion ((hGKU i).trans hTS)) :=
    firstHomologyInclusion_range_eq_of_eq (image_id (G i)) _ _
  have haW : a ∈ LinearMap.range (firstHomologyInclusion (hWTU.trans hTS)) := by
    obtain ⟨b, rfl⟩ := haC
    refine ⟨firstHomologyInclusion hCWsub b, ?_⟩
    exact firstHomologyInclusion_comp hCWsub (hWTU.trans hTS) b
  rcases hT.range_integralSingularHomologyMap_le_or_eq_bot_of_disjoint hK hKT hKsep
    hG hGT hGdis hGK hWT (isPolyhedron_space W).isClosed hWK hfr.subset
    (φ := id) continuousOn_id (fun _ _ _ _ h => h) himage with ⟨i, hi⟩ | hbot
  · rw [hWr, hGr i] at hi
    exact ⟨G i, hG i, hGKU i, hi haW⟩
  · rw [hWr] at hbot
    rw [hbot] at haW
    exact (haz haW).elim

theorem exists_disjoint_oriented_polygons_of_nonzero_cycle {S U : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hU : IsOpen U)
    (hTS : frontier S ∩ U ⊆ S) (c : integralSingularCycles 0 (frontier S ∩ U : Set E3))
    (hcnz : firstHomologyInclusion hTS (integralOneCycleClass c) ≠ 0) :
    ∃ (n : ℕ) (G : Fin (n + 1) → Set E3) (_hG : ∀ i, IsPLSphere 1 (G i))
      (hGU : ∀ i, G i ⊆ frontier S ∩ U)
      (cG : ∀ i, integralSingularCycles 0 (G i)) (m : Fin (n + 1) → ℤ),
      Pairwise (fun i j => Disjoint (G i) (G j)) ∧
        (∀ i, AddSubgroup.zmultiples (integralOneCycleClass (cG i)) = ⊤) ∧
          firstHomologyInclusion hTS (integralOneCycleClass c) =
            ∑ i, m i • firstHomologyInclusion ((hGU i).trans hTS)
              (integralOneCycleClass (cG i)) := by
  classical
  let a := firstHomologyInclusion hTS (integralOneCycleClass c)
  obtain ⟨C, hC, hCTU, b, hb⟩ := exists_compact_firstHomology_preimage (integralOneCycleClass c)
  have hab : firstHomologyInclusion (hCTU.trans hTS) b = a := by
    rw [← firstHomologyInclusion_comp hCTU hTS, hb]
  have haC : a ∈ LinearMap.range (firstHomologyInclusion (hCTU.trans hTS)) := ⟨b, hab⟩
  have haz : a ≠ 0 := hcnz
  have hT : IsPLTorus (frontier S) := hS.isPLTorus_frontier
  obtain ⟨L, hLfin, hL, -, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hCL : C ⊆ L.space := hLT.symm ▸ (hCTU.trans inter_subset_left)
  obtain ⟨W, hWfin, k, B, -, hWU, hCW, hB, hBdis, hfr⟩ :=
    hL.exists_compact_subsurface_neighborhood hC hCL hU (hCTU.trans inter_subset_right)
  let _ : Finite W.faces := hWfin.to_subtype
  rw [hLT] at hWU hCW hfr
  have hCWsub : C ⊆ W.space := fun x hx => mem_of_mem_nhdsWithin (hCTU hx).1 (hCW x hx)
  have hBW : ∀ i, B i ⊆ W.space := fun i x hx =>
    ((hfr.symm ▸ (mem_iUnion.mpr ⟨i, hx⟩)) : x ∈ W.space ∩ closure
      (frontier S \ W.space)).1
  have hWT : W.space ⊆ frontier S := hWU.trans inter_subset_left
  have hBT : ∀ i, B i ⊆ frontier S := fun i => (hBW i).trans hWT
  have hpolygon : ∃ (G : Set E3) (_ : IsPLSphere 1 G) (hGU : G ⊆ frontier S ∩ U),
      a ∈ LinearMap.range (firstHomologyInclusion (hGU.trans hTS)) := by
    by_cases hex : ∃ i, IsPreconnected (frontier S \ B i)
    · obtain ⟨i, hi⟩ := hex
      have hCB : Disjoint C (B i) := by
        apply disjoint_left.mpr
        intro x hxC hxB
        have hxfr : x ∈ W.space ∩ closure (frontier S \ W.space) :=
          hfr.symm ▸ mem_iUnion.mpr ⟨i, hxB⟩
        exact not_mem_closure_sdiff_of_mem_nhdsWithin (hCW x hxC) hxfr.2
      exact exists_polygon_of_annular_compact_support hS hU hTS hC hCTU a haC haz
        (hB i) (hBT i) hi hCB
    · have hsep : ∀ i, ¬ IsPreconnected (frontier S \ B i) := fun i hi => hex ⟨i, hi⟩
      rcases hS.exists_polygon_carrier_or_range_eq_bot_of_separating_boundary
        hWT (isPolyhedron_space W).isClosed hB hBW hBdis hfr.subset hsep with
        ⟨G, hG, hGW, hGS⟩ | hzero
      · have hGU : G ⊆ frontier S ∩ U := hGW.trans hWU
        exact ⟨G, hG, hGU, hGS.2 (hGU.trans hTS) a⟩
      · have haW : a ∈ LinearMap.range (firstHomologyInclusion (hWU.trans hTS)) := by
          refine ⟨firstHomologyInclusion hCWsub b, ?_⟩
          exact (firstHomologyInclusion_comp hCWsub (hWU.trans hTS) b).trans hab
        change LinearMap.range (firstHomologyInclusion (hWU.trans hTS)) = ⊥ at hzero
        rw [hzero] at haW
        exact (haz haW).elim
  obtain ⟨G, hG, hGU, d, hd⟩ := hpolygon
  obtain ⟨cG, hgen, m, hm⟩ := exists_oriented_cycle_multiple hG d
  refine ⟨0, fun _ => G, fun _ => hG, fun _ => hGU, fun _ => cG, fun _ => m, ?_,
    fun _ => hgen, ?_⟩
  · intro i j hij
    exact (hij (Fin.ext (by omega))).elim
  · change a = ∑ _i : Fin 1,
      m • firstHomologyInclusion (hGU.trans hTS) (integralOneCycleClass cG)
    rw [Fin.sum_univ_one, ← hd, hm]
    exact map_zsmul (firstHomologyInclusion (hGU.trans hTS)).toAddMonoidHom m _

end DifferentialGeometry.Topology.PiecewiseLinear.PolygonCycleResolution

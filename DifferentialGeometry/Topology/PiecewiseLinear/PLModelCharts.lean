/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Homeomorph.Conjugate
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphOpen
public import DifferentialGeometry.Topology.PiecewiseLinear.ModelSlide
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPullback

@[expose] public section

section ChartSlide

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def slideSupport : Set (ℝ × ℝ × ℝ) := {p | |p.2.1| + |p.2.2| ≤ 1 ∧ |p.1| ≤ 3}

theorem isClosed_slideSupport : IsClosed slideSupport := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1| + |p.2.2| :=
    (continuous_abs.comp (continuous_fst.comp continuous_snd)).add
      (continuous_abs.comp (continuous_snd.comp continuous_snd))
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => |p.1| := continuous_abs.comp continuous_fst
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

theorem slideSupport_subset_closedBall : slideSupport ⊆ Metric.closedBall 0 3 := by
  rintro p ⟨h1, h2⟩
  have hy : |p.2.1| ≤ 3 := by
    have := abs_nonneg p.2.2
    linarith
  have hz : |p.2.2| ≤ 3 := by
    have := abs_nonneg p.2.1
    linarith
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨h2, hy, hz⟩

theorem isCompact_slideSupport : IsCompact slideSupport :=
  Metric.isCompact_of_isClosed_isBounded isClosed_slideSupport
    ((Metric.isBounded_closedBall).subset slideSupport_subset_closedBall)

theorem eqOn_slideMap_id_compl : EqOn slideMap id slideSupportᶜ := by
  intro p hp
  simp only [slideSupport, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hp
  rcases hp with h | h
  · exact slideMap_eq_self_of_width h.le
  · exact slideMap_eq_self_of_taper h.le

theorem slideAmount_le_max_taper (p : ℝ × ℝ × ℝ) : slideAmount p ≤ max 0 (slideTaper p) :=
  max_le_max (le_refl 0) (min_le_right _ _)

theorem mapsTo_slideMap_slideSupport : MapsTo slideMap slideSupport slideSupport := by
  rintro p ⟨h1, h2⟩
  have hnn := slideAmount_nonneg p
  have hmax := slideAmount_le_max_taper p
  rw [abs_le] at h2
  refine ⟨h1, ?_⟩
  have hfst : (slideMap p).1 = p.1 - slideAmount p := rfl
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [hfst]
    rcases le_total 0 p.1 with hx | hx
    · have hT : slideTaper p ≤ 3 / 2 := by
        simp only [slideTaper, abs_of_nonneg hx]
        linarith
      have hle : slideAmount p ≤ 3 / 2 := le_trans hmax (max_le (by norm_num) hT)
      linarith
    · have hT : slideTaper p = (3 + p.1) / 2 := by
        simp only [slideTaper, abs_of_nonpos hx]
        ring
      rw [hT] at hmax
      rcases le_total ((3 + p.1) / 2) 0 with hneg | hposs
      · rw [max_eq_left hneg] at hmax
        linarith
      · rw [max_eq_right hposs] at hmax
        linarith
  · rw [hfst]
    linarith

theorem mapsTo_slideMap_of_subset {T : Set (ℝ × ℝ × ℝ)} (hT : slideSupport ⊆ T) :
    MapsTo slideMap T T := by
  intro p hp
  by_cases hC : p ∈ slideSupport
  · exact hT (mapsTo_slideMap_slideSupport hC)
  · rw [eqOn_slideMap_id_compl hC]
    exact hp

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

theorem isPiecewiseAffineOn_chartSlide (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hsub : slideSupport ⊆ e.target) :
    IsPiecewiseAffineOn (e.conjugateMap slideMap) univ :=
  isPiecewiseAffineOn_conjugateMap e he hei
    (isPiecewiseAffineOn_slideMap.mono e.open_target (subset_univ _))
    (mapsTo_slideMap_of_subset hsub) isCompact_slideSupport hsub eqOn_slideMap_id_compl

omit [NormedSpace ℝ M] [FiniteDimensional ℝ M] in
theorem injective_chartSlide (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ))
    (hsub : slideSupport ⊆ e.target) : Function.Injective (e.conjugateMap slideMap) := by
  have hmaps := mapsTo_slideMap_of_subset hsub
  intro x y hxy
  by_cases hx : x ∈ e.source
  · by_cases hy : y ∈ e.source
    · rw [e.conjugateMap_of_mem _ hx, e.conjugateMap_of_mem _ hy] at hxy
      have h1 : slideMap (e x) ∈ e.target := hmaps (e.map_source hx)
      have h2 : slideMap (e y) ∈ e.target := hmaps (e.map_source hy)
      have hslide : slideMap (e x) = slideMap (e y) := by
        have := congrArg e hxy
        rwa [e.right_inv h1, e.right_inv h2] at this
      have hex : e x = e y := injective_slideMap hslide
      have := congrArg e.symm hex
      rwa [e.left_inv hx, e.left_inv hy] at this
    · rw [e.conjugateMap_of_mem _ hx, e.conjugateMap_of_notMem _ hy] at hxy
      exact absurd (hxy ▸ e.map_target (hmaps (e.map_source hx))) hy
  · by_cases hy : y ∈ e.source
    · rw [e.conjugateMap_of_notMem _ hx, e.conjugateMap_of_mem _ hy] at hxy
      exact absurd (hxy.symm ▸ e.map_target (hmaps (e.map_source hy))) hx
    · rwa [e.conjugateMap_of_notMem _ hx, e.conjugateMap_of_notMem _ hy] at hxy

omit [NormedSpace ℝ M] [FiniteDimensional ℝ M] in
theorem disjoint_chartSlide_image (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ))
    (hsub : slideSupport ⊆ e.target) (hA : modelBandA ⊆ e.target)
    (hQ : modelBandQ ⊆ e.target) :
    Disjoint (e.conjugateMap slideMap '' (e.symm '' modelBandA)) (e.symm '' modelBandQ) := by
  have hmaps := mapsTo_slideMap_of_subset hsub
  rw [Set.disjoint_left]
  rintro w ⟨u, ⟨p, hp, rfl⟩, rfl⟩ ⟨q, hq, hqe⟩
  have hps : e.symm p ∈ e.source := e.map_target (hA hp)
  have hval : e.conjugateMap slideMap (e.symm p) = e.symm (slideMap p) := by
    rw [e.conjugateMap_of_mem _ hps, e.right_inv (hA hp)]
  rw [hval] at hqe
  have h1 : slideMap p ∈ e.target := hmaps (hA hp)
  have hpq : slideMap p = q := by
    have hcong := congrArg e hqe
    rw [e.right_inv h1, e.right_inv (hQ hq)] at hcong
    exact hcong.symm
  exact Set.disjoint_left.mp disjoint_slideMap_image_modelBandA ⟨p, hp, rfl⟩ (hpq ▸ hq)

end DifferentialGeometry.Topology.PiecewiseLinear

end ChartSlide

section ModelDiskFilling

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.invFunOn_disk_filling_data {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {A Ab C D F J : Set M}
    (hA : IsPLCellOn 3 A Ab) (hAP : A ⊆ u '' P)
    (hC : IsPLCellOn 3 C (D ∪ F)) (hCP : C ⊆ u '' P)
    (hD : IsPLCellOn 2 D J) (hF : IsPLCellOn 2 F J)
    (hmeet : Ab ∩ C = F) (htrace : D ∩ Ab = J) :
    let τ := Function.invFunOn u P
    IsPLSphere 2 (τ '' Ab) ∧ IsPLBall 3 (τ '' C) ∧
      IsPLBall 2 ((τ '' Ab) ∩ (τ '' C)) ∧
      (τ '' Ab) ∩ (τ '' C) ⊆ frontier (τ '' C) ∧
      closure (frontier (τ '' C) \ (τ '' Ab)) = τ '' D := by
  let τ := Function.invFunOn u P
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hAbP : Ab ⊆ u '' P := hA.boundary_subset.trans hAP
  have hDP : D ⊆ u '' P := (subset_union_left.trans hC.boundary_subset).trans hCP
  have hFP : F ⊆ u '' P := (subset_union_right.trans hC.boundary_subset).trans hCP
  obtain ⟨a, ha, haB⟩ := hA.exists_isPLHomeomorphOn_invFunOn hu hAP
  obtain ⟨c, hc, hcB⟩ := hC.exists_isPLHomeomorphOn_invFunOn hu hCP
  obtain ⟨d, hd, hdB⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  obtain ⟨f, hf, -⟩ := hF.exists_isPLHomeomorphOn_invFunOn hu hFP
  have hCfront : frontier (τ '' C) = (τ '' D) ∪ (τ '' F) := by
    rw [← hc.image_stdSimplexBoundary, ← hcB, image_union]
  have hmeet' : (τ '' Ab) ∩ (τ '' C) = τ '' F := by
    rw [← hτi.image_inter hAbP hCP, hmeet]
  have htrace' : (τ '' D) ∩ (τ '' Ab) = τ '' J := by
    rw [← hτi.image_inter hDP hAbP, htrace]
  have hFAb : τ '' F ⊆ τ '' Ab := image_mono (hmeet ▸ inter_subset_left)
  refine ⟨haB.symm ▸ ha.isPLSphere_image_stdSimplexBoundary, ⟨c, hc⟩,
    hmeet'.symm ▸ (show IsPLBall 2 (τ '' F) from ⟨f, hf⟩), ?_, ?_⟩
  · rw [hmeet', hCfront]
    exact subset_union_right
  · have hdiff : frontier (τ '' C) \ (τ '' Ab) = (τ '' D) \ (τ '' J) := by
      rw [hCfront]
      ext x
      constructor
      · rintro ⟨hxD | hxF, hxAb⟩
        · exact ⟨hxD, fun hxJ => hxAb (htrace'.superset hxJ).2⟩
        · exact (hxAb (hFAb hxF)).elim
      · rintro ⟨hxD, hxJ⟩
        exact ⟨Or.inl hxD, fun hxAb => hxJ (htrace'.subset ⟨hxD, hxAb⟩)⟩
    rw [hdiff, hdB]
    exact hd.closure_sdiff_image_stdSimplexBoundary

end DifferentialGeometry.Topology.PiecewiseLinear

end ModelDiskFilling

section ModelRegionTransport

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.mono_of_isOpen {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {f : M → N} {S T : Set M} (hf : IsPLHomeomorphInto n f S)
    (hT : IsOpen T) (hTS : T ⊆ S) : IsPLHomeomorphInto n f T := by
  have hopen : IsOpen (f '' T) :=
    DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn
      (E := EuclideanSpace ℝ (Fin n)) hT (hf.continuousOn.mono hTS) (hf.injOn.mono hTS)
  refine ⟨hf.isPLOn.mono_of_isOpen hT hTS, hf.injOn.mono hTS, ?_⟩
  intro y hy
  obtain ⟨g, hg, hleft⟩ := hf.2.2 y (image_mono hTS hy)
  exact ⟨g, hg.mono_of_mem_nhdsWithin (image_mono hTS)
    (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hy)), hleft.mono hTS⟩

theorem IsPLHomeomorphInto.image_frontier_of_isCompact_subset_interior
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P D : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hD : IsCompact D) (hDP : D ⊆ interior P) :
    u '' frontier D = frontier (u '' D) :=
  (hu.mono_of_isOpen isOpen_interior interior_subset).image_frontier isOpen_interior hD hDP

theorem IsPLHomeomorphInto.invFunOn_region_topology
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {N : Set M} (hN : IsCompact N)
    (hNP : N ⊆ interior (u '' P)) :
    IsCompact (Function.invFunOn u P '' N) ∧
      Function.invFunOn u P '' N ⊆ interior P ∧
      u '' (Function.invFunOn u P '' N) = N ∧
      u '' frontier (Function.invFunOn u P '' N) = frontier N ∧
      u '' interior (Function.invFunOn u P '' N) = interior N := by
  have hsub := hNP.trans interior_subset
  have hinv := hu.injOn.leftInvOn_invFunOn
  have hcont : ContinuousOn (Function.invFunOn u P) (u '' P) :=
    fun x hx => (hu.isPLOn_inverse hinv x hx).continuousWithinAt
  have hcompact := hN.image_of_continuousOn (hcont.mono hsub)
  have hint : Function.invFunOn u P '' N ⊆ interior P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hu.image_interior.symm.subset (hNP hx)
    rw [hinv (interior_subset hy)]
    exact hy
  have himage : u '' (Function.invFunOn u P '' N) = N := by
    rw [image_image]
    exact (image_congr fun x hx =>
      hu.injOn.bijOn_image.invOn_invFunOn.2 (hsub hx)).trans (image_id' N)
  have hfront : u '' frontier (Function.invFunOn u P '' N) = frontier N := by
    rw [hu.image_frontier_of_isCompact_subset_interior hcompact hint, himage]
  refine ⟨hcompact, hint, himage, hfront, ?_⟩
  rw [← self_sdiff_frontier (s := Function.invFunOn u P '' N),
    (hu.injOn.mono (hint.trans interior_subset)).image_sdiff_subset
      hcompact.isClosed.frontier_subset,
    himage, hfront, self_sdiff_frontier]

theorem IsPLHomeomorphInto.image_interior_of_isCompact_subset_interior
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P D : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hD : IsCompact D) (hDP : D ⊆ interior P) :
    u '' interior D = interior (u '' D) := by
  rw [← self_sdiff_frontier (s := D),
    (hu.injOn.mono (hDP.trans interior_subset)).image_sdiff_subset hD.isClosed.frontier_subset,
    hu.image_frontier_of_isCompact_subset_interior hD hDP, self_sdiff_frontier]

end DifferentialGeometry.Topology.PiecewiseLinear

end ModelRegionTransport

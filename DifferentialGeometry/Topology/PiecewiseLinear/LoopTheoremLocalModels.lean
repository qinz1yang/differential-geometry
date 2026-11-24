/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Subpath
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitPrismChart
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskBoundaryCollar
public import DifferentialGeometry.Topology.Compactness.UniformTube
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolvedCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCarrier
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCrossingArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeSurfaceSubdivision
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCrossing
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedCellInDouble

@[expose] public section

section AdaptedCapPrism

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
theorem exists_centeredPrism_of_isPLOn {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [HasGroupoid M (plGroupoid 3)]
    {β : EuclideanSpace ℝ (Fin 2) → M} {E₁ E₂ : Set (EuclideanSpace ℝ (Fin 2))} {V : Set M}
    (hE₁ : IsPLBall 2 E₁) (hE₂ : IsPLBall 2 E₂) (hE₁₂ : E₁ ⊆ interior E₂)
    (hβ : IsPLOn 2 3 β E₂) (hinj : InjOn β E₂) (hV : IsOpen V) (hβV : β '' E₂ ⊆ V) :
    ∃ (prism : (Fin 3 → ℝ) × ℝ → M) (b : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ)),
      ContinuousOn prism (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ∧
        InjOn prism (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ∧
          prism '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ⊆ V ∧
            (∀ x ∈ E₁, prism '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ∈ 𝓝 (β x)) ∧
              prism '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)}) =
                β '' E₂ ∩ prism '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ∧
                MapsTo b E₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) ∧ IsPiecewiseAffineOn b E₁ ∧
                  (∀ x ∈ E₁, prism (b x, 0) = β x) ∧
                    ∀ (G : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ) × ℝ)
                      (S : Set (EuclideanSpace ℝ (Fin 2))), IsPiecewiseAffineOn G S →
                        MapsTo G S (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) →
                          IsPLOn 2 3 (prism ∘ G) S := by
  classical
  obtain ⟨x₀, hx₀⟩ := hE₂.nonempty
  have _ : Nonempty M := ⟨β x₀⟩
  have hβcont : ContinuousOn β E₂ := fun x hx => (hβ x hx).continuousWithinAt
  have hcomp : IsCompact (β '' E₂) := hE₂.isPolyhedron.isCompact.image_of_continuousOn hβcont
  obtain ⟨P, -, ⟨Tp, hTp⟩, hCP, hPV⟩ :=
    exists_isPolyhedralManifoldWithBoundary_neighborhood (m := 2) hcomp hV hβV
  set T := Tp.piece with hTdef
  have _ : Finite T.complex.faces := T.finite_faces.to_subtype
  have hβP : ∀ x ∈ E₂, β x ∈ P := fun x hx => interior_subset (hCP ⟨x, hx, rfl⟩)
  set β' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin Tp.ambientDim) :=
    Function.invFunOn T.map T.complex.space ∘ β with hβ'def
  have hβ'pa : IsPiecewiseAffineOn β' E₂ := by
    have h := T.isPiecewiseAffineOn_invFunOn_comp hβ
    rwa [inter_eq_left.mpr (show E₂ ⊆ β ⁻¹' P from fun x hx => hβP x hx)] at h
  have hβ'K : ∀ x ∈ E₂, β' x ∈ T.complex.space := fun x hx =>
    T.bijOn.surjOn.mapsTo_invFunOn (hβP x hx)
  have hβ'map : ∀ x ∈ E₂, T.map (β' x) = β x := fun x hx =>
    T.bijOn.invOn_invFunOn.2 (hβP x hx)
  have hβ'inj : InjOn β' E₂ := by
    intro x hx y hy hxy
    apply hinj hx hy
    rw [← hβ'map x hx, ← hβ'map y hy, hxy]
  have hβ'pl : IsPLHomeomorphOn β' E₂ (β' '' E₂) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hE₂.isPolyhedron hβ'pa hβ'inj.bijOn_image
  have hE₁E₂ : E₁ ⊆ E₂ := hE₁₂.trans interior_subset
  obtain ⟨ψ₁, hψ₁⟩ := id hE₁
  obtain ⟨ψ₂, hψ₂⟩ := id hE₂
  have hΔ : IsPLBall 2 (β' '' E₁) :=
    ⟨β' ∘ ψ₁, hψ₁.trans (hβ'pl.restrict hE₁.isPolyhedron hE₁E₂)⟩
  have hr₂ : IsPLHomeomorphOn (β' ∘ ψ₂) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (β' '' E₂) := hψ₂.trans hβ'pl
  have hΔint : β' '' E₁ ⊆ (β' ∘ ψ₂) '' Analysis.Convex.openSimplex (stdVertices 1) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hψ₂.bijOn.surjOn (hE₁E₂ hx)
    refine ⟨y, ?_, rfl⟩
    by_contra hyopen
    have hyb : y ∈ stdSimplexBoundary 2 := by
      refine ⟨hy, ?_⟩
      by_contra hne
      push Not at hne
      exact hyopen ((mem_openSimplex_stdVertices_iff 1).mpr
        ⟨fun i => lt_of_le_of_ne (hy.1 i) (hne i).symm, hy.2⟩)
    have hfr : ψ₂ y ∈ frontier E₂ := by
      rw [← hψ₂.image_stdSimplexBoundary]
      exact ⟨y, hyb, rfl⟩
    exact hfr.2 (hE₁₂ hx)
  have hΔD₂ : β' '' E₁ ⊆ β' '' E₂ := image_mono hE₁E₂
  have hΔK : β' '' E₁ ⊆ T.complex.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact hβ'K x (hE₁E₂ hx)
  have hD₂K : β' '' E₂ ⊆ T.complex.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact hβ'K x hx
  let _ : DecidableEq (EuclideanSpace ℝ (Fin Tp.ambientDim)) := Classical.decEq _
  let _ : Finite (boundaryComplex 3 T.complex).faces :=
    (boundaryComplex_faces_finite 3 T.complex).to_subtype
  have hbdclosed : IsClosed (boundaryComplex 3 T.complex).space :=
    (isPolyhedron_space (boundaryComplex 3 T.complex)).isClosed
  have hΔbd : β' '' E₂ ⊆ ((boundaryComplex 3 T.complex).space)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxbd
    have hint : T.map (β' x) ∈ interior P := by
      rw [hβ'map x hx]
      exact hCP ⟨x, hx, rfl⟩
    exact (T.mem_interior_iff_not_mem_boundaryComplex_space (n := 2) hTp (hβ'K x hx)).mp hint
      hxbd
  have hU : T.complex.space \ (boundaryComplex 3 T.complex).space ∈
      𝓝ˢ[T.complex.space] (β' '' E₁) :=
    mem_nhdsSetWithin.mpr ⟨_, hbdclosed.isOpen_compl, hΔD₂.trans hΔbd,
      fun z hz => ⟨hz.2, hz.1⟩⟩
  have hUdis : Disjoint (T.complex.space \ (boundaryComplex 3 T.complex).space)
      (boundaryComplex 3 T.complex).space := disjoint_sdiff_left
  obtain ⟨R, A, -, -, -, -, -, -, -, g, ρ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, hΔN, hNK, -, hnhds, -, -, hg, -, -, -, -, -, -, -, -, -, hρ, hρmid, -, -⟩ :=
    hTp.exists_isSubdivision_disk_pair_with_centered_prism hΔ hΔ hr₂ hΔint subset_rfl hΔD₂
      (inter_eq_left.mpr hΔD₂) hΔK hD₂K hU hUdis
  set N := (PiecewiseLinear.derivedNeighborhood R A).space with hNdef
  have hρN : ∀ p ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1, ρ p ∈ T.complex.space :=
    fun p hp => hNK (hρ.bijOn.mapsTo hp)
  have hgN : ∀ x ∈ E₁, β' x ∈ β' '' E₂ ∩ N := fun x hx =>
    ⟨⟨x, hE₁E₂ hx, rfl⟩, hΔN ⟨x, hx, rfl⟩⟩
  have himage : (T.map ∘ ρ) '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) = T.map '' N := by
    rw [image_comp, hρ.image_eq]
  refine ⟨T.map ∘ ρ, Function.invFunOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) ∘ β', ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact T.continuousOn.comp hρ.isPiecewiseAffineOn.continuousOn hρN
  · intro p hp q hq hpq
    exact hρ.bijOn.injOn hp hq (T.bijOn.injOn (hρN p hp) (hρN q hq) hpq)
  · rw [himage]
    rintro _ ⟨y, hy, rfl⟩
    exact hPV (T.bijOn.mapsTo (hNK hy))
  · intro x hx
    rw [himage]
    have hP : P ∈ 𝓝 (T.map (β' x)) := by
      rw [hβ'map x (hE₁E₂ hx)]
      exact mem_interior_iff_mem_nhds.mp (hCP ⟨x, hE₁E₂ hx, rfl⟩)
    have h := T.image_mem_nhds_of_mem_nhds (hβ'K x (hE₁E₂ hx)) hP (hnhds _ ⟨x, hx, rfl⟩)
    rwa [hβ'map x (hE₁E₂ hx)] at h
  · have hcenter : ρ '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)}) = g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
      ext y
      constructor
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have ht0 : t = 0 := ht
        rw [ht0]
        exact ⟨x, hx, (hρmid x hx).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(x, 0), ⟨hx, rfl⟩, hρmid x hx⟩
    have hD₂img : T.map '' (β' '' E₂) = β '' E₂ := by
      rw [image_image]
      exact image_congr fun x hx => hβ'map x hx
    rw [himage, image_comp, hcenter, hg.image_eq,
      T.bijOn.injOn.image_inter hD₂K hNK, hD₂img]
  · intro x hx
    exact hg.bijOn.surjOn.mapsTo_invFunOn (hgN x hx)
  · have h := hg.symm.isPiecewiseAffineOn.comp hβ'pa
    have hsub : E₁ ⊆ E₂ ∩ β' ⁻¹' (β' '' E₂ ∩ N) := fun x hx => ⟨hE₁E₂ hx, hgN x hx⟩
    exact h.mono_of_isPolyhedron hE₁.isPolyhedron hsub
  · intro x hx
    change T.map (ρ (Function.invFunOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (β' x), 0)) = β x
    rw [hρmid _ (hg.bijOn.surjOn.mapsTo_invFunOn (hgN x hx)),
      hg.bijOn.invOn_invFunOn.2 (hgN x hx), hβ'map x (hE₁E₂ hx)]
  · intro G S hG hGS
    have hpa : IsPiecewiseAffineOn (ρ ∘ G) S := by
      have h := hρ.isPiecewiseAffineOn.comp hG
      rwa [inter_eq_left.mpr
        (show S ⊆ G ⁻¹' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) from hGS)] at h
    exact T.isPLOn_comp hpa fun x hx => hρN (G x) (hGS hx)

end DifferentialGeometry.Topology.PiecewiseLinear

end AdaptedCapPrism

section AdaptedCapSource

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLBall_union_image_outerCollar {E C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} (hE : IsPLBall 2 E)
    (hρ : IsPLHomeomorphOn ρ (frontier E ×ˢ Icc (-1 : ℝ) 1) C)
    (hρ0 : ∀ x ∈ frontier E, ρ (x, 0) = x)
    (hout : ρ '' (frontier E ×ˢ Icc (-1 : ℝ) 0) ∩ E = frontier E) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) :
    IsPLBall 2 (E ∪ ρ '' (frontier E ×ˢ Icc (-s) 0)) ∧
      frontier (E ∪ ρ '' (frontier E ×ˢ Icc (-s) 0)) = ρ '' (frontier E ×ˢ {-s}) ∧
        E ⊆ interior (E ∪ ρ '' (frontier E ×ˢ Icc (-s) 0)) := by
  obtain ⟨r, hr⟩ := id hE
  have hrb : r '' stdSimplexBoundary 2 = frontier E := hr.image_stdSimplexBoundary
  have hTpoly : IsPolyhedron (frontier E) := hE.isPLSphere_frontier.isPolyhedron
  have hsub : frontier E ×ˢ Icc (-s) 0 ⊆ frontier E ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono Subset.rfl (Icc_subset_Icc (by linarith) (by norm_num))
  have hρs : IsPLHomeomorphOn ρ (frontier E ×ˢ Icc (-s) 0)
      (ρ '' (frontier E ×ˢ Icc (-s) 0)) :=
    hρ.restrict (hTpoly.prod isHPolytope_Icc.isPolyhedron) hsub
  have hneg : IsPLHomeomorphOn (fun u : ℝ => -u) (Icc 0 s) (Icc (-s) 0) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope
        (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap isHPolytope_Icc)
    refine ⟨?_, fun _ _ _ _ h => neg_injective h, ?_⟩
    · intro u hu
      change -s ≤ -u ∧ -u ≤ 0
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · intro u hu
      exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, neg_neg u⟩
  have hρ' : IsPLHomeomorphOn (ρ ∘ Prod.map id fun u : ℝ => -u)
      ((r '' stdSimplexBoundary 2) ×ˢ Icc 0 s) (ρ '' (frontier E ×ˢ Icc (-s) 0)) := by
    rw [hrb]
    exact (hTpoly.isPLHomeomorphOn_id.prodMap hneg).trans hρs
  have hfix : ∀ x ∈ r '' stdSimplexBoundary 2,
      (ρ ∘ Prod.map id fun u : ℝ => -u) (x, 0) = x := by
    rw [hrb]
    intro x hx
    change ρ (x, -0) = x
    rw [neg_zero]
    exact hρ0 x hx
  have hmeet : ρ '' (frontier E ×ˢ Icc (-s) 0) ∩ E = r '' stdSimplexBoundary 2 := by
    rw [hrb]
    apply Subset.antisymm
    · exact (inter_subset_inter_left _ (image_mono (prod_mono Subset.rfl
        (Icc_subset_Icc (by linarith) le_rfl)))).trans hout.subset
    · intro x hx
      exact ⟨⟨(x, 0), ⟨hx, by linarith, le_rfl⟩, hρ0 x hx⟩,
        hE.isPolyhedron.isCompact.isClosed.frontier_subset hx⟩
  obtain ⟨q, hq, hqb, hdisj⟩ := hr.exists_isPLHomeomorphOn_union_collar hs hρ' hfix hmeet
  have himg : (ρ ∘ Prod.map id fun u : ℝ => -u) '' ((r '' stdSimplexBoundary 2) ×ˢ {s}) =
      ρ '' (frontier E ×ˢ {-s}) := by
    rw [hrb]
    ext y
    constructor
    · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      have hu' : u = s := hu
      exact ⟨(x, -u), ⟨hx, show -u = -s by rw [hu']⟩, rfl⟩
    · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      have hu' : u = -s := hu
      refine ⟨(x, -u), ⟨hx, show -u = s by rw [hu', neg_neg]⟩, ?_⟩
      change ρ (x, - -u) = ρ (x, u)
      rw [neg_neg]
  have hqf : q '' stdSimplexBoundary 2 = frontier (E ∪ ρ '' (frontier E ×ˢ Icc (-s) 0)) :=
    hq.image_stdSimplexBoundary
  have hfront : frontier (E ∪ ρ '' (frontier E ×ˢ Icc (-s) 0)) = ρ '' (frontier E ×ˢ {-s}) := by
    rw [← hqf, hqb, himg]
  refine ⟨⟨q, hq⟩, hfront, fun x hx => ?_⟩
  have hxU : x ∈ E ∪ ρ '' (frontier E ×ˢ Icc (-s) 0) := Or.inl hx
  refine (mem_interior_iff_notMem_frontier hxU).mpr fun hxf => ?_
  rw [← hqf] at hxf
  exact Set.disjoint_left.mp hdisj hx hxf

end DifferentialGeometry.Topology.PiecewiseLinear

end AdaptedCapSource

section BoundaryCaseFromReading

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem PLCrossSeamReading.exists_boundary_cover
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {chart : (ℝ × ℝ) × ℝ → M} {G : SingularTwoCell M}
    (R : PLCrossSeamReading chart G) (ec : loopCircle ≃ₜ frontier G.domain) :
    ∃ Ω₁ Ω₂ : Set loopCircle,
      IsClosed Ω₁ ∧ IsClosed Ω₂ ∧ Ω₁ ∪ Ω₂ = univ ∧
        ContinuousOn (fun θ => R.coord ↑(ec θ)) Ω₁ ∧
          (∀ θ ∈ Ω₁, ⇑G ↑(ec θ) ∈ chart '' spliceCylinder) ∧
            (∀ θ, ⇑G ↑(ec θ) ∈ chart '' spliceCylinder → θ ∈ Ω₁) ∧
              (∀ θ ∈ Ω₁ ∩ Ω₂, (R.coord ↑(ec θ)).2.1 ∈ spliceSquareBoundary) := by
  let e : loopCircle → EuclideanSpace ℝ (Fin 2) :=
    fun θ => ((ec θ : frontier G.domain) : EuclideanSpace ℝ (Fin 2))
  let Ω₁ : Set loopCircle := e ⁻¹' R.tubeSource
  let Ω₂ : Set loopCircle := closure Ω₁ᶜ
  have he : Continuous e := continuous_subtype_val.comp ec.continuous
  have hΩ₁ : IsClosed Ω₁ := R.isPolyhedron_source.isClosed.preimage he
  have hΩ₂ : IsClosed Ω₂ := isClosed_closure
  have hcover : Ω₁ ∪ Ω₂ = univ := by
    apply eq_univ_of_forall
    intro θ
    by_cases hθ : θ ∈ Ω₁
    · exact Or.inl hθ
    · exact Or.inr (subset_closure hθ)
  have hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(ec θ) ∈ chart '' spliceCylinder := by
    intro θ hθ
    have hx : e θ ∈ R.tubeSource := hθ
    rw [R.tubeSource_eq] at hx
    exact hx.2
  have hΩ₁max : ∀ θ, ⇑G ↑(ec θ) ∈ chart '' spliceCylinder → θ ∈ Ω₁ := by
    intro θ hθ
    have hdom : e θ ∈ G.domain := G.frontier_subset_domain (ec θ).property
    have hx : e θ ∈ R.tubeSource := by
      rw [R.tubeSource_eq]
      exact ⟨hdom, hθ⟩
    exact hx
  have hpos : ContinuousOn R.coord R.sourcePos := by
    have h₂ : ContinuousOn (fun x => (R.coord x).2) R.sourcePos :=
      R.isPLHomeomorphOn_pos.isPiecewiseAffineOn.continuousOn
    have hpair : ContinuousOn (fun x => (true, (R.coord x).2)) R.sourcePos :=
      continuousOn_const.prodMk h₂
    exact hpair.congr fun x hx => Prod.ext (R.coord_fst_pos x hx) rfl
  have hneg : ContinuousOn R.coord R.sourceNeg := by
    have h₂ : ContinuousOn (fun x => (R.coord x).2) R.sourceNeg :=
      R.isPLHomeomorphOn_neg.isPiecewiseAffineOn.continuousOn
    have hpair : ContinuousOn (fun x => (false, (R.coord x).2)) R.sourceNeg :=
      continuousOn_const.prodMk h₂
    exact hpair.congr fun x hx => Prod.ext (R.coord_fst_neg x hx) rfl
  have hcoord : ContinuousOn R.coord R.tubeSource := by
    exact hpos.union_of_isClosed hneg R.isPolyhedron_sourcePos.isClosed
      R.isPolyhedron_sourceNeg.isClosed
  have hcocont : ContinuousOn (fun θ => R.coord ↑(ec θ)) Ω₁ := by
    have hmap : MapsTo e Ω₁ R.tubeSource := fun θ hθ => hθ
    simpa [Function.comp_def] using hcoord.comp he.continuousOn hmap
  have hface : closure (G.domain \ R.tubeSource) ⊆ R.face := by
    apply closure_minimal
    · intro x hx
      have hxdom : x ∈ R.tubeSource ∪ R.face := by
        rw [R.tubeSource_union_face]
        exact hx.1
      rcases hxdom with hxtube | hxface
      · exact (hx.2 hxtube).elim
      · exact hxface
    · exact R.isPolyhedron_face.isClosed
  have hfrontier : ∀ θ ∈ Ω₂, e θ ∈ closure (frontier G.domain \ R.tubeSource) := by
    intro θ hθ
    rw [mem_closure_iff] at hθ
    rw [mem_closure_iff]
    intro o ho hxo
    have hopen : IsOpen (e ⁻¹' o) := ho.preimage he
    have hθo : θ ∈ e ⁻¹' o := hxo
    obtain ⟨θ', hθ'o, hθ'not⟩ := hθ (e ⁻¹' o) hopen hθo
    refine ⟨e θ', hθ'o, ?_⟩
    exact ⟨(ec θ').property, hθ'not⟩
  have hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (R.coord ↑(ec θ)).2.1 ∈ spliceSquareBoundary := by
    intro θ hθ
    have hxtube : e θ ∈ R.tubeSource := hθ.1
    have hsub : frontier G.domain \ R.tubeSource ⊆ G.domain \ R.tubeSource := by
      intro x hx
      exact ⟨G.frontier_subset_domain hx.1, hx.2⟩
    have hxf : e θ ∈ closure (G.domain \ R.tubeSource) :=
      closure_mono hsub (hfrontier θ hθ.2)
    have hxface : e θ ∈ R.face := hface hxf
    have hwall := R.overlap_lateral (e θ) ⟨hxtube, hxface⟩
    exact hwall.1
  exact ⟨Ω₁, Ω₂, hΩ₁, hΩ₂, hcover, hcocont, hΩ₁tube, hΩ₁max, hlateral⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryCaseFromReading

section BranchDoublePointSeparation

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem doublePointSet_inter_eq_empty_of_eq_sdiff {X Y : Type*} {f g : X → Y} {Pd : Set X}
    {S T : Set Y} (hdouble : doublePointSet g Pd = doublePointSet f Pd \ S)
    (hclean : doublePointSet f Pd ∩ T ⊆ S) : doublePointSet g Pd ∩ T = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro y ⟨hy, hyT⟩
  rw [hdouble] at hy
  exact hy.2 (hclean ⟨hy.1, hyT⟩)

theorem disjoint_doublePointSet_of_eq_sdiff {X Y : Type*} {f g : X → Y} {Pd : Set X}
    {S T C : Set Y} (hdouble : doublePointSet g Pd = doublePointSet f Pd \ S)
    (hclean : doublePointSet f Pd ∩ T ⊆ S) (hCT : C ⊆ T) :
    Disjoint (doublePointSet g Pd) C := by
  rw [Set.disjoint_right]
  intro y hyC hy
  have hmem : y ∈ doublePointSet g Pd ∩ T := ⟨hy, hCT hyC⟩
  rw [doublePointSet_inter_eq_empty_of_eq_sdiff hdouble hclean] at hmem
  exact hmem

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
  {D : SingularTwoCell M} {BdM B : Set M}

open Classical in
omit [T2Space M] [HasGroupoid M (plGroupoid 3)] in
theorem NormalSingularCellData.disjoint_doublePointSet_separated_of_subset_nbhd
    (hD : NormalSingularCellData D BdM B) (cb : hD.singularSet.Branch)
    {W C : Set M} {P : Set (EuclideanSpace ℝ (Fin 2))} {h : M → M}
    (hclean : doublePointSet D D.domain ∩ W ⊆ hD.singularSet.branchCarrier cb)
    (hgdouble : doublePointSet (P.piecewise (h ∘ D) D) D.domain =
      doublePointSet D D.domain \ hD.singularSet.branchCarrier cb)
    (hCW : C ⊆ W) :
    Disjoint (doublePointSet (P.piecewise (h ∘ D) D) D.domain) C :=
  disjoint_doublePointSet_of_eq_sdiff hgdouble hclean hCW

end DifferentialGeometry.Topology.PiecewiseLinear

end BranchDoublePointSeparation

section ClosedBranchTubeSurfaceArcs

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_subdivision_branchSurface_arcs
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {D : SingularTwoCell L.space} {BdM B : Set L.space}
      (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch},
      ¬hD.singularSet.IsBoundaryBranch c →
      ∀ R₀ : Geometry.SimplicialComplex ℝ E, Finite R₀.faces → IsSubdivision R₀ L →
        ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R R₀ ∧ R.faces.Finite ∧
          (PiecewiseLinear.restrict R (Subtype.val '' hD.singularSet.branchCarrier c)).space =
            Subtype.val '' hD.singularSet.branchCarrier c ∧
          let Γ := PiecewiseLinear.restrict R (Subtype.val '' hD.singularSet.branchCarrier c)
          ∀ s ∈ Γ.faces, ∀ y₀ y₁ : E,
            Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y₀, y₁} →
            ∃ (P : Fin 4 → Set E) (γ : Fin 4 → ℝ → E),
              (∀ i, IsPLBall 2 (P i) ∧ (PiecewiseLinear.restrict R (P i)).space = P i ∧
                IsPLHomeomorphOn (γ i) (Icc 0 1)
                  ((derivedNeighborhoodCellBase R s).space ∩ P i) ∧
                γ i 0 = y₀ ∧ γ i 1 = y₁ ∧
                ∀ t ∈ Γ.faces, (s ⊆ t ∨ t ⊆ s) →
                  t ∈ (boundaryComplex 2 (PiecewiseLinear.restrict R (P i))).faces) ∧
              (∀ i j, i ≠ j →
                ((derivedNeighborhoodCellBase R s).space ∩ P i) ∩
                  ((derivedNeighborhoodCellBase R s).space ∩ P j) = {y₀, y₁}) ∧
              ∀ i : Fin 4,
                ∀ U ⊆ (derivedNeighborhoodCellBase R s).space \
                  (((derivedNeighborhoodCellBase R s).space ∩ P i) ∪
                    ((derivedNeighborhoodCellBase R s).space ∩ P (i + 2))),
                  IsPreconnected U →
                  (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 1))).Nonempty →
                  (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 3))).Nonempty → False := by
  let _ := combinatorialChartedSpace L hL
  intro D BdM B hD c hc R₀ hR₀fin hR₀L
  obtain ⟨t, R, ψ, V, Ω, W, P, q, hRR₀, hRfin, hΓR, hcharts, hcells⟩ :=
    exists_subdivision_branchSurface_disks L hL hD hc R₀ hR₀fin hR₀L
  let _ : Finite R.faces := hRfin.to_subtype
  have hRL : R.space = L.space := (hRR₀.trans hR₀L).space_eq
  let Γ := PiecewiseLinear.restrict R (Subtype.val '' hD.singularSet.branchCarrier c)
  have hΓsp : Γ.space = Subtype.val '' hD.singularSet.branchCarrier c := hΓR
  have hΓfaces : Γ.faces ⊆ R.faces := restrict_faces_subset R _
  refine ⟨R, hRR₀, hRfin, hΓR, ?_⟩
  dsimp only
  intro s hs y₀ y₁ hpoles
  obtain ⟨j, hstar, hcell⟩ := hcells s hs
  obtain ⟨-, -, -, hWΩ, hψ, -, hΓchart, hdata⟩ := hcharts j
  have hψR : IsPLHomeomorphOn (ψ j) (V j) (R.space ∩ Ω j) := hRL.symm ▸ hψ
  have hΓχ : ∀ p ∈ V j, ψ j p ∈ Γ.space ↔ p.1 = 0 := by
    rw [hΓsp]
    exact hΓchart
  have hread : ∀ x ∈ R.space ∩ W j, ∀ i,
      x ∈ P j i ↔ Function.invFunOn (ψ j) (V j) x ∈ crossHalfPlane i := by
    intro x hx i
    rw [hRL] at hx
    exact ((hdata i).2.2.2 x hx).1
  have hbd : ∀ x ∈ R.space ∩ W j, ∀ i,
      x ∈ q j i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space := by
    intro x hx i
    rw [hRL] at hx
    rw [hΓsp]
    exact ((hdata i).2.2.2 x hx).2
  obtain ⟨γ, hγ, hγ0, hγ1, hTT, hsep⟩ := exists_fourArcTrace_of_crossHalfPlane_disks R Γ
    hΓfaces hs hψR hWΩ hΓχ (fun i => (hdata i).1) (fun i => (hdata i).2.2.1)
    hread hbd hcell hpoles
  refine ⟨P j, γ, fun i => ?_, hTT, hsep⟩
  refine ⟨⟨q j i, (hdata i).1⟩, (hdata i).2.2.1, hγ i, hγ0 i, hγ1 i,
    fun u hu hcomp => ?_⟩
  let A := PiecewiseLinear.restrict R (P j i)
  let _ : Finite A.faces := (restrict_faces_finite R _).to_subtype
  have hAsp : A.space = P j i := (hdata i).2.2.1
  have hAbd := (hdata i).1.image_stdSimplexBoundary_eq_boundaryComplex A hAsp
  have hcommon : ∃ v, v ∈ s ∧ v ∈ u := by
    rcases hcomp with h | h
    · obtain ⟨v, hv⟩ := Γ.nonempty_of_mem_faces hs
      exact ⟨v, hv, h hv⟩
    · obtain ⟨v, hv⟩ := Γ.nonempty_of_mem_faces hu
      exact ⟨v, h hv, hv⟩
  obtain ⟨v, hvs, hvu⟩ := hcommon
  have hcentroidHull : u.centroid ℝ id ∈ convexHull ℝ (u : Set E) :=
    u.centroid_mem_convexHull (Γ.nonempty_of_mem_faces hu)
  have hcentroidW : u.centroid ℝ id ∈ W j :=
    hstar (mem_iUnion₂.mpr ⟨v, hvs, mem_iUnion₂.mpr
      ⟨u, ⟨hΓfaces hu, subset_convexHull ℝ _ hvu⟩, hcentroidHull⟩⟩)
  apply mem_faces_of_mem_openSimplex_of_mem_space
    ((boundaryComplex_faces_subset 2 A).trans (restrict_faces_subset R _)) (hΓfaces hu)
    (centroid_mem_openSimplex_of_mem_faces R u (hΓfaces hu))
  rw [← hAbd]
  exact (hbd _ ⟨R.convexHull_subset_space (hΓfaces hu) hcentroidHull, hcentroidW⟩ i).mpr
    (Γ.convexHull_subset_space hu hcentroidHull)

end DifferentialGeometry.Topology.PiecewiseLinear

end ClosedBranchTubeSurfaceArcs

section CrossRegluedSourceQuarterTurn

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem rotate_mem_cylinder {p : (ℝ × ℝ) × ℝ} (hp : p ∈ spliceCylinder) :
    ((-p.1.2, p.1.1), p.2) ∈ spliceCylinder := by
  have h := mem_spliceSquare.mp hp.1
  exact ⟨mem_spliceSquare.mpr ⟨⟨by linarith [h.2.2], by linarith [h.2.1]⟩, h.1⟩, hp.2⟩

private theorem unrotate_mem_cylinder {p : (ℝ × ℝ) × ℝ} (hp : p ∈ spliceCylinder) :
    ((p.1.2, -p.1.1), p.2) ∈ spliceCylinder := by
  have h := mem_spliceSquare.mp hp.1
  exact ⟨mem_spliceSquare.mpr ⟨h.2, by linarith [h.1.2], by linarith [h.1.1]⟩, hp.2⟩

theorem PLCrossSeamReading.not_nonempty_quarter_turn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {chart : (ℝ × ℝ) × ℝ → M}
    {G : SingularTwoCell M} (R : PLCrossSeamReading chart G)
    (hchart : InjOn chart spliceCylinder) :
    ¬ Nonempty (PLCrossSeamReading
      (fun p : (ℝ × ℝ) × ℝ => chart ((-p.1.2, p.1.1), p.2)) G) := by
  rintro ⟨Q⟩
  have hconn : IsPreconnected R.sourcePos := by
    rw [← R.isPLHomeomorphOn_pos.symm.image_eq]
    exact isPLBall_bentSheetPos.isConnected.isPreconnected.image _
      R.isPLHomeomorphOn_pos.symm.isPiecewiseAffineOn.continuousOn
  have hcover : R.sourcePos ⊆ Q.sourcePos ∪ Q.sourceNeg := by
    intro x hx
    have hcx := R.isPLHomeomorphOn_pos.bijOn.mapsTo hx
    have hcy : (R.coord x).2 ∈ spliceCylinder :=
      ⟨bentArcPos_subset_spliceSquare hcx.1, hcx.2⟩
    rw [Q.source_eq]
    refine ⟨R.source_subset_domain (Or.inl hx),
      (((R.coord x).2.1.2, -(R.coord x).2.1.1), (R.coord x).2.2),
      unrotate_mem_cylinder hcy, ?_⟩
    simpa [Function.comp_def, crossSeamInclude] using (R.reglued_eq (Or.inl hx)).symm
  obtain ⟨x, hx, hcx⟩ := R.isPLHomeomorphOn_pos.bijOn.surjOn
    (show ((1, 0), (0 : ℝ)) ∈ bentSheetPos by
      simp only [bentSheetPos, mem_prod, mem_bentArcPos]; norm_num)
  obtain ⟨y, hy, hcy⟩ := R.isPLHomeomorphOn_pos.bijOn.surjOn
    (show ((0, -1), (0 : ℝ)) ∈ bentSheetPos by
      simp only [bentSheetPos, mem_prod, mem_bentArcPos]; norm_num)
  have hxpos : x ∈ Q.sourcePos := by
    rcases hcover hx with hxq | hxq
    · exact hxq
    · have hq := Q.isPLHomeomorphOn_neg.bijOn.mapsTo hxq
      have hqc : (Q.coord x).2 ∈ spliceCylinder :=
        ⟨bentArcNeg_subset_spliceSquare hq.1, hq.2⟩
      have heq := hchart (show ((1, 0), (0 : ℝ)) ∈ spliceCylinder by
          norm_num [spliceCylinder, spliceSquare]) (rotate_mem_cylinder hqc)
        (by simpa only [Function.comp_apply, crossSeamInclude, hcx] using
          ((R.reglued_eq (Or.inl hx)).symm.trans (Q.reglued_eq (Or.inr hxq))))
      have h1 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) heq
      have h2 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) heq
      rcases mem_bentArcNeg.mp hq.1 with hq | hq <;> dsimp at h1 h2 <;> linarith
  have hyneg : y ∈ Q.sourceNeg := by
    rcases hcover hy with hyq | hyq
    · have hq := Q.isPLHomeomorphOn_pos.bijOn.mapsTo hyq
      have hqc : (Q.coord y).2 ∈ spliceCylinder :=
        ⟨bentArcPos_subset_spliceSquare hq.1, hq.2⟩
      have heq := hchart (show ((0, -1), (0 : ℝ)) ∈ spliceCylinder by
          norm_num [spliceCylinder, spliceSquare]) (rotate_mem_cylinder hqc)
        (by simpa only [Function.comp_apply, crossSeamInclude, hcy] using
          ((R.reglued_eq (Or.inl hy)).symm.trans (Q.reglued_eq (Or.inl hyq))))
      have h1 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) heq
      have h2 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) heq
      rcases mem_bentArcPos.mp hq.1 with hq | hq <;> dsimp at h1 h2 <;> linarith
    · exact hyq
  obtain ⟨z, -, hzpos, hzneg⟩ := isPreconnected_closed_iff.mp hconn
    Q.sourcePos Q.sourceNeg Q.isPolyhedron_sourcePos.isClosed Q.isPolyhedron_sourceNeg.isClosed
    hcover ⟨x, hx, hxpos⟩ ⟨y, hy, hyneg⟩
  exact Set.disjoint_left.mp Q.disjoint_source hzpos hzneg

end DifferentialGeometry.Topology.PiecewiseLinear

end CrossRegluedSourceQuarterTurn

section GeneralPositionInDoubleBufferedMap

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem assemble_buffered_map_fibre_and_boundary
    {X Y : Type*}
    {S A : Set X} {H C Ostar V : Set Y} {Bd : Set X} {f g : X → Y}
    (hEqOn : EqOn g f A)
    (hEqStar : ∀ z ∈ Ostar, g ⁻¹' {z} = f ⁻¹' {z})
    (hEqOff : ∀ z ∉ V, g ⁻¹' {z} = f ⁻¹' {z})
    (hFproper : S ∩ f ⁻¹' H = Bd)
    (hHiff : ∀ x ∈ S, g x ∈ H ↔ f x ∈ H)
    (hfront : Bd ⊆ A)
    (hC : C ⊆ Ostar) :
    S ∩ g ⁻¹' H = Bd ∧ EqOn g f Bd ∧
      (∀ z ∈ C, g ⁻¹' {z} = f ⁻¹' {z}) ∧
        ∀ z ∈ Ostar ∪ Vᶜ, g ⁻¹' {z} = f ⁻¹' {z} := by
  have hproperG : S ∩ g ⁻¹' H = Bd := by
    have hset : S ∩ g ⁻¹' H = S ∩ f ⁻¹' H := by
      ext x
      constructor
      · rintro ⟨hx, hgx⟩
        exact ⟨hx, (hHiff x hx).mp hgx⟩
      · rintro ⟨hx, hfx⟩
        exact ⟨hx, (hHiff x hx).mpr hfx⟩
    rw [hset, hFproper]
  have hboundary : EqOn g f Bd := by
    intro x hx
    exact hEqOn (hfront hx)
  have hEqC : ∀ z ∈ C, g ⁻¹' {z} = f ⁻¹' {z} := by
    intro z hz
    exact hEqStar z (hC hz)
  have hEqUnion : ∀ z ∈ Ostar ∪ Vᶜ, g ⁻¹' {z} = f ⁻¹' {z} := by
    intro z hz
    rcases hz with hzO | hzV
    · exact hEqStar z hzO
    · exact hEqOff z hzV
  exact ⟨hproperG, hboundary, hEqC, hEqUnion⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end GeneralPositionInDoubleBufferedMap

section NormalCellProperness

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

namespace NormalSingularCellData

universe u

variable {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {D : SingularTwoCell X} {BdM B : Set X}

theorem preimage_boundary_eq_frontier (hD : NormalSingularCellData D BdM B) :
    D.domain ∩ D ⁻¹' BdM = frontier D.domain := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxb⟩
    have hrange : D x ∈ Set.range D.boundary := by
      rw [← hD.image_inter_boundary]
      exact ⟨⟨x, hx, rfl⟩, hxb⟩
    obtain ⟨z, hz⟩ := hrange
    have hzx : D (z : EuclideanSpace ℝ (Fin 2)) = D x := by simpa using hz
    by_cases hxz : x = (z : EuclideanSpace ℝ (Fin 2))
    · rw [hxz]
      exact z.2
    · have hdouble : D x ∈ doublePointSet D D.domain :=
        ⟨x, hx, (z : EuclideanSpace ℝ (Fin 2)),
          D.frontier_subset_domain z.2, hxz, rfl, hzx⟩
      obtain ⟨e, -, hye, N, hcross⟩ :=
        hD.exists_boundary_crossing_chart ⟨hdouble, hxb⟩
      exact hD.fiber_subset_frontier_of_boundary_crossing hye hcross ⟨hx, rfl⟩
  · intro z hz
    have hrange : D z ∈ Set.range D.boundary := ⟨⟨z, hz⟩, rfl⟩
    rw [← hD.image_inter_boundary] at hrange
    exact ⟨D.frontier_subset_domain hz, hrange.2⟩

theorem image_interior_subset_or_subset (hD : NormalSingularCellData D BdM B)
    {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hcover : BdMᶜ = W₁ ∪ W₂) (hdisjoint : Disjoint W₁ W₂) :
    D '' interior D.domain ⊆ W₁ ∨ D '' interior D.domain ⊆ W₂ := by
  have hsub : D '' interior D.domain ⊆ W₁ ∪ W₂ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hcover, Set.mem_compl_iff]
    intro hxb
    have hfrontier : x ∈ frontier D.domain := by
      rw [← hD.preimage_boundary_eq_frontier]
      exact ⟨interior_subset hx, hxb⟩
    exact (mem_frontier_iff_notMem_interior (interior_subset hx)).mp hfrontier hx
  have hconn : IsPreconnected (D '' interior D.domain) :=
    D.isPLBall_domain.isConnected_interior.isPreconnected.image D
      (D.continuousOn.mono interior_subset)
  exact hconn.subset_or_subset hW₁ hW₂ hdisjoint hsub

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear

end NormalCellProperness

section ProjectedBoundaryLoop

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem EmbeddedDisk.exists_boundaryLoop_lift {S : NormalSystem E} (D : EmbeddedDisk S) :
    ∃ β : ContinuousMap loopCircle (frontier D.domain), Function.Surjective β ∧
      ∀ θ, D.map (β θ) = (D.boundaryLoop θ : E) := by
  have hfront : frontier D.domain ⊆ D.domain :=
    D.isPLBall_domain.isPolyhedron.isClosed.frontier_subset
  let _ : CompactSpace (frontier D.domain) :=
    isCompact_iff_compactSpace.mp
      (D.isPLBall_domain.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier hfront)
  let b : frontier D.domain → E := fun x => D.map x
  have hb : Continuous b :=
    (D.isPLHomeomorphOn.isPiecewiseAffineOn.continuousOn.mono hfront).domRestrict
  have hbinj : Function.Injective b := fun x y hxy =>
    Subtype.ext (D.isPLHomeomorphOn.bijOn.injOn (hfront x.property) (hfront y.property) hxy)
  let e : (frontier D.domain) ≃ₜ range b := (hb.isClosedEmbedding hbinj).isEmbedding.toHomeomorph
  have hγ (θ : loopCircle) : (D.boundaryLoop θ : E) ∈ range b := by
    obtain ⟨x, hx, hxeq⟩ := D.boundary_range.subset ⟨θ, rfl⟩
    exact ⟨⟨x, hx⟩, hxeq⟩
  let γ : ContinuousMap loopCircle (range b) :=
    ⟨fun θ => ⟨D.boundaryLoop θ, hγ θ⟩,
      (continuous_subtype_val.comp D.boundaryLoop.continuous).subtype_mk _⟩
  let β : ContinuousMap loopCircle (frontier D.domain) :=
    (e.symm : ContinuousMap (range b) (frontier D.domain)).comp γ
  have hβ (θ : loopCircle) : D.map (β θ) = (D.boundaryLoop θ : E) :=
    congrArg Subtype.val (e.apply_symm_apply (γ θ))
  refine ⟨β, ?_, hβ⟩
  intro x
  obtain ⟨θ, hθ⟩ := D.boundary_range.superset ⟨x, x.property, rfl⟩
  refine ⟨θ, Subtype.ext ?_⟩
  exact D.isPLHomeomorphOn.bijOn.injOn (hfront (β θ).property) (hfront x.property)
    ((hβ θ).trans hθ)

variable [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem DoubleCoverDiagram.exists_projected_singular_two_cell_with_boundaryLoop_lift
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T)
    (D : EmbeddedDisk T) :
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    ∃ (G : SingularTwoCell (double 3 K).space) (γ : freeLoop S.boundaryNeighborhoodSpace)
      (q : Path S.basepoint (γ 0)) (β : ContinuousMap loopCircle (frontier G.domain)),
      G.domain = D.domain ∧ γ = R.boundaryMap.comp D.boundaryLoop ∧
      EqOn (fun x => (G x : E × E × ℝ)) (ι ∘ R.projection ∘ D.map) D.domain ∧
      MapsTo G G.domain C ∧ G.domain ∩ G ⁻¹' frontier C = frontier G.domain ∧
      IsLocallyInjective (G.domain.domRestrict G) ∧
      (∀ y, (G.domain ∩ G ⁻¹' {y}).encard ≤ 2) ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint γ q) S.normalSubgroup ∧
      Function.Surjective β ∧ ∀ θ, (G (β θ) : E × E × ℝ) = ι (γ θ : E) := by
  classical
  intro K
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  obtain ⟨G, γ, q, hdom, hγ, hGeq, hmap, hfront, hpre, -, -, havoid,
    -, hloc, hcard, -⟩ := R.exists_projected_singular_two_cell_in_double D
  obtain ⟨α, hαsurj, hα⟩ := D.exists_boundaryLoop_lift
  let e : (frontier D.domain) ≃ₜ frontier G.domain :=
    Homeomorph.setCongr (congrArg frontier hdom.symm)
  let β : ContinuousMap loopCircle (frontier G.domain) :=
    (e : ContinuousMap (frontier D.domain) (frontier G.domain)).comp α
  have hproper : G.domain ∩ G ⁻¹' frontier C = frontier G.domain := by
    rw [hfront]
    exact hpre
  refine ⟨G, γ, q, β, hdom, hγ, hGeq, hmap, hproper, hloc, hcard, havoid,
    e.surjective.comp hαsurj, ?_⟩
  intro θ
  have hx : (α θ : EuclideanSpace ℝ (Fin 2)) ∈ D.domain :=
    D.isPLBall_domain.isPolyhedron.isClosed.frontier_subset (α θ).property
  change (G (α θ) : E × E × ℝ) = ι (γ θ : E)
  refine (hGeq hx).trans ?_
  change ι (R.projection (D.map (α θ))) = ι (γ θ : E)
  rw [hα θ, hγ]
  exact congrArg ι (R.boundaryMap_eq (D.boundaryLoop θ)).symm

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

end ProjectedBoundaryLoop

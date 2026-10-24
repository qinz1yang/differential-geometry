/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.Prism
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexBallGluing
import Mathlib.LinearAlgebra.Basis.Basic
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphTopology
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
import DifferentialGeometry.Topology.PiecewiseLinear.PolytopeSection
import DifferentialGeometry.Topology.PiecewiseLinear.Product

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPolyhedron.isPLHomeomorphOn_prod_const {P : Set E} (hP : IsPolyhedron P) (a : ℝ) :
    IsPLHomeomorphOn (fun x : E => (x, a)) P (P ×ˢ {a}) := by
  let f := (AffineMap.id ℝ E).prod (AffineMap.const ℝ E a)
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((isPiecewiseAffineOn_of_affine f isOpen_univ).mono_of_isPolyhedron hP (subset_univ _))
  exact ⟨fun _ hx => ⟨hx, rfl⟩, fun _ _ _ _ heq => congrArg Prod.fst heq,
    fun y hy => ⟨y.1, hy.1, Prod.ext rfl hy.2.symm⟩⟩

theorem IsPolyhedron.isPLHomeomorphOn_fst_prod_const {P : Set E} (hP : IsPolyhedron P) (a : ℝ) :
    IsPLHomeomorphOn (Prod.fst : E × ℝ → E) (P ×ˢ {a}) P := by
  have h := hP.isPLHomeomorphOn_prod_const a
  exact h.symm.congr fun x hx => (congrArg Prod.fst (h.bijOn.invOn_invFunOn.2 hx)).symm

open Classical in
theorem prod_left_endpoint_subset_boundaryComplex [d : DecidableEq (E × ℝ)] {P : Set E} (hP :
    IsPLBall 2 P)
    {a b : ℝ} (hab : a < b) (A : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite A.faces]
    (hAP : A.space = P ×ˢ Icc a b) :
    P ×ˢ {a} ⊆ (boundaryComplex 3 A).space := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst d
  have hA : IsPLBall 3 A.space := hAP.symm ▸ isPLBall_three_prod hP (isPLBall_Icc hab)
  let B := P ×ˢ Icc (2 * a - b) a
  have hB : IsPLBall 3 B := isPLBall_three_prod hP (isPLBall_Icc (by linarith))
  have hC : IsPLBall 3 (P ×ˢ Icc (2 * a - b) b) :=
    isPLBall_three_prod hP (isPLBall_Icc (by linarith))
  obtain ⟨K, hfin, hspace⟩ := hC.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hfin.to_subtype
  have hK : IsPLBall 3 K.space := hspace.symm ▸ hC
  have hAK : A.space ⊆ K.space := by
    rw [hAP, hspace]
    rintro x ⟨hx, hxa, hxb⟩
    exact ⟨hx, by linarith, hxb⟩
  have hBK : B ⊆ K.space := by
    rw [hspace]
    rintro x ⟨hx, hxa, hxb⟩
    exact ⟨hx, hxa, by linarith⟩
  have hmeet : A.space ∩ B = P ×ˢ {a} := by
    rw [hAP]
    ext x
    simp only [B, mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx, ha, _⟩, ⟨_, _, hb⟩⟩
      exact ⟨hx, le_antisymm hb ha⟩
    · rintro ⟨hx, heq⟩
      rw [heq]
      exact ⟨⟨hx, le_rfl, hab.le⟩, hx, by linarith, le_rfl⟩
  have hI : IsPLBall 2 (A.space ∩ B) := by
    rw [hmeet]
    exact hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hi := hK.isCombinatorialManifoldWithBoundary.inter_subset_boundaryComplex_of_isPLBall
    A hA hAK hB hBK hI
  rwa [hmeet] at hi

open Classical in
theorem boundaryComplex_space_prism [d : DecidableEq (E × ℝ)]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLBall 2 K.space) {a b : ℝ} (hab : a < b)
    (A : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite A.faces]
    (hAspace : A.space = K.space ×ˢ Icc a b) :
    (boundaryComplex 3 A).space =
      K.space ×ˢ {a, b} ∪ (boundaryComplex 2 K).space ×ˢ Icc a b := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq (Fin 2 → ℝ) := Classical.decEq _
  let _ : DecidableEq ((Fin 2 → ℝ) × ℝ) := Classical.decEq _
  obtain ⟨T, hTfin, hTspace⟩ := isPLBall_coordinate_triangle.isPolyhedron.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hT : IsPLBall 2 T.space := hTspace.symm ▸ isPLBall_coordinate_triangle
  obtain ⟨t, ht⟩ := hT
  obtain ⟨k, hk⟩ := hK
  let f := k ∘ Function.invFunOn t (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hf : IsPLHomeomorphOn f T.space K.space := ht.symm.trans hk
  have hI : IsPLBall 1 (Icc a b) := isPLBall_Icc hab
  have hprod : IsPLBall 3 (T.space ×ˢ Icc a b) := isPLBall_three_prod ⟨t, ht⟩ hI
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 3 R.space := hRspace.symm ▸ hprod
  have hTman := (show IsPLBall 2 T.space from ⟨t, ht⟩).isCombinatorialManifoldWithBoundary
  have hTfront : frontier T.space = (boundaryComplex 2 T).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) T hTman
  have hRfront : frontier R.space = (boundaryComplex 3 R).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp [Module.finrank_prod])
      R hR.isCombinatorialManifoldWithBoundary
  have hboundary : (boundaryComplex 3 R).space =
      T.space ×ˢ {a, b} ∪ (boundaryComplex 2 T).space ×ˢ Icc a b := by
    rw [← hRfront, hRspace, frontier_prod_eq, (isPolyhedron_space T).isClosed.closure_eq,
      frontier_Icc hab.le, hTfront, isClosed_Icc.closure_eq]
  have hmap : IsPLHomeomorphOn (Prod.map f id) R.space A.space := by
    rw [hRspace, hAspace]
    exact hf.prodMap hI.isPolyhedron.isPLHomeomorphOn_id
  rw [boundaryComplex_space_of_isPLHomeomorphOn R A hR.isCombinatorialManifoldWithBoundary hmap,
    hboundary, image_union, prodMap_image_prod, prodMap_image_prod, image_id, image_id,
    hf.image_eq, ← boundaryComplex_space_of_isPLHomeomorphOn T K hTman hf]

private def modelPrismBase (n : ℕ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

private def modelPrismAffine (n : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun y => Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (n := n) (-∑ i, y i) y
      map_add' := by
        intro y z
        ext j
        cases j using Fin.cases with
        | zero => simp [Finset.sum_add_distrib]; ring
        | succ j => simp
      map_smul' := by
        intro c y
        ext j
        cases j using Fin.cases with
        | zero => simp [Finset.mul_sum]
        | succ j => simp }
  let c : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
    AffineMap.const ℝ (Fin n → ℝ) (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (n := n) (1 : ℝ) (0 : Fin n → ℝ))
  exact L.toAffineMap + c

private theorem modelPrismAffine_apply (n : ℕ) (y : Fin n → ℝ) :
    modelPrismAffine n y = Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (n := n) (1 - ∑ i, y i) y := by
  change Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (n := n) (-∑ i, y i) y + Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (n := n) (1 : ℝ) (0 : Fin n → ℝ) =
    Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (n := n) (1 - ∑ i, y i) y
  ext j
  cases j using Fin.cases with
  | zero => simp [sub_eq_add_neg, add_comm]
  | succ j => simp

private theorem modelPrismAffine_injective (n : ℕ) : Function.Injective (modelPrismAffine n) := by
  intro y z h
  funext i
  have := congrFun h i.succ
  simpa [modelPrismAffine_apply] using this

private theorem modelPrismAffine_image (n : ℕ) :
    modelPrismAffine n '' modelPrismBase n = Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Convexity.StdSimplex.coordinateSet, mem_ofPred_eq]
    refine ⟨fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simp [modelPrismAffine_apply, sub_nonneg.mpr hy.2]
      | succ i => simpa [modelPrismAffine_apply] using hy.1 i
    · rw [Fin.sum_univ_succ]
      simp [modelPrismAffine_apply]
  · intro hx
    rw [Convexity.StdSimplex.coordinateSet, mem_ofPred_eq] at hx
    refine ⟨fun i => x i.succ, ⟨fun i => hx.1 i.succ, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_succ] at hx
      linarith [hx.2, hx.1 0]
    · ext i
      cases i using Fin.cases with
      | zero =>
        rw [modelPrismAffine_apply]
        simp only [Fin.cons_zero]
        rw [Fin.sum_univ_succ] at hx
        linarith [hx.2]
      | succ i => simp [modelPrismAffine_apply]

private theorem isHPolytope_modelPrismBase (n : ℕ) : IsHPolytope (modelPrismBase n) := by
  have hstd : IsHPolytope (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :=
    isHPolytope_stdSimplex _
  have hpre := IsHPolytope.preimage_affineMap_of_injective hstd (modelPrismAffine n)
    (modelPrismAffine_injective n)
  rw [← modelPrismAffine_image n, Set.preimage_image_eq _ (modelPrismAffine_injective n)] at hpre
  exact hpre

private theorem affineSpan_modelPrismBase (n : ℕ) : affineSpan ℝ (modelPrismBase n) = ⊤ := by
  have h0 : (0 : Fin n → ℝ) ∈ modelPrismBase n := by
    refine ⟨fun _ => le_rfl, ?_⟩
    simp
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ) (Fin n → ℝ)]
  · rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
    let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
    have hb : Submodule.span ℝ (Set.range b) = ⊤ := b.span_eq
    rw [eq_top_iff, ← hb]
    rw [Submodule.span_le (R := ℝ)]
    rintro _ ⟨i, rfl⟩
    simp only [b, Pi.basisFun_apply]
    refine Submodule.subset_span ⟨Pi.single i 1, ?_, ?_⟩
    · refine ⟨fun j => by by_cases h : i = j <;> simp [h], ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        simp at hi
    · ext j
      simp
  · exact ⟨0, h0⟩

private theorem interior_modelPrismBase (n : ℕ) :
    (interior (modelPrismBase n)).Nonempty := by
  rw [(isHPolytope_modelPrismBase n).convex.interior_nonempty_iff_affineSpan_eq_top]
  exact affineSpan_modelPrismBase n

private theorem isHPolytope_modelPrismBase_prod_Icc (n : ℕ) {a b : ℝ} :
    IsHPolytope (modelPrismBase n ×ˢ Icc a b) :=
  DifferentialGeometry.Topology.PiecewiseLinear.IsHPolytope.prod (isHPolytope_modelPrismBase n) (isHPolytope_Icc (a := a) (b := b))

private theorem modelPrismBase_prod_Icc_frontier_sphere (n : ℕ) {a b : ℝ} (hab : a < b) :
    IsPLSphere n (frontier (modelPrismBase n ×ˢ Icc a b)) := by
  have hC := isHPolytope_modelPrismBase_prod_Icc (n := n) (a := a) (b := b)
  have hbase : (interior (modelPrismBase n)).Nonempty := interior_modelPrismBase n
  have hI : (interior (Icc a b)).Nonempty := by
    rw [interior_Icc]
    exact ⟨(a + b) / 2, by linarith, by linarith⟩
  have hinter : (interior (modelPrismBase n ×ˢ Icc a b)).Nonempty := by
    rw [interior_prod_eq]
    exact hbase.prod hI
  refine DifferentialGeometry.Topology.PiecewiseLinear.IsHPolytope.isPLSphere_frontier (n := n) ?_ hC hinter
  simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]

private theorem modelPrismBase_prod_Icc_homeomorph (n : ℕ) {a b : ℝ} :
    IsPLHomeomorphOn (Prod.map (modelPrismAffine n) (id : ℝ → ℝ))
      (modelPrismBase n ×ˢ Icc a b)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) ×ˢ Icc a b) := by
  let AP : ((Fin n → ℝ) × ℝ) →ᵃ[ℝ] ((Fin (n + 1) → ℝ) × ℝ) :=
    ((modelPrismAffine n).comp
      (AffineMap.fst : ((Fin n → ℝ) × ℝ) →ᵃ[ℝ] (Fin n → ℝ))).prod
      (AffineMap.snd : ((Fin n → ℝ) × ℝ) →ᵃ[ℝ] ℝ)
  have hAP : ∀ z : (Fin n → ℝ) × ℝ, AP z = (modelPrismAffine n z.1, z.2) := by
    intro z
    rfl
  have hpoly : IsPolyhedron (modelPrismBase n ×ˢ Icc a b) :=
    (isHPolytope_modelPrismBase_prod_Icc (n := n) (a := a) (b := b)).isPolyhedron
  have hlinAP : IsPiecewiseAffineOn (fun z : (Fin n → ℝ) × ℝ => AP z) Set.univ :=
    isPiecewiseAffineOn_of_affine AP isOpen_univ
  have hlin : IsPiecewiseAffineOn (Prod.map (modelPrismAffine n) (id : ℝ → ℝ)) Set.univ := by
    convert hlinAP using 1
    funext z
    exact hAP z
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
    (hlin.mono_of_isPolyhedron hpoly (subset_univ _)) ⟨?_, ?_, ?_⟩
  · intro z hz
    change (modelPrismAffine n z.1, z.2) ∈
      Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) ×ˢ Icc a b
    exact ⟨by rw [← modelPrismAffine_image n]; exact ⟨z.1, hz.1, rfl⟩, hz.2⟩
  · intro z hz w hw h
    have h1 : modelPrismAffine n z.1 = modelPrismAffine n w.1 := congrArg (fun p : (Fin (n + 1) → ℝ) × ℝ => p.1) h
    have h2 : z.2 = w.2 := congrArg (fun p : (Fin (n + 1) → ℝ) × ℝ => p.2) h
    exact Prod.ext (modelPrismAffine_injective n h1) h2
  · rintro ⟨x, t⟩ hx
    have hx' : x ∈ modelPrismAffine n '' modelPrismBase n := by
      rw [modelPrismAffine_image n]
      exact hx.1
    obtain ⟨y, hy, rfl⟩ := hx'
    exact ⟨(y, t), ⟨hy, hx.2⟩, rfl⟩

theorem IsPLBall.isPLSphere_frontier_prod_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {P : Set E} (hP : IsPLBall n P) {a b : ℝ} (hab : a < b)
    (hdim : Module.finrank ℝ E = n) :
    IsPLSphere n (frontier (P ×ˢ Icc a b)) := by
  classical
  let _ : DecidableEq E := Classical.decEq E
  have hPpoly : IsPolyhedron P := hP.isPolyhedron
  obtain ⟨f, hf⟩ := hP
  have hmodelBase : IsHPolytope (modelPrismBase n ×ˢ Icc a b) :=
    isHPolytope_modelPrismBase_prod_Icc (n := n) (a := a) (b := b)
  have hmodelSphere : IsPLSphere n (frontier (modelPrismBase n ×ˢ Icc a b)) :=
    modelPrismBase_prod_Icc_frontier_sphere n hab
  have hI : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc a b) (Icc a b) :=
    (isHPolytope_Icc (a := a) (b := b)).isPolyhedron.isPLHomeomorphOn_id
  have hA : IsPLHomeomorphOn (Prod.map (modelPrismAffine n) (id : ℝ → ℝ))
      (modelPrismBase n ×ˢ Icc a b)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) ×ˢ Icc a b) :=
    modelPrismBase_prod_Icc_homeomorph (n := n) (a := a) (b := b)
  have hprism : IsPLHomeomorphOn (Prod.map f (id : ℝ → ℝ))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) ×ˢ Icc a b) (P ×ˢ Icc a b) :=
    hf.prodMap hI
  have hcomp := hA.trans hprism
  have hdimComp : Module.finrank ℝ ((Fin n → ℝ) × ℝ) =
      Module.finrank ℝ (E × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, hdim, Module.finrank_self]
    simp only [Fintype.card_fin]
  have hfront := DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn.image_frontier
    hcomp hdimComp hmodelBase.isClosed (hPpoly.isClosed.prod isClosed_Icc)
  have hrestrict := DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn.restrict
    hcomp hmodelBase.isPolyhedron_frontier hmodelBase.isClosed.frontier_subset
  rw [hfront] at hrestrict
  exact hmodelSphere.of_isPLHomeomorphOn hrestrict


theorem IsPLBall.isPLSphere_prism_boundary {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hD : IsPLBall 2 D) (hr : IsPLHomeomorphOn r
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) {a b : ℝ} (hab : a < b) :
    IsPLSphere 2 (D ×ˢ {a, b} ∪ (r '' stdSimplexBoundary 2) ×ˢ Icc a b) := by
  classical
  let _ : DecidableEq E := Classical.decEq E
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  obtain ⟨K, hKfin, hKspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ hD
  have hrK : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space :=
    hKspace.symm ▸ hr
  have hboundary : (boundaryComplex 2 K).space = r '' stdSimplexBoundary 2 := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hrK,
      simplexBoundary_stdVertices_space]
  have hprism := isPLBall_three_prod hK (isPLBall_Icc hab)
  obtain ⟨R, hRfin, hRspace⟩ := hprism.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have h := isPLSphere_boundaryComplex_space_of_isPLBall R (hRspace.symm ▸ hprism)
  rwa [boundaryComplex_space_prism K hK hab R hRspace, hKspace, hboundary] at h

end DifferentialGeometry.Topology.PiecewiseLinear

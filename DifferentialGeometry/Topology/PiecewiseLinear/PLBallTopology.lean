/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import DifferentialGeometry.Topology.PiecewiseLinear.BallInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.BallUnionFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsAnnularSplitBall
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.LocalSurfaceLink
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSphereLocallyPlanar

@[expose] public section

section BallHomotopy

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLBall.contractibleSpace {n : ℕ} {D : Set E} (hD : IsPLBall n D) :
    ContractibleSpace D := by
  obtain ⟨r, hr⟩ := hD
  let _ : ContractibleSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :=
    (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, Convexity.StdSimplex.single_mem_coordinateSet ℝ (0 : Fin (n + 1))⟩
  exact hr.homeomorph.symm.contractibleSpace

theorem IsPLBall.nullhomotopic_inclusion {n : ℕ} {D A S : Set E} (hD : IsPLBall n D)
    (hAD : A ⊆ D) (hDS : D ⊆ S) :
    (⟨Set.inclusion (hAD.trans hDS), continuous_inclusion _⟩ : C(A, S)).Nullhomotopic := by
  let _ := hD.contractibleSpace
  let i : C(A, D) := ⟨Set.inclusion hAD, continuous_inclusion hAD⟩
  let j : C(D, S) := ⟨Set.inclusion hDS, continuous_inclusion hDS⟩
  exact ((id_nullhomotopic D).comp_left i).comp_right j

theorem IsPLBall.nullhomotopic_inclusion_of_cylinder {n : ℕ} {D J S : Set E}
    (hD : IsPLBall n D) (hDS : D ⊆ S) (hJS : J ⊆ S) {ρ : E × ℝ → E}
    (hρ : ContinuousOn ρ (J ×ˢ Icc (0 : ℝ) 1))
    (hρS : MapsTo ρ (J ×ˢ Icc (0 : ℝ) 1) S)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x) (hone : ∀ x ∈ J, ρ (x, 1) ∈ D) :
    (⟨Set.inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic := by
  let _ := hD.contractibleSpace
  let i : C(J, S) := ⟨Set.inclusion hJS, continuous_inclusion hJS⟩
  let j : C(D, S) := ⟨Set.inclusion hDS, continuous_inclusion hDS⟩
  let g : C(J, D) :=
    ⟨fun x => ⟨ρ (x, 1), hone x x.2⟩,
      (hρ.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun x => ⟨x.2, zero_le_one, le_rfl⟩)).subtype_mk _⟩
  let H : ContinuousMap.Homotopy i (j.comp g) :=
    { toFun := fun p => ⟨ρ (p.2, p.1), hρS ⟨p.2.2, p.1.2⟩⟩
      continuous_toFun := (hρ.comp_continuous
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨p.2.2, p.1.2⟩)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hzero x x.2)
      map_one_left := fun _ => rfl }
  obtain ⟨c, hc⟩ := ((id_nullhomotopic D).comp_left g).comp_right j
  exact ⟨c, (show i.Homotopic (j.comp g) from ⟨H⟩).trans hc⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end BallHomotopy

section BallInteriorContractible

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLBall.contractibleSpace_interior_of_finrank {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {P : Set E} (hP : IsPLBall (n + 1) P) :
    ContractibleSpace (interior P) := by
  classical
  obtain ⟨f, hf⟩ := hP
  have hP : IsPLBall (n + 1) P := ⟨f, hf⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hfK : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) K.space := hKP.symm ▸ hf
  have hK : IsPLBall (n + 1) K.space := ⟨f, hfK⟩
  have hboundary : f '' stdSimplexBoundary (n + 1) = frontier P := by
    rw [← hKP, frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary,
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hfK,
      simplexBoundary_stdVertices_space]
  have himage : f '' Analysis.Convex.openSimplex (stdVertices n) = interior P := by
    rw [hf.image_openSimplex_stdVertices, hboundary, hP.isPolyhedron.isClosed.frontier_eq,
      sdiff_sdiff_cancel_left interior_subset]
  have hfull : IsEmbedding ((Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))).domRestrict f) :=
    Topology.IsEmbedding.subtypeVal.comp hf.homeomorph.isEmbedding
  have hopen : IsEmbedding ((Analysis.Convex.openSimplex (stdVertices n)).domRestrict f) :=
    hfull.comp (Topology.IsEmbedding.inclusion openSimplex_stdVertices_subset_stdSimplex)
  let e : Analysis.Convex.openSimplex (stdVertices n) ≃ₜ interior P := hopen.toHomeomorph.trans
    (Homeomorph.setCongr ((Set.range_domRestrict f _).trans himage))
  let _ : ContractibleSpace (Analysis.Convex.openSimplex (stdVertices n)) :=
    (convex_openSimplex (stdVertices n)).contractibleSpace
      ⟨stdCenter n, stdCenter_mem_openSimplex n⟩
  exact e.symm.contractibleSpace

end DifferentialGeometry.Topology.PiecewiseLinear
end BallInteriorContractible

section BallUnionBoundarySurface

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_combinatorial_surface_frontier_iUnion {ι : Type*} [Finite ι] {B : ι → Set E3}
    (hB : ∀ i, IsPLBall 3 (B i))
    (hD : ∀ i j, i ≠ j → (B i ∩ B j).Nonempty →
      IsPLBall 2 (B i ∩ B j) ∧ B i ∩ B j ⊆ frontier (B i))
    (h3 : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Disjoint (B i ∩ B j) (B k)) :
    ∃ L : Geometry.SimplicialComplex ℝ E3, L.faces.Finite ∧
      IsCombinatorialManifold 2 L ∧ L.space = frontier (⋃ i, B i) := by
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  have hP : IsPolyhedron (⋃ i, B i) := IsPolyhedron.iUnion fun i => (hB i).isPolyhedron
  obtain ⟨L, hLfin, hLspace⟩ := hP.frontier.exists_simplicialComplex
  have : Finite L.faces := hLfin.to_subtype
  refine ⟨L, hLfin, ?_, hLspace⟩
  intro v hv
  have hvL : v ∈ L.space := L.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
  have hvF := hLspace.subset hvL
  obtain ⟨O, hO, hvO, S, hS, hOS⟩ :=
    exists_isOpen_inter_frontier_iUnion_eq_isPLSphere hB hD h3 hvF
  have hvS : v ∈ S := (hOS.subset ⟨hvO, hvF⟩).2
  obtain ⟨W, hW, hvW, U, hU, ⟨ψ⟩⟩ := exists_isOpen_inter_homeomorph_of_inter_eq hO hOS hvO
    (hS.exists_isOpen_inter_homeomorph_of_two hvS)
  apply isPLSphere_one_geometricLink_of_homeomorph L hU ψ hv
  filter_upwards [hW.mem_nhds hvW] with y hy
  rw [hLspace]
  exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end BallUnionBoundarySurface

section BallUnionMeetingDisk

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem sdiff_subset_interior_union_of_inter_eq {V₁ V₂ D : Set E3} (h₁ : IsPLBall 3 V₁)
    (h₂ : IsPLBall 3 V₂) {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hD : V₁ ∩ V₂ = D)
    (hD₁ : D ⊆ frontier V₁) (hD₂ : D ⊆ frontier V₂) :
    D \ q '' stdSimplexBoundary 2 ⊆ interior (V₁ ∪ V₂) := by
  have hDball : IsPLBall 2 D := ⟨q, hq⟩
  have hside : ∀ {V W : Set E3}, IsPLBall 3 V → IsClosed W → D ⊆ frontier V → V ∩ W = D →
      ∃ (F : Set E3) (r : (Fin 3 → ℝ) → E3), IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧
        r '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2 ∧
        F ∩ D = q '' stdSimplexBoundary 2 ∧ F ⊆ V ∧ F ⊆ frontier (V ∪ W) := by
    intro V W hV hW hDV hVW
    have hS : IsPLSphere 2 (frontier V) := hV.isPLSphere_frontier
    have hVc : IsClosed V := hV.isPolyhedron.isClosed
    obtain ⟨r, hr⟩ := hS.isPLBall_closure_sdiff hDball hDV
    have hmeet : D ∩ closure (frontier V \ D) = q '' stdSimplexBoundary 2 :=
      hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDV
    have hrb : r '' stdSimplexBoundary 2 = closure (frontier V \ D) ∩ D :=
      hS.image_stdSimplexBoundary_complement hDball hDV hr
    have hFV : closure (frontier V \ D) ⊆ V :=
      closure_minimal (sdiff_subset.trans hVc.frontier_subset) hVc
    refine ⟨_, r, hr, by rw [hrb, inter_comm, hmeet], by rw [inter_comm, hmeet], hFV, ?_⟩
    refine closure_minimal (fun x hx => ?_) isClosed_frontier
    have hxV : x ∈ V := hVc.frontier_subset hx.1
    have hxW : x ∉ W := fun hxW => hx.2 (by rw [← hVW]; exact ⟨hxV, hxW⟩)
    refine ⟨subset_closure (Or.inl hxV), fun hxi => hx.1.2 ?_⟩
    refine interior_maximal (t := interior (V ∪ W) ∩ Wᶜ) (fun y hy => ?_)
      (isOpen_interior.inter hW.isOpen_compl) ⟨hxi, hxW⟩
    rcases interior_subset hy.1 with h | h
    · exact h
    · exact absurd h hy.2
  obtain ⟨F₁, r₁, hr₁, hr₁b, hF₁D, hF₁V, hF₁⟩ := hside h₁ h₂.isPolyhedron.isClosed hD₁ hD
  obtain ⟨F₂, r₂, hr₂, hr₂b, hF₂D, hF₂V, hF₂⟩ :=
    hside h₂ h₁.isPolyhedron.isClosed hD₂ (by rw [inter_comm]; exact hD)
  have hF12 : F₁ ∩ F₂ = r₁ '' stdSimplexBoundary 2 := by
    rw [hr₁b]
    apply Subset.antisymm
    · intro x hx
      have hxD : x ∈ D := by
        rw [← hD]
        exact ⟨hF₁V hx.1, hF₂V hx.2⟩
      rw [← hF₁D]
      exact ⟨hx.1, hxD⟩
    · intro x hx
      have h1 : x ∈ F₁ ∩ D := by
        rw [hF₁D]
        exact hx
      have h2 : x ∈ F₂ ∩ D := by
        rw [hF₂D]
        exact hx
      exact ⟨h1.1, h2.1⟩
  have hsph : IsPLSphere 2 (F₁ ∪ F₂) :=
    isPLSphere_union_of_inter_eq_image_stdSimplexBoundary hr₁ hr₂ hF12 (hr₂b.trans hr₁b.symm)
  have hB : IsPLBall 3 (V₁ ∪ V₂) := by
    refine isPLBall_union_of_inter_isPLBall_two h₁ h₂ ?_ ?_ ?_
    · rw [hD]
      exact hDball
    · rw [hD]
      exact hD₁
    · rw [hD]
      exact hD₂
  have hF₂' : F₂ ⊆ frontier (V₁ ∪ V₂) := by
    rw [union_comm]
    exact hF₂
  have hfr : F₁ ∪ F₂ = frontier (V₁ ∪ V₂) :=
    eq_of_subset_of_isPLSphere hsph hB.isPLSphere_frontier (union_subset hF₁ hF₂')
  intro x hx
  have hxV : x ∈ V₁ ∩ V₂ := by
    rw [hD]
    exact hx.1
  rw [← self_sdiff_frontier, ← hfr]
  refine ⟨Or.inl hxV.1, fun hxF => ?_⟩
  rcases hxF with h | h
  · have hxb : x ∈ F₁ ∩ D := ⟨h, hx.1⟩
    rw [hF₁D] at hxb
    exact hx.2 hxb
  · have hxb : x ∈ F₂ ∩ D := ⟨h, hx.1⟩
    rw [hF₂D] at hxb
    exact hx.2 hxb

end DifferentialGeometry.Topology.PiecewiseLinear
end BallUnionMeetingDisk

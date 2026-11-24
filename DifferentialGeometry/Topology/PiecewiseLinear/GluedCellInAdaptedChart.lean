/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antigravity
-/
module

public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.ControlledInwardPush
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem image_sdiff_subset_of_cutPair {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {P C : Set (EuclideanSpace ℝ (Fin 2))} (hf : IsPLHomeomorphOn f P C)
    (hP : IsClosed P) (hC : IsClosed C) {p q : EuclideanSpace ℝ (Fin 2)}
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hcut : Schoenflies.IsCutPair (frontier P) p q A₁ A₂) :
    A₂ ⊆ frontier P ∧ f '' A₂ ⊆ frontier C ∧
      ∀ z ∈ A₂, f z ∈ f '' A₁ → z = p ∨ z = q := by
  have hsub : A₂ ⊆ frontier P := by
    rw [← hcut.union_eq]
    exact subset_union_right
  have hsub₁ : A₁ ⊆ frontier P := by
    rw [← hcut.union_eq]
    exact subset_union_left
  have hfront : f '' frontier P = frontier C := hf.image_frontier rfl hP hC
  refine ⟨hsub, ?_, ?_⟩
  · rw [← hfront]
    exact image_mono hsub
  · rintro z hz ⟨w, hw, hwz⟩
    have hzP : z ∈ P := hP.frontier_subset (hsub hz)
    have hwP : w ∈ P := hP.frontier_subset (hsub₁ hw)
    have hzw : w = z := hf.bijOn.injOn hwP hzP hwz
    have hmem : z ∈ A₁ ∩ A₂ := ⟨hzw ▸ hw, hz⟩
    rw [hcut.inter_eq] at hmem
    exact hmem

theorem range_boundary_subset_of_glue_boundary_arc {D D₁ D₂ : SingularTwoCell M} {BdM : Set M}
    {P Q R T A B : Set (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hPball : IsPLBall 2 P) (hQball : IsPLBall 2 Q)
    (hf₁ : IsPLHomeomorphOn f₁ P D₁.domain) (hf₂ : IsPLHomeomorphOn f₂ Q D₂.domain)
    (hDP : EqOn D (D₁ ∘ f₁) P) (hDQ : EqOn D (D₂ ∘ f₂) Q)
    (hcutP : Schoenflies.IsCutPair (frontier P) p q (P ∩ Q) R)
    (hcutQ : Schoenflies.IsCutPair (frontier Q) p q (P ∩ Q) T)
    (hfrontier : frontier D.domain = R ∪ T)
    (hA : f₁ '' (P ∩ Q) = A) (hB : f₂ '' (P ∩ Q) = B)
    (hD₁bd : ∀ z ∈ frontier D₁.domain, z ∉ A → D₁ z ∈ BdM)
    (hD₂bd : ∀ z ∈ frontier D₂.domain, z ∉ B → D₂ z ∈ BdM)
    (hend₁ : D₁ (f₁ p) ∈ BdM ∧ D₁ (f₁ q) ∈ BdM)
    (hend₂ : D₂ (f₂ p) ∈ BdM ∧ D₂ (f₂ q) ∈ BdM) :
    Set.range D.boundary ⊆ BdM := by
  have hPclosed : IsClosed P := hPball.isPolyhedron.isCompact.isClosed
  have hQclosed : IsClosed Q := hQball.isPolyhedron.isCompact.isClosed
  have hD₁closed : IsClosed D₁.domain := D₁.isPLBall_domain.isPolyhedron.isCompact.isClosed
  have hD₂closed : IsClosed D₂.domain := D₂.isPLBall_domain.isPolyhedron.isCompact.isClosed
  obtain ⟨hRsub, hRimg, hRend⟩ :=
    image_sdiff_subset_of_cutPair hf₁ hPclosed hD₁closed hcutP
  obtain ⟨hTsub, hTimg, hTend⟩ :=
    image_sdiff_subset_of_cutPair hf₂ hQclosed hD₂closed hcutQ
  rintro _ ⟨z, rfl⟩
  have hzfr : (z : EuclideanSpace ℝ (Fin 2)) ∈ R ∪ T := by
    rw [← hfrontier]
    exact z.2
  rw [SingularTwoCell.boundary_apply]
  rcases hzfr with hzR | hzT
  · have hzP : (z : EuclideanSpace ℝ (Fin 2)) ∈ P := hPclosed.frontier_subset (hRsub hzR)
    rw [hDP hzP]
    change D₁ (f₁ (z : EuclideanSpace ℝ (Fin 2))) ∈ BdM
    by_cases hmem : f₁ (z : EuclideanSpace ℝ (Fin 2)) ∈ A
    · rcases hRend _ hzR (hA ▸ hmem) with rfl | rfl
      · exact hend₁.1
      · exact hend₁.2
    · exact hD₁bd _ (hRimg ⟨_, hzR, rfl⟩) hmem
  · have hzQ : (z : EuclideanSpace ℝ (Fin 2)) ∈ Q := hQclosed.frontier_subset (hTsub hzT)
    rw [hDQ hzQ]
    change D₂ (f₂ (z : EuclideanSpace ℝ (Fin 2))) ∈ BdM
    by_cases hmem : f₂ (z : EuclideanSpace ℝ (Fin 2)) ∈ B
    · rcases hTend _ hzT (hB ▸ hmem) with rfl | rfl
      · exact hend₂.1
      · exact hend₂.2
    · exact hD₂bd _ (hTimg ⟨_, hzT, rfl⟩) hmem

theorem mem_range_boundary_of_mem_frontier_glue {D D₁ : SingularTwoCell M}
    {P S R A : Set (EuclideanSpace ℝ (Fin 2))}
    {f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p q : EuclideanSpace ℝ (Fin 2)} {BdM : Set M}
    (hPball : IsPLBall 2 P) (hf₁ : IsPLHomeomorphOn f₁ P D₁.domain)
    (hDP : EqOn D (D₁ ∘ f₁) P)
    (hcutP : Schoenflies.IsCutPair (frontier P) p q S R)
    (hRfr : R ⊆ frontier D.domain) (hA : f₁ '' S = A)
    (hAoff : ∀ z ∈ A, D₁ z ∈ BdM → z = f₁ p ∨ z = f₁ q)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ frontier D₁.domain) (hbd : D₁ w ∈ BdM) :
    D₁ w ∈ Set.range D.boundary := by
  have hPclosed : IsClosed P := hPball.isPolyhedron.isCompact.isClosed
  have hD₁closed : IsClosed D₁.domain := D₁.isPLBall_domain.isPolyhedron.isCompact.isClosed
  have hfront : f₁ '' frontier P = frontier D₁.domain := hf₁.image_frontier rfl hPclosed hD₁closed
  obtain ⟨z, hzfr, rfl⟩ : ∃ z ∈ frontier P, f₁ z = w := by
    rw [← hfront] at hw
    obtain ⟨z, hz, hzw⟩ := hw
    exact ⟨z, hz, hzw⟩
  have hzP : z ∈ P := hPclosed.frontier_subset hzfr
  have hpq : p ∈ R ∧ q ∈ R := by
    have hmem := hcutP.inter_eq
    constructor
    · exact (hmem.symm.subset (mem_insert _ _)).2
    · exact (hmem.symm.subset (mem_insert_of_mem _ rfl)).2
  have hRsubfr : R ⊆ frontier P := by
    rw [← hcutP.union_eq]
    exact subset_union_right
  have hpP : p ∈ P := hPclosed.frontier_subset (hRsubfr hpq.1)
  have hqP : q ∈ P := hPclosed.frontier_subset (hRsubfr hpq.2)
  have hzR : z ∈ R := by
    rcases (hcutP.union_eq.symm.subset hzfr) with hzPQ | hzR
    · rcases hAoff (f₁ z) (hA ▸ ⟨z, hzPQ, rfl⟩) hbd with hz1 | hz1
      · have hzp : z = p := hf₁.bijOn.injOn hzP hpP hz1
        exact hzp ▸ hpq.1
      · have hzq : z = q := hf₁.bijOn.injOn hzP hqP hz1
        exact hzq ▸ hpq.2
    · exact hzR
  refine ⟨⟨z, hRfr hzR⟩, ?_⟩
  rw [SingularTwoCell.boundary_apply]
  exact hDP hzP

theorem image_inter_boundary_of_glue_boundary_arc {D D₁ D₂ : SingularTwoCell M} {BdM : Set M}
    {P Q R T A B : Set (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hPball : IsPLBall 2 P) (hQball : IsPLBall 2 Q)
    (hf₁ : IsPLHomeomorphOn f₁ P D₁.domain) (hf₂ : IsPLHomeomorphOn f₂ Q D₂.domain)
    (hDP : EqOn D (D₁ ∘ f₁) P) (hDQ : EqOn D (D₂ ∘ f₂) Q)
    (hcutP : Schoenflies.IsCutPair (frontier P) p q (P ∩ Q) R)
    (hcutQ : Schoenflies.IsCutPair (frontier Q) p q (P ∩ Q) T)
    (hdom : D.domain = P ∪ Q) (hfrontier : frontier D.domain = R ∪ T)
    (hA : f₁ '' (P ∩ Q) = A) (hB : f₂ '' (P ∩ Q) = B)
    (hD₁bd : ∀ z ∈ frontier D₁.domain, z ∉ A → D₁ z ∈ BdM)
    (hD₂bd : ∀ z ∈ frontier D₂.domain, z ∉ B → D₂ z ∈ BdM)
    (hend₁ : D₁ (f₁ p) ∈ BdM ∧ D₁ (f₁ q) ∈ BdM)
    (hend₂ : D₂ (f₂ p) ∈ BdM ∧ D₂ (f₂ q) ∈ BdM)
    (hD₁img : D₁ '' D₁.domain ∩ BdM ⊆ D₁ '' frontier D₁.domain)
    (hD₂img : D₂ '' D₂.domain ∩ BdM ⊆ D₂ '' frontier D₂.domain)
    (hAoff : ∀ z ∈ A, D₁ z ∈ BdM → z = f₁ p ∨ z = f₁ q)
    (hBoff : ∀ z ∈ B, D₂ z ∈ BdM → z = f₂ p ∨ z = f₂ q) :
    D '' D.domain ∩ BdM = Set.range D.boundary := by
  have houter := range_boundary_subset_of_glue_boundary_arc hPball hQball hf₁ hf₂ hDP hDQ
    hcutP hcutQ hfrontier hA hB hD₁bd hD₂bd hend₁ hend₂
  have hRfr : R ⊆ frontier D.domain := by rw [hfrontier]; exact subset_union_left
  have hTfr : T ⊆ frontier D.domain := by rw [hfrontier]; exact subset_union_right
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hbd⟩
    rw [hdom] at hx
    rcases hx with hxP | hxQ
    · have hval : D x = D₁ (f₁ x) := hDP hxP
      have hmem : D₁ (f₁ x) ∈ D₁ '' D₁.domain ∩ BdM :=
        ⟨⟨f₁ x, hf₁.bijOn.mapsTo hxP, rfl⟩, hval ▸ hbd⟩
      obtain ⟨w, hw, hwv⟩ := hD₁img hmem
      rw [hval, ← hwv]
      exact mem_range_boundary_of_mem_frontier_glue hPball hf₁ hDP hcutP hRfr hA
        hAoff hw (hwv ▸ hval ▸ hbd)
    · have hval : D x = D₂ (f₂ x) := hDQ hxQ
      have hmem : D₂ (f₂ x) ∈ D₂ '' D₂.domain ∩ BdM :=
        ⟨⟨f₂ x, hf₂.bijOn.mapsTo hxQ, rfl⟩, hval ▸ hbd⟩
      obtain ⟨w, hw, hwv⟩ := hD₂img hmem
      rw [hval, ← hwv]
      exact mem_range_boundary_of_mem_frontier_glue hQball hf₂ hDQ hcutQ hTfr hB
        hBoff hw (hwv ▸ hval ▸ hbd)
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨(z : EuclideanSpace ℝ (Fin 2)), D.frontier_subset_domain z.2,
      (SingularTwoCell.boundary_apply D z).symm⟩, houter ⟨z, rfl⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
theorem exists_gluedCell_of_vertexMap_in_adaptedChart {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (D : SingularTwoCell M)
    {V : Set M} (hVopen : IsOpen V)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) (hVec : V ⊆ ec.source)
    (Rc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))}
    (hRfin : Rc.faces.Finite) (hRman : IsCombinatorialManifoldWithBoundary 2 Rc)
    (hAR : Ac.faces ⊆ Rc.faces) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hΩ : IsOpen Ω) (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hNb : IsOpen Nb)
    (hNbfr : Rc.space \ Ω ⊆ Nb) (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (Rs : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hsub : IsSubdivision Rs Rc) (hRsfin : Rs.faces.Finite)
    (hfrozen : EqOn (simplicialMap Rs φ) (fun x => ec (D x)) Ac.space)
    (hpl : IsPiecewiseAffineOn (simplicialMap Rs φ) Rc.space)
    (hmaps : MapsTo (simplicialMap Rs φ) Rc.space (⇑ec '' V)) :
    ∃ D' : SingularTwoCell M, D'.domain = D.domain ∧
      EqOn (⇑D') (fun x => ec.symm (simplicialMap Rs φ x)) Rc.space ∧
      EqOn (⇑D') (⇑D) Rc.spaceᶜ := by
  let _ := hVopen
  let _ := hRman
  let _ := hAR
  let _ := hsub
  let _ := hRsfin
  let h := simplicialMap Rs φ
  let g : EuclideanSpace ℝ (Fin 2) → M :=
    fun x => if x ∈ Rc.space then ec.symm (h x) else D x
  have _ : Finite Rc.faces := hRfin.to_subtype
  have hRclosed : IsClosed Rc.space := (isPolyhedron_space Rc).isCompact.isClosed
  have hVtarget : ⇑ec '' V ⊆ ec.target :=
    image_subset_iff.mpr (fun x hx => ec.map_source (hVec hx))
  have hhtarget : MapsTo h Rc.space ec.target := hmaps.mono_right hVtarget
  have hU1_eq : D.domain ∩ Ω = Rc.space ∩ Ω := by
    ext x
    exact ⟨fun hx => ⟨hΩR hx, hx.2⟩, fun hx => ⟨hRdom hx.1, hx.2⟩⟩
  have hU1_eq' : Ω ∩ D.domain = Rc.space ∩ Ω := by
    rw [inter_comm, hU1_eq]
  have hg_eq_D_on_Nb : ∀ x ∈ Rc.space ∩ Nb, g x = D x := by
    intro x hx
    have hxAc : x ∈ Ac.space := hNbA hx
    have hxV : D x ∈ V := hRV hx.1
    have hxsrc : D x ∈ ec.source := hVec hxV
    simp only [g, ite_eq_left hx.1]
    have h_hx : h x = simplicialMap Rs φ x := rfl
    rw [h_hx, hfrozen hxAc, ec.left_inv hxsrc]
  let W₂ := Rc.spaceᶜ ∪ Nb
  have hW₂open : IsOpen W₂ := hRclosed.isOpen_compl.union hNb
  let U₂ := W₂ ∩ D.domain
  have hg_eq_D_on_U₂ : EqOn g D U₂ := by
    rintro x ⟨hxW₂, hxD⟩
    rcases hxW₂ with hxRcompl | hxNb
    · simp only [g, ite_eq_right hxRcompl]
    · by_cases hxR : x ∈ Rc.space
      · exact hg_eq_D_on_Nb x ⟨hxR, hxNb⟩
      · simp only [g, ite_eq_right hxR]
  have hcover : D.domain ⊆ (Ω ∩ D.domain) ∪ U₂ := by
    intro x hx
    by_cases hxR : x ∈ Rc.space
    · by_cases hxΩ : x ∈ Ω
      · exact Or.inl ⟨hxΩ, hx⟩
      · have hxNb : x ∈ Nb := hNbfr ⟨hxR, hxΩ⟩
        exact Or.inr ⟨Or.inr hxNb, hx⟩
    · exact Or.inr ⟨Or.inl hxR, hx⟩
  have hg_pl : IsPLOn 2 3 g D.domain := by
    intro x hx
    rcases hcover hx with ⟨hxΩ, -⟩ | hxU₂
    · have hU1_nhds : (Ω ∩ D.domain) ∈ 𝓝[D.domain] x :=
        mem_nhdsWithin.mpr ⟨Ω, hΩ, hxΩ, subset_rfl⟩
      have hxR : x ∈ Rc.space := hΩR ⟨hx, hxΩ⟩
      have hxhtgt : h x ∈ ec.target := hhtarget hxR
      have hgx_src : g x ∈ ec.source := by
        simp only [g, ite_eq_left hxR]
        exact ec.map_target hxhtgt
      have hProp := piecewiseAffineProperty_localInvariantProp (n := 2) (m := 3)
      have hlift := hProp.liftPropWithinAt_indep_chart_target
        (s := Ω ∩ D.domain) (x := x) hec hgx_src
      have hgh : EqOn (ec ∘ g) h (Ω ∩ D.domain) := by
        intro y hy
        have hyR : y ∈ Rc.space := hΩR ⟨hy.2, hy.1⟩
        have hytgt : h y ∈ ec.target := hhtarget hyR
        simp only [Function.comp_apply, g, ite_eq_left hyR]
        exact ec.right_inv hytgt
      have hxnhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hxΩ
      have hpa_x : IsPiecewiseAffineWithinAt h (Rc.space ∩ Ω) x :=
        (hpl x hxR).inter_of_mem_nhds hxnhds
      have hpa_U1 : IsPiecewiseAffineWithinAt h (Ω ∩ D.domain) x :=
        hU1_eq'.symm ▸ hpa_x
      have hpa_ecg : IsPiecewiseAffineWithinAt (ec ∘ g) (Ω ∩ D.domain) x :=
        hpa_U1.congr hgh
      have hlift_ecg : ChartedSpace.LiftPropWithinAt (piecewiseAffineProperty 2 3)
          (ec ∘ g) (Ω ∩ D.domain) x :=
        StructureGroupoid.liftPropWithinAt_self.mpr ⟨hpa_ecg.continuousWithinAt, hpa_ecg⟩
      have hcont_g : ContinuousWithinAt g (Ω ∩ D.domain) x := by
        have hcont_h : ContinuousWithinAt h (Ω ∩ D.domain) x := hpa_U1.continuousWithinAt
        have hmap_h : MapsTo h (Ω ∩ D.domain) ec.target := fun y hy =>
          hhtarget (hΩR ⟨hy.2, hy.1⟩)
        have hcont_comp : ContinuousWithinAt (ec.symm ∘ h) (Ω ∩ D.domain) x :=
          ec.continuousOn_symm.continuousWithinAt hxhtgt |>.comp hcont_h hmap_h
        refine hcont_comp.congr (fun y hy => ?_)
          (by simp only [Function.comp_apply, g, ite_eq_left hxR])
        simp only [Function.comp_apply, g, ite_eq_left (hΩR ⟨hy.2, hy.1⟩)]
      have hPL_U1 : IsPLWithinAt 2 3 g (Ω ∩ D.domain) x :=
        hlift.mpr ⟨hcont_g, hlift_ecg⟩
      have h_inter := hProp.liftPropWithinAt_inter' (g := g) (s := D.domain) hU1_nhds
      rw [inter_eq_right.mpr inter_subset_right] at h_inter
      exact h_inter.mp hPL_U1
    · have hU2_nhds : U₂ ∈ 𝓝[D.domain] x :=
        mem_nhdsWithin.mpr ⟨W₂, hW₂open, hxU₂.1, subset_rfl⟩
      have hD_x : IsPLWithinAt 2 3 D D.domain x := D.isPLOn x hx
      have hD_U2 : IsPLWithinAt 2 3 D U₂ x :=
        IsPLWithinAt.mono_of_mem_nhdsWithin hD_x inter_subset_right hU2_nhds
      have hProp := piecewiseAffineProperty_localInvariantProp (n := 2) (m := 3)
      have hg_U2 : IsPLWithinAt 2 3 g U₂ x :=
        hProp.liftPropWithinAt_congr_of_mem hD_U2 hg_eq_D_on_U₂ hxU₂
      have h_inter := hProp.liftPropWithinAt_inter' (g := g) (s := D.domain) hU2_nhds
      rw [inter_eq_right.mpr inter_subset_right] at h_inter
      exact h_inter.mp hg_U2
  let D' : SingularTwoCell M :=
    { domain := D.domain
      isPLBall_domain := D.isPLBall_domain
      toFun := g
      isPLOn := hg_pl }
  refine ⟨D', rfl, ?_, ?_⟩
  · intro x hx
    simp only [D', g, ite_eq_left hx]
    rfl
  · intro x hx
    simp only [D', g, ite_eq_right hx]

end DifferentialGeometry.Topology.PiecewiseLinear

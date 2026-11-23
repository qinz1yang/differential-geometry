/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralSeparation

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

def HasPushPropertyAt (C D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsPLBall 3 C ∧ IsPLBall 2 D ∧ D ⊆ frontier C ∧
    ∀ f : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D →
      ∀ N : Set (EuclideanSpace ℝ (Fin 3)), IsPolyhedron N →
        C \ (f '' stdSimplexBoundary 2) ⊆ interior N →
        ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
          IsPLHomeomorphOn h univ univ ∧ h '' D = closure (frontier C \ D) ∧ EqOn h id Nᶜ

def HasPushProperty (C : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsPLBall 3 C ∧ ∀ D : Set (EuclideanSpace ℝ (Fin 3)),
    IsPLBall 2 D → D ⊆ frontier C → HasPushPropertyAt C D

theorem HasPushPropertyAt.image {C D : Set (EuclideanSpace ℝ (Fin 3))}
    (hCD : HasPushPropertyAt C D)
    {e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (he : IsPLHomeomorphOn e univ univ) : HasPushPropertyAt (e '' C) (e '' D) := by
  obtain ⟨hC, hD, hDC, hpush⟩ := hCD
  have heC := he.restrict hC.isPolyhedron (subset_univ C)
  have heD := he.restrict hD.isPolyhedron (subset_univ D)
  have hC' := hC.of_isPLHomeomorphOn heC
  have hD' := hD.of_isPLHomeomorphOn heD
  refine ⟨hC', hD', ?_, ?_⟩
  · rw [← e.image_frontier]
    exact image_mono hDC
  intro f hf N hN hCN
  have hback := he.homeomorph_symm.restrict hD'.isPolyhedron (subset_univ _)
  rw [e.image_symm, e.injective.preimage_image] at hback
  have hg := hf.trans hback
  have hN' : IsPolyhedron (e ⁻¹' N) := by
    simpa only [univ_inter] using he.isPolyhedron_preimage hN (subset_univ N)
  have hCN' : C \ ((e.symm ∘ f) '' stdSimplexBoundary 2) ⊆ interior (e ⁻¹' N) := by
    rw [← e.preimage_interior]
    intro x hx
    apply hCN
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    apply hx.2
    refine ⟨z, hz, ?_⟩
    change e.symm (f z) = x
    rw [hzx, e.symm_apply_apply]
  obtain ⟨k, hk, hkD, hkfix⟩ := hpush (e.symm ∘ f) hg (e ⁻¹' N) hN' hCN'
  let H := e.symm.trans (k.trans e)
  refine ⟨H, (he.homeomorph_symm.trans hk).trans he, ?_, ?_⟩
  · calc
      H '' (e '' D) = e '' (k '' D) := by
        rw [image_image, image_image]
        congr 1
        funext x
        simp [H]
      _ = e '' closure (frontier C \ D) := congrArg (Set.image e) hkD
      _ = closure (frontier (e '' C) \ (e '' D)) := by
        rw [e.image_closure, Set.image_sdiff e.injective, e.image_frontier]
  · intro y hy
    have hpre : e.symm y ∈ (e ⁻¹' N)ᶜ := by
      simpa only [mem_compl_iff, mem_preimage, e.apply_symm_apply] using hy
    change e (k (e.symm y)) = y
    rw [hkfix hpre]
    exact e.apply_symm_apply y

theorem HasPushProperty.image {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : HasPushProperty C)
    {e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (he : IsPLHomeomorphOn e univ univ) : HasPushProperty (e '' C) := by
  refine ⟨hC.1.of_isPLHomeomorphOn (he.restrict hC.1.isPolyhedron (subset_univ C)), ?_⟩
  intro D hD hDC
  have hD' := hD.of_isPLHomeomorphOn
    (he.homeomorph_symm.restrict hD.isPolyhedron (subset_univ D))
  have hboundary : e.symm '' frontier (e '' C) = frontier C := by
    rw [e.symm.image_frontier, e.image_symm, e.injective.preimage_image]
  have hD'C : e.symm '' D ⊆ frontier C := (image_mono hDC).trans hboundary.le
  have h := (hC.2 (e.symm '' D) hD' hD'C).image he
  have heD : e '' (e.symm '' D) = D := by
    rw [e.image_eq_preimage_symm, e.symm.injective.preimage_image]
  rwa [heD] at h

theorem hasPushProperty_image_iff {C : Set (EuclideanSpace ℝ (Fin 3))}
    {e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (he : IsPLHomeomorphOn e univ univ) : HasPushProperty (e '' C) ↔ HasPushProperty C := by
  constructor
  · intro h
    have h' := h.image he.homeomorph_symm
    rwa [e.image_symm, e.injective.preimage_image] at h'
  · exact fun h => h.image he

end DifferentialGeometry.Topology.PiecewiseLinear

section RelativePush

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem HasPushPropertyAt.exists_homeomorph_fixed_on_of_inter_subset
    {C D A U : Set (EuclideanSpace ℝ (Fin 3))} (hCD : HasPushPropertyAt C D)
    {f : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hA : IsPolyhedron A) (hCA : C ∩ A ⊆ f '' stdSimplexBoundary 2)
    (hdense : A ⊆ closure (A \ C)) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧ h '' D = closure (frontier C \ D) ∧
      EqOn h id A ∧ EqOn h id Uᶜ ∧
      h '' (D ∪ A) = closure (frontier C \ D) ∪ A := by
  obtain ⟨N, hN, hCN, hNU, hNA⟩ :=
    exists_isPolyhedron_neighborhood_sdiff hCD.1.isPolyhedron hA hU hCU
  have hNbd : C \ (f '' stdSimplexBoundary 2) ⊆ interior N := by
    intro x hx
    exact hCN ⟨hx.1, fun hxA => hx.2 (hCA ⟨hx.1, hxA⟩)⟩
  obtain ⟨h, hh, hD, hfix⟩ := hCD.2.2.2 f hf N hN hNbd
  have hfix' : EqOn h id (A \ C) := by
    intro x hx
    apply hfix
    intro hxN
    exact hx.2 ((hNA ▸ (show x ∈ N ∩ A from ⟨hxN, hx.1⟩)).1)
  have hfixA : EqOn h id A := (hfix'.closure h.continuous continuous_id).mono hdense
  refine ⟨h, hh, hD, hfixA, fun x hx => hfix (fun hxN => hx (hNU hxN)), ?_⟩
  rw [image_union, hD, hfixA.image_eq, image_id]

end DifferentialGeometry.Topology.PiecewiseLinear

end RelativePush

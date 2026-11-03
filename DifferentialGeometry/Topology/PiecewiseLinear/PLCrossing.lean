/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem isPLHomeomorphOn_continuousLinearEquiv [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (e : E ≃L[ℝ] F) {P : Set E} (hP : IsOpen P) :
    IsPLHomeomorphOn (⇑e) P (e '' P) := by
  refine ⟨e.injective.injOn.bijOn_image,
    isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap hP, ?_⟩
  apply (isPiecewiseAffineOn_of_affine e.symm.toLinearMap.toAffineMap
    (e.toHomeomorph.isOpenMap P hP)).congr
  rintro y ⟨x, hx, rfl⟩
  change Function.invFunOn (⇑e) P (e x) = e.symm (e x)
  rw [e.injective.injOn.leftInvOn_invFunOn hx, e.symm_apply_apply]

theorem IsPLHomeomorphOn.postcomp_continuousLinearEquiv [FiniteDimensional ℝ G]
    {f : E → F} {P : Set E} {Q : Set F} (hf : IsPLHomeomorphOn f P Q)
    (e : F ≃L[ℝ] G) : IsPLHomeomorphOn (e ∘ f) P (e '' Q) := by
  have hbij : BijOn (e ∘ f) P (e '' Q) := e.injective.injOn.bijOn_image.comp hf.bijOn
  refine ⟨hbij, hf.isPiecewiseAffineOn.affine_comp e.toLinearMap.toAffineMap, ?_⟩
  have hinv := hf.isPiecewiseAffineOn_invFunOn.comp
    (isPiecewiseAffineOn_of_affine e.symm.toLinearMap.toAffineMap isOpen_univ)
  change IsPiecewiseAffineOn (Function.invFunOn f P ∘ e.symm)
    (univ ∩ e.symm ⁻¹' Q) at hinv
  rw [univ_inter, ← e.image_eq_preimage_symm Q] at hinv
  refine hinv.congr fun y hy => ?_
  have hyQ : e.symm y ∈ Q := by rwa [e.image_eq_preimage_symm Q] at hy
  apply hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy)
    (hf.bijOn.surjOn.mapsTo_invFunOn hyQ)
  rw [hbij.invOn_invFunOn.2 hy]
  dsimp only [Function.comp_apply]
  rw [hf.bijOn.invOn_invFunOn.2 hyQ, e.apply_symm_apply]

theorem mem_map_continuousLinearEquiv_iff (e : E ≃L[ℝ] F) {P : Submodule ℝ E} {v : E} :
    e v ∈ P.map e.toLinearMap ↔ v ∈ P := by
  constructor
  · rintro ⟨w, hw, heq⟩
    exact e.injective heq ▸ hw
  · intro hv
    exact ⟨v, hv, rfl⟩

theorem HasPLCrossingAt.image_continuousLinearEquiv [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {A B : Set E} {x : E} (hAB : HasPLCrossingAt A B x)
    (e : E ≃L[ℝ] F) : HasPLCrossingAt (e '' A) (e '' B) (e x) := by
  obtain ⟨U, W, h, P, Q, α, β, hU, hW, hxU, hh, hhx, hP, hQ, hI, hsup,
    hα, hβ, hzero, hlocal⟩ := hAB
  have hU' : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  have hinv : IsPLHomeomorphOn (⇑e.symm) (e '' U) U := by
    simpa only [e.symm_image_image] using isPLHomeomorphOn_continuousLinearEquiv e.symm hU'
  have hcomp := IsPLHomeomorphOn.postcomp_continuousLinearEquiv (hinv.trans hh) e
  refine ⟨e '' U, e '' W, e ∘ h ∘ e.symm, P.map e.toLinearMap, Q.map e.toLinearMap,
    α.comp e.symm.toLinearMap, β.comp e.symm.toLinearMap,
    hU', e.toHomeomorph.isOpenMap W hW, ⟨x, hxU, rfl⟩, hcomp, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, e.symm_apply_apply, hhx, map_zero]
  · exact (e.toLinearEquiv.finrank_map_eq P).trans hP
  · exact (e.toLinearEquiv.finrank_map_eq Q).trans hQ
  · rw [← Submodule.map_inf _ e.injective, e.toLinearEquiv.finrank_map_eq]
    exact hI
  · rw [← Submodule.map_sup, hsup, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  · rcases hα with rfl | ⟨u, hu, hαu⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e u, ⟨⟨u, hu.1, rfl⟩, ⟨u, hu.2, rfl⟩⟩,
        by simpa using hαu⟩
  · rcases hβ with rfl | ⟨u, hu, hβu⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e u, ⟨⟨u, hu.1, rfl⟩, ⟨u, hu.2, rfl⟩⟩,
        by simpa using hβu⟩
  · rcases hzero with hα | hβ
    · exact Or.inl (by rw [hα]; rfl)
    · exact Or.inr (by rw [hβ]; rfl)
  · have htend : Filter.Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [ContinuousAt, e.symm_apply_apply] using
        e.symm.continuous.continuousAt (x := e x)
    filter_upwards [htend.eventually hlocal] with y hy
    change (y ∈ e '' A ↔ e (h (e.symm y)) ∈ P.map e.toLinearMap ∧
        0 ≤ α (e.symm (e (h (e.symm y))))) ∧
      (y ∈ e '' B ↔ e (h (e.symm y)) ∈ Q.map e.toLinearMap ∧
        0 ≤ β (e.symm (e (h (e.symm y)))))
    simpa only [e.image_eq_preimage_symm, mem_preimage, Function.comp_apply,
      mem_map_continuousLinearEquiv_iff, e.symm_apply_apply] using hy

end DifferentialGeometry.Topology.PiecewiseLinear

module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Boundary

theorem exists_regularDefiningFunction_comp_diffeomorph
    {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'}
    {X W : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace W] [ChartedSpace H' W]
    (φ : X ≃ₘ⟮I, J⟯ W) (hW : J.boundary W = ∅)
    {U : Set X} {h : X → ℝ} (hU : IsOpen U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hs : ∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, ℝ) h x))
    {A B : Set X}
    (hlev : {x | x ∈ U ∧ h x = 0} = B)
    (hside : A ∩ U = {x | x ∈ U ∧ h x ≤ 0}) :
    ∃ near : TopologicalSpace.Opens W,
      (near : Set W) ⊆ J.interior W ∧
      ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (h ∘ ⇑φ.symm) near ∧
      (∀ x ∈ near, (h ∘ ⇑φ.symm) x = 0 →
        mfderiv J 𝓘(ℝ, ℝ) (h ∘ ⇑φ.symm) x ≠ 0) ∧
      φ '' B = {x | x ∈ near ∧ (h ∘ ⇑φ.symm) x = 0} ∧
      φ '' A ∩ near = {x | x ∈ near ∧ (h ∘ ⇑φ.symm) x ≤ 0} := by
  let near : TopologicalSpace.Opens W := ⟨φ '' U, φ.toHomeomorph.isOpenMap _ hU⟩
  have hmem : ∀ y, y ∈ (near : Set W) ↔ φ.symm y ∈ U := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [φ.symm_apply_apply] using hx
    · intro hy
      exact ⟨φ.symm y, hy, φ.apply_symm_apply y⟩
  have hInterior : (near : Set W) ⊆ J.interior W := by
    have : BoundarylessManifold J W :=
      ModelWithCorners.Boundaryless.of_boundary_eq_empty hW
    intro y _
    exact BoundarylessManifold.isInteriorPoint
  have hSmooth : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (h ∘ ⇑φ.symm) near :=
    hh.comp φ.symm.contMDiff.contMDiffOn (fun y hy => (hmem y).1 hy)
  have hRegular : ∀ y ∈ near, (h ∘ ⇑φ.symm) y = 0 →
      mfderiv J 𝓘(ℝ, ℝ) (h ∘ ⇑φ.symm) y ≠ 0 := by
    rintro y hy - hz
    have hyU : φ.symm y ∈ U := (hmem y).1 hy
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) h (φ.symm y) :=
      (hh.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt J I φ.symm y := φ.symm.mdifferentiable (by simp) y
    have hbij : Function.Bijective (mfderiv J I φ.symm y) := by
      have h := (φ.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective
      rwa [← ContinuousLinearEquiv.coe_coe,
        Diffeomorph.mfderivToContinuousLinearEquiv_coe] at h
    have hsurj : Surjective (mfderiv J 𝓘(ℝ, ℝ) (h ∘ ⇑φ.symm) y) := by
      rw [mfderiv_comp y h1 h2, ContinuousLinearMap.coe_comp]
      exact Surjective.comp (hs _ hyU) hbij.2
    obtain ⟨v, hv⟩ := hsurj
      ((NormedSpace.fromTangentSpace ((h ∘ ⇑φ.symm) y)).symm (1 : ℝ))
    rw [hz] at hv
    have hzero : (0 : ℝ) = 1 := by
      have := congrArg (NormedSpace.fromTangentSpace ((h ∘ ⇑φ.symm) y)) hv
      simpa only [ContinuousLinearEquiv.coe_coe, map_zero, ContinuousLinearEquiv.apply_symm_apply, zero_apply] using this
    exact zero_ne_one hzero
  refine ⟨near, hInterior, hSmooth, hRegular, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ {x | x ∈ U ∧ h x = 0} := hlev ▸ hx
      exact ⟨⟨x, hx'.1, rfl⟩,
        by simpa only [Function.comp_apply, φ.symm_apply_apply] using hx'.2⟩
    · rintro ⟨hy, hy0⟩
      have hyU := (hmem y).1 hy
      exact ⟨φ.symm y, hlev ▸ ⟨hyU, hy0⟩, φ.apply_symm_apply y⟩
  · ext y
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hy⟩
      have hxU : x ∈ U := by simpa only [φ.symm_apply_apply] using (hmem _).1 hy
      have hx' : x ∈ {x | x ∈ U ∧ h x ≤ 0} := hside ▸ ⟨hxA, hxU⟩
      exact ⟨hy, by simpa only [Function.comp_apply, φ.symm_apply_apply] using hx'.2⟩
    · rintro ⟨hy, hy0⟩
      have hyU := (hmem y).1 hy
      have hxa : φ.symm y ∈ A ∩ U := hside ▸ ⟨hyU, hy0⟩
      exact ⟨⟨φ.symm y, hxa.1, φ.apply_symm_apply y⟩, hy⟩

end DifferentialGeometry.Geometry.Boundary

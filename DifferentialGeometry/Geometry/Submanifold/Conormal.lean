module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.ImmersedDiskDivergence

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter _root_.Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.Within
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.HalfDisk
open scoped Topology ContDiff _root_.Manifold

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem inwardConormal_add_ne_zero_of_transverse
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {F₁ F₂ : ℂ → M} {S : Set ℂ} {z : ℂ}
    (hi₁ : Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F₁ S z))
    (hi₂ : Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F₂ S z))
    (hsame : mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F₁ S z (1 : ℂ) =
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F₂ S z (1 : ℂ))
    (htrans : Function.Surjective
      ((mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F₁ S z).coprod
        (-(mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F₂ S z))))
    (hcodim : Module.finrank ℝ E = Module.finrank ℝ ℂ + 1) :
    let ν₁ : TangentSpace 𝓘(ℝ, E) (F₁ z) := inwardConormalWithin g F₁ S z
    let ν₂ : TangentSpace 𝓘(ℝ, E) (F₁ z) :=
      tangentSpaceCast 𝓘(ℝ, E) (F₂ z) (F₁ z) (inwardConormalWithin g F₂ S z)
    ν₁ + ν₂ ≠ 0 ∧ 0 < g.inner (F₁ z) (ν₁ + ν₂) (ν₁ + ν₂) := by
  let D₁ : ℂ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F₁ S z
  let D₂ : ℂ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F₂ S z
  let ν₁ : TangentSpace 𝓘(ℝ, E) (F₁ z) := inwardConormalWithin g F₁ S z
  let ν₂ : TangentSpace 𝓘(ℝ, E) (F₁ z) :=
    tangentSpaceCast 𝓘(ℝ, E) (F₂ z) (F₁ z) (inwardConormalWithin g F₂ S z)
  change ν₁ + ν₂ ≠ 0 ∧ 0 < g.inner (F₁ z) (ν₁ + ν₂) (ν₁ + ν₂)
  have hiD₁ : Function.Injective D₁ := hi₁
  have hT₁ : D₁ 1 ≠ 0 := by
    intro h
    exact one_ne_zero (hiD₁ (h.trans D₁.map_zero.symm))
  have hsameD : D₁ 1 = D₂ 1 := hsame
  have hT₂ : D₂ 1 ≠ 0 := by
    rw [← hsameD]
    exact hT₁
  have hunit₂ := (inwardConormalWithin_geometry g (U := F₂) (S := S) (z := z) hi₂).1
  have hν₂ : (ν₂ : E) ≠ 0 := by
    intro h
    change (inwardConormalWithin g F₂ S z : E) = 0 at h
    rw [h, map_zero] at hunit₂
    exact zero_ne_one hunit₂
  have hsum : ν₁ + ν₂ ≠ 0 := by
    intro hcancel
    let R : Submodule ℝ E := LinearMap.range D₁.toLinearMap
    have hR₁ (q : ℂ) : D₁ q ∈ R := ⟨q, rfl⟩
    have hν₁R : (ν₁ : E) ∈ R := by
      change (Real.sqrt (gramWithin g F₁ S z 1 1) * densityWithin g F₁ S z)⁻¹ •
        (gramWithin g F₁ S z 1 1 • D₁ Complex.I -
          gramWithin g F₁ S z 1 Complex.I • D₁ 1) ∈ R
      exact R.smul_mem _ (R.sub_mem (R.smul_mem _ (hR₁ Complex.I))
        (R.smul_mem _ (hR₁ 1)))
    have hν₂R : (ν₂ : E) ∈ R := by
      have hc : (ν₁ : E) + ν₂ ∈ R := hcancel.symm ▸ R.zero_mem
      have hcancelE : (ν₁ : E) + (ν₂ : E) - (ν₁ : E) = (ν₂ : E) :=
        add_sub_cancel_left (ν₁ : E) (ν₂ : E)
      exact hcancelE ▸ R.sub_mem hc hν₁R
    let a₂ : ℝ := gramWithin g F₂ S z 1 1
    let b₂ : ℝ := gramWithin g F₂ S z 1 Complex.I
    let c₂ : ℝ := (Real.sqrt a₂ * densityWithin g F₂ S z)⁻¹
    have ha₂ : 0 < a₂ := g.pos (F₂ z) (D₂ 1) hT₂
    have hform : (ν₂ : E) = c₂ • (a₂ • D₂ Complex.I - b₂ • D₂ 1) := rfl
    have hc₂ : c₂ ≠ 0 := by
      intro h
      have hz : c₂ • (a₂ • D₂ Complex.I - b₂ • D₂ 1 : E) = (0 : E) := by
        rw [h]
        exact zero_smul ℝ _
      exact hν₂ (hform.trans hz)
    have hT₂R : D₂ 1 ∈ R := hsame ▸ hR₁ 1
    have hN₂R : D₂ Complex.I ∈ R := by
      apply (R.smul_mem_iff ha₂.ne').mp
      rw [hform] at hν₂R
      have hdiff := (R.smul_mem_iff hc₂).mp hν₂R
      simpa only [sub_add_cancel] using R.add_mem hdiff (R.smul_mem b₂ hT₂R)
    have hR₂ (q : ℂ) : D₂ q ∈ R := by
      have hq : q = q.re • (1 : ℂ) + q.im • Complex.I := by
        simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im q).symm
      rw [hq, map_add, map_smul, map_smul]
      exact R.add_mem (R.smul_mem _ hT₂R) (R.smul_mem _ hN₂R)
    have honto : Function.Surjective D₁ := by
      intro v
      obtain ⟨⟨x, y⟩, hxy⟩ := htrans v
      change D₁ x + -(D₂ y) = v at hxy
      have hmem : v ∈ R := hxy ▸ R.add_mem (hR₁ x) (R.neg_mem (hR₂ y))
      exact hmem
    have hdimle := LinearMap.finrank_le_finrank_of_surjective
      (f := D₁.toLinearMap) honto
    have hcomplex : Module.finrank ℝ ℂ = 2 := by
      rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
    have hdim : Module.finrank ℝ E = 3 := by
      rw [hcomplex] at hcodim
      norm_num at hcodim
      exact hcodim
    rw [hdim, hcomplex] at hdimle
    norm_num at hdimle
  exact ⟨hsum, g.pos (F₁ z) (ν₁ + ν₂) hsum⟩

end DifferentialGeometry.Geometry

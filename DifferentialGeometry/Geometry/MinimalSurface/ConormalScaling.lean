module

public import DifferentialGeometry.Geometry.MinimalSurface.Variation.ImmersedDiskDivergence

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.Within
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.HalfDisk
open scoped Topology Manifold ContDiff Pointwise

namespace DifferentialGeometry.Geometry

theorem conormal_scaling_formula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (T N : TangentSpace 𝓘(ℝ, E) x) {c : ℝ} (hc : 0 < c) :
    (Real.sqrt (g.inner x (c • T) (c • T)) *
        tangentTwoJacobian g (c • T) (c • N))⁻¹ •
      (g.inner x (c • T) (c • T) • (c • N) -
        g.inner x (c • T) (c • N) • (c • T)) =
      (Real.sqrt (g.inner x T T) * tangentTwoJacobian g T N)⁻¹ •
        (g.inner x T T • N - g.inner x T N • T) := by
  have hc2 : Real.sqrt (c ^ 2) = c := Real.sqrt_sq hc.le
  have h1 : g.inner x (c • T) (c • T) = c ^ 2 * g.inner x T T := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have h2 : g.inner x (c • T) (c • N) = c ^ 2 * g.inner x T N := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have h3 : g.inner x (c • N) (c • N) = c ^ 2 * g.inner x N N := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hJ : tangentTwoJacobian g (c • T) (c • N) = c ^ 2 * tangentTwoJacobian g T N := by
    unfold tangentTwoJacobian
    rw [h1, h2, h3]
    have : c ^ 2 * g.inner x T T * (c ^ 2 * g.inner x N N) -
        (c ^ 2 * g.inner x T N) ^ 2 =
        (c ^ 2) ^ 2 * (g.inner x T T * g.inner x N N - g.inner x T N ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c)]
  rw [h1, h2, hJ, Real.sqrt_mul (sq_nonneg _), hc2]
  have hv : (c ^ 2 * g.inner x T T) • c • N - (c ^ 2 * g.inner x T N) • c • T =
      c ^ 3 • (g.inner x T T • N - g.inner x T N • T) := by
    simp only [smul_sub, smul_smul]
    congr 2 <;> ring
  rw [hv, smul_smul]
  congr 1
  have hc0 : c ≠ 0 := hc.ne'
  have : c * Real.sqrt (g.inner x T T) * (c ^ 2 * tangentTwoJacobian g T N) =
      c ^ 3 * (Real.sqrt (g.inner x T T) * tangentTwoJacobian g T N) := by ring
  rw [this, mul_inv]
  field_simp


theorem inwardConormalWithin_comp_smul_of_partialWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {F : ℂ → M} {H H' : Set ℂ} {c : ℝ}
    (hc : 0 < c) {z : ℂ}
    (h1 : (partialWithin (E := E) (F ∘ fun w : ℂ => c • w) H' z 1 : E) =
      c • (partialWithin (E := E) F H (c • z) 1 : E))
    (hI : (partialWithin (E := E) (F ∘ fun w : ℂ => c • w) H' z Complex.I : E) =
      c • (partialWithin (E := E) F H (c • z) Complex.I : E)) :
    (inwardConormalWithin g (F ∘ fun w : ℂ => c • w) H' z : E) =
      (inwardConormalWithin g F H (c • z) : E) := by
  unfold inwardConormalWithin gramWithin densityWithin
  rw [h1, hI]
  exact conormal_scaling_formula g (F (c • z))
    (partialWithin (E := E) F H (c • z) 1)
    (partialWithin (E := E) F H (c • z) Complex.I) hc

theorem inwardConormalWithin_comp_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {F : ℂ → M} {H : Set ℂ} {c : ℝ}
    (hc : 0 < c) {z : ℂ}
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (c • z))
    (hU : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) (c⁻¹ • H) z) :
    (inwardConormalWithin g (F ∘ fun w : ℂ => c • w) (c⁻¹ • H) z : E) =
      (inwardConormalWithin g F H (c • z) : E) := by
  let φ : ℂ → ℂ := c • (id : ℂ → ℂ)
  have hmaps : c⁻¹ • H ⊆ φ ⁻¹' H := by
    intro w hw
    change c • w ∈ H
    rw [Set.mem_smul_set] at hw
    obtain ⟨y, hy, hwy⟩ := hw
    rw [← hwy, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    exact hy
  have hφ : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c⁻¹ • H) z :=
    ((mdifferentiableAt_id (I := 𝓘(ℝ, ℂ)) (M := ℂ) (x := z)).const_smul c).mdifferentiableWithinAt
  have hφderiv : (show ℂ →L[ℝ] ℂ from
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c⁻¹ • H) z) =
      c • ContinuousLinearMap.id ℝ ℂ := by
    change (show TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (c • z) from
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c⁻¹ • H) z) =
      c • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z)
    exact ((hasMFDerivWithinAt_id (I := 𝓘(ℝ, ℂ)) (s := c⁻¹ • H) z).const_smul c).mfderivWithin hU
  have hcomp := mfderivWithin_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E))
    (f := φ) (g := F) (s := c⁻¹ • H) (u := H) (x := z) hF hφ hmaps hU
  have h1 : (partialWithin (E := E) (F ∘ φ) (c⁻¹ • H) z 1 : E) =
      c • (partialWithin (E := E) F H (c • z) 1 : E) := by
    unfold partialWithin
    rw [hcomp]
    change (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (c • z))
      ((show ℂ →L[ℝ] ℂ from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c⁻¹ • H) z) 1) =
      c • (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (c • z)) 1
    rw [hφderiv]
    change (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (c • z))
      (c • (1 : ℂ)) = c • (show ℂ →L[ℝ] E from
        mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (c • z)) 1
    rw [map_smul]
  have hI : (partialWithin (E := E) (F ∘ φ) (c⁻¹ • H) z Complex.I : E) =
      c • (partialWithin (E := E) F H (c • z) Complex.I : E) := by
    unfold partialWithin
    rw [hcomp]
    change (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (c • z))
      ((show ℂ →L[ℝ] ℂ from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c⁻¹ • H) z) Complex.I) =
      c • (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (c • z)) Complex.I
    rw [hφderiv]
    change (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (c • z))
      (c • Complex.I) = c • (show ℂ →L[ℝ] E from
        mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H (c • z)) Complex.I
    rw [map_smul]
  exact inwardConormalWithin_comp_smul_of_partialWithin g hc h1 hI

end DifferentialGeometry.Geometry

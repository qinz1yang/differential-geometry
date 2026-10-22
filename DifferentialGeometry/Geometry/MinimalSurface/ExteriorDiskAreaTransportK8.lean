import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
import DifferentialGeometry.Geometry.Measure.Area.Manifold
import DifferentialGeometry.Geometry.Measure.Area.Riemannian

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set MeasureTheory Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M₁ M₂ : Type*}
  [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold 𝓘(ℝ, E) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E M₂] [IsManifold 𝓘(ℝ, E) ∞ M₂]

theorem riemannianAreaDensity_map_le_K8
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ, E) M₁) (g₂ : SmoothRiemannianMetric 𝓘(ℝ, E) M₂)
    {U : ℂ → M₁} {φ : M₁ → M₂} {z : ℂ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (U z)) {c : ℝ} (hc : 0 < c)
    (hmetric : ∀ w : TangentSpace 𝓘(ℝ, E) (U z),
      g₂.inner (φ (U z)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (U z) w)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (U z) w) ≤ c * g₁.inner (U z) w w) :
    riemannianAreaDensity g₂ (φ ∘ U) z ≤ c * riemannianAreaDensity g₁ U z := by
  unfold riemannianAreaDensity
  rw [mfderiv_comp z hφ hU]
  have h := tangentTwoJacobian_le_of_combinations g₁ g₂
    (v := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (1 : ℂ)) (w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z Complex.I)
    (v' := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (U z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (1 : ℂ)))
    (w' := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (U z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z Complex.I))
    (L := Real.sqrt c) (Real.sqrt_nonneg c) (fun a b => by
      rw [← Real.sqrt_mul hc.le]
      apply Real.sqrt_le_sqrt
      have h1 := hmetric (a • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (1 : ℂ) +
        b • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z Complex.I)
      simpa only [map_add, map_smul] using h1)
  rw [Real.sq_sqrt hc.le] at h
  exact h

theorem riemannianDiskArea_map_le_K8
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ, E) M₁) (g₂ : SmoothRiemannianMetric 𝓘(ℝ, E) M₂)
    {u : C(closedDisk, M₁)} {U : ℂ → M₁} (hU : SmoothDiskExtension (E := E) u U)
    {φ : M₁ → M₂} {V : Set M₁} (hV : IsOpen V) (hrange : range u ⊆ V)
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ V)
    {S : Set M₁} (hS : range u ⊆ S) {c : ℝ} (hc : 0 < c)
    (hmetric : ∀ p ∈ S, ∀ w : TangentSpace 𝓘(ℝ, E) p,
      g₂.inner (φ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) ≤
        c * g₁.inner p w w)
    (v : C(closedDisk, M₂)) (hv : ∀ z, v z = φ (u z)) :
    riemannianDiskArea g₂ v ≤ c * riemannianDiskArea g₁ u := by
  obtain ⟨heq, N, hN, hDN, hUN⟩ := hU
  have hv' : ∀ z : closedDisk, (φ ∘ U) z = v z := fun z => by
    rw [hv z, Function.comp_apply, heq z]
  have hUz : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, U z ∈ range u := fun z hz => by
    rw [heq ⟨z, hz⟩]
    exact ⟨⟨z, hz⟩, rfl⟩
  have hN' : IsOpen (N ∩ U ⁻¹' V) := hUN.continuousOn.isOpen_inter_preimage hN hV
  have hDN' : Metric.closedBall (0 : ℂ) 1 ⊆ N ∩ U ⁻¹' V := fun z hz =>
    ⟨hDN hz, hrange (hUz z hz)⟩
  have hφU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (φ ∘ U) (N ∩ U ⁻¹' V) :=
    hφ.comp (hUN.mono inter_subset_left) (fun z hz => hz.2)
  rw [riemannianDiskArea_eq_of_extension g₂ v (φ ∘ U) hv',
    riemannianDiskArea_eq_of_extension g₁ u U heq]
  unfold riemannianArea
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    (integrableOn_riemannianAreaDensity_of_contMDiffOn g₂ hN' (hφU.of_le (by simp))
      (isCompact_closedBall (0 : ℂ) 1) hDN')
    ((integrableOn_riemannianAreaDensity_of_contMDiffOn g₁ hN (hUN.of_le (by simp))
      (isCompact_closedBall (0 : ℂ) 1) hDN).const_mul c)
    measurableSet_closedBall (fun z hz => ?_)
  have hUd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z :=
    (hUN.mdifferentiableOn (by simp)).mdifferentiableAt (hN.mem_nhds (hDN hz))
  have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (U z) :=
    (hφ.mdifferentiableOn (by simp)).mdifferentiableAt (hV.mem_nhds (hrange (hUz z hz)))
  exact riemannianAreaDensity_map_le_K8 g₁ g₂ hUd hφd hc (hmetric _ (hS (hUz z hz)))

theorem riemannianDiskArea_map_le_exp_K8
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ, E) M₁) (g₂ : SmoothRiemannianMetric 𝓘(ℝ, E) M₂)
    {u : C(closedDisk, M₁)} {U : ℂ → M₁} (hU : SmoothDiskExtension (E := E) u U)
    {φ : M₁ → M₂} {V : Set M₁} (hV : IsOpen V) (hrange : range u ⊆ V)
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ V)
    {S : Set M₁} (hS : range u ⊆ S) (ε : ℝ)
    (hmetric : ∀ p ∈ S, ∀ w : TangentSpace 𝓘(ℝ, E) p,
      g₂.inner (φ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) ≤
        Real.exp (2 * ε) * g₁.inner p w w)
    (v : C(closedDisk, M₂)) (hv : ∀ z, v z = φ (u z)) :
    riemannianDiskArea g₂ v ≤ Real.exp (2 * ε) * riemannianDiskArea g₁ u :=
  riemannianDiskArea_map_le_K8 g₁ g₂ hU hV hrange hφ hS (Real.exp_pos _) hmetric v hv

end DifferentialGeometry.Geometry

end

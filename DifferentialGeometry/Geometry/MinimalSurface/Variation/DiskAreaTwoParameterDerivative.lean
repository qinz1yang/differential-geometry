module

public import DifferentialGeometry.Geometry.Metric.Family.Stationary
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskFirstVariation

public section

set_option autoImplicit false
noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

theorem SmoothDiskExtension.hasDerivAt_area_two_parameter
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : Analysis.TimeInterval.RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) (hT₀ : t₀ ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z)
    (hharm : ∀ z ∈ Metric.ball 0 1, diskMapTension (G t₀) U z = 0) :
    let W := fun q => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) t₀ 1
    let b := fun θ => (G t₀).inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
      (diskMapInwardConormal (G t₀) U (circleMap 0 1 θ)) *
        Real.sqrt (diskMapConformalCoefficient (G t₀) U (circleMap 0 1 θ))
    let m := ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z
    let f := ∫ θ in -Real.pi..Real.pi, b θ
    HasDerivAt (fun t => riemannianDiskArea (G t) u) m t₀ ∧
      HasDerivAt (fun s => riemannianDiskArea (G t₀)
        ((⟨Φ s, (Φ s).contMDiff.continuous⟩ : C(M, M)).comp u)) (-f) t₀ ∧
      HasDerivAt (fun t => riemannianDiskArea (G t)
        ((⟨Φ t, (Φ t).contMDiff.continuous⟩ : C(M, M)).comp u)) (m - f) t₀ := by
  intro W b m f
  have h1 := (hu.hasDerivAt_area_metric hG ht₀ hconf).2
  have h3 := (hu.hasDerivAt_area_isotopy_flux hG ht₀ hT hT₀ hΦ hΦ₀ hconf hharm).2.2
  have hi : t₀ ∈ Ioo (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
  let D' := Analysis.TimeInterval.RealTimeInterval.openInterval (t₀ - 1) (t₀ + 1) t₀ hi
  have hD' : D'.regular ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds hi
  have h2 := (hu.hasDerivAt_area_isotopy_flux (D := D') (G := fun _ => G t₀)
    (DifferentialGeometry.Geometry.Metric.Family.metricFamilySmoothOn_stationary (G t₀) D') hD' hT hT₀ hΦ hΦ₀ hconf hharm).2.2
  have hzero : (∫ z in Metric.closedBall (0 : ℂ) 1,
      diskMapMetricVariationDensity (fun _ => G t₀) t₀ U z) = 0 := by
    simp [diskMapMetricVariationDensity]
  rw [hzero, zero_sub] at h2
  exact ⟨h1, h2, h3⟩

theorem eventually_right_lt_of_hasDerivAt_lt {f : ℝ → ℝ} {d b t₀ : ℝ}
    (hf : HasDerivAt f d t₀) (hdb : d < b) :
    ∀ᶠ s in 𝓝[>] t₀, f s < f t₀ + b * (s - t₀) := by
  have hlo := (hasDerivAt_iff_isLittleO.mp hf).def (show 0 < (b - d) / 2 by linarith)
  filter_upwards [nhdsWithin_le_nhds hlo, self_mem_nhdsWithin] with s hs hts
  have hts' : t₀ < s := hts
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos (sub_pos.mpr hts')] at hs
  have := (abs_le.mp hs).2
  nlinarith [sub_pos.mpr hts']

theorem SmoothDiskExtension.area_two_parameter_right_upper
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : Analysis.TimeInterval.RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) (hT₀ : t₀ ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z)
    (hharm : ∀ z ∈ Metric.ball 0 1, diskMapTension (G t₀) U z = 0) {b : ℝ}
    (hb : (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z) -
      (∫ θ in -Real.pi..Real.pi,
        (G t₀).inner (U (circleMap 0 1 θ))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U (circleMap 0 1 θ))) t₀ 1)
          (diskMapInwardConormal (G t₀) U (circleMap 0 1 θ)) *
            Real.sqrt (diskMapConformalCoefficient (G t₀) U (circleMap 0 1 θ))) < b) :
    ∀ᶠ s in 𝓝[>] t₀, riemannianDiskArea (G s)
        ((⟨Φ s, (Φ s).contMDiff.continuous⟩ : C(M, M)).comp u) <
      riemannianDiskArea (G t₀) ((⟨Φ t₀, (Φ t₀).contMDiff.continuous⟩ : C(M, M)).comp u) +
        b * (s - t₀) :=
  eventually_right_lt_of_hasDerivAt_lt
    (hu.hasDerivAt_area_two_parameter hG ht₀ hT hT₀ hΦ hΦ₀ hconf hharm).2.2 hb

end DifferentialGeometry.Geometry

module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.MinimalSurface.SurvivorConfinement
public import DifferentialGeometry.Geometry.MinimalSurface.NeckExclusion
public import DifferentialGeometry.Geometry.Metric.Distance.DiskDistanceScaling

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

private theorem confined_of_neck_bands_of_intrinsic_radius_bound (g' : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {v : C(closedDisk, X)} (hv : DiskSmoothInterior (E := E) v)
    (hIMS05 : ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        MinimalSurface.diskEDist g' v z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, MinimalSurface.diskEDist g' v z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, MinimalSurface.diskEDist g' v z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, 1 / 2 ≤ metricScalarAt g' (diskExtension v w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))))
    {ι : Type*} (N : ι → Set X) (Z : ι → X → ℝ) (hN : ∀ b, IsOpen (N b))
    (hZ : ∀ b, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (Z b) (N b))
    (hcl : ∀ b, closure {p : X | p ∈ N b ∧ |Z b p| < 20} ⊆ N b)
    (hdz : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Z b) p w) ^ 2 ≤ 4 * g'.inner p w w)
    (hR : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → 1 / 2 ≤ metricScalarAt g' p)
    {γ : freeLoop X} (htr : DiskWeakJordanTrace γ v)
    (hγband : ∀ b θ, γ θ ∉ closure {p : X | p ∈ N b ∧ |Z b p| < 20})
    {Us V K₀ : Set X} (hUs : IsOpen Us) (hV : IsOpen V) (hUV : Disjoint Us V)
    (hsep : ∀ x, (∀ b, ¬ (x ∈ N b ∧ Z b x = 0)) → x ∈ Us ∪ V) (hUK : Us ⊆ K₀)
    (hγ : ∀ θ, γ θ ∈ Us) : range v ⊆ K₀ :=
  MinimalSurface.confined_in_survivor_of_neck_exclusion v N Z hUs hV hUV hsep hUK hγ htr fun b =>
    MinimalSurface.not_mem_middle_sphere_of_stability_bound g' hv (hN b) (hZ b) (hcl b) (hdz b) (hR b)
      (DifferentialGeometry.Geometry.diskTrace_not_mem_of_weakTrace htr (hγband b)) hIMS05

theorem confined_of_neck_bands_of_scaled_metric_and_intrinsic_radius_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) X) (c : ℝ) (hc : 0 < c)
    {v : C(closedDisk, X)} (hv : DiskSmoothInterior (E := E) v)
    (hg : ∀ σ : ℝ, 0 < σ → ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        MinimalSurface.diskEDist g v z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, MinimalSurface.diskEDist g v z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, MinimalSurface.diskEDist g v z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension v w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ)))
    {ι : Type*} (N : ι → Set X) (Z : ι → X → ℝ) (hN : ∀ b, IsOpen (N b))
    (hZ : ∀ b, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (Z b) (N b))
    (hcl : ∀ b, closure {p : X | p ∈ N b ∧ |Z b p| < 20} ⊆ N b)
    (hdz : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Z b) p w) ^ 2 ≤
        4 * (scaleMetric c hc g).inner p w w)
    (hR : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → 1 / 2 ≤ metricScalarAt (scaleMetric c hc g) p)
    {γ : freeLoop X} (htr : DiskWeakJordanTrace γ v)
    (hγband : ∀ b θ, γ θ ∉ closure {p : X | p ∈ N b ∧ |Z b p| < 20})
    {Us V K₀ : Set X} (hUs : IsOpen Us) (hV : IsOpen V) (hUV : Disjoint Us V)
    (hsep : ∀ x, (∀ b, ¬ (x ∈ N b ∧ Z b x = 0)) → x ∈ Us ∪ V) (hUK : Us ⊆ K₀)
    (hγ : ∀ θ, γ θ ∈ Us) : range v ⊆ K₀ :=
  confined_of_neck_bands_of_intrinsic_radius_bound (scaleMetric c hc g) hv
    (Metric.radius_bound_scale c hc g hg (σ := 1 / 2) (by norm_num)) N Z hN hZ hcl hdz hR
    htr hγband hUs hV hUV hsep hUK hγ

end DifferentialGeometry.RicciFlow.LongTime

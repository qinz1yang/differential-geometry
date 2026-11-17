module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurvivorConfinement
public import DifferentialGeometry.Geometry.MinimalSurface.DiskConformal
public import DifferentialGeometry.Geometry.MinimalSurface.NeckExclusion

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem diskTrace_not_mem_of_weakTrace {Y : Type*} [TopologicalSpace Y] {γ : freeLoop Y}
    {v : C(closedDisk, Y)} (htr : DiskWeakJordanTrace γ v) {B : Set Y} (hγ : ∀ θ, γ θ ∉ B)
    (θ : loopCircle) : diskTrace v θ ∉ B := by
  obtain ⟨σ, -, hσ⟩ := htr
  have h : diskTrace v θ = γ (σ θ) := congrArg (fun c : freeLoop Y => c θ) hσ
  rw [h]
  exact hγ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

private theorem confined_of_neck_bands (g : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {U : TopologicalSpace.Opens X} (G : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    {γU : freeLoop U} {q : C(closedDisk, U)} (hMor : IsMorreyDisk G γU q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y)
    (hlam : ∀ (d : ℂ → ℝ≥0∞) (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      0 < (1 / 2 : ℝ) → d z₀ = 0 →
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, d y ≤ d x +
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (diskConformalFactor g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) (x + t • (y - x))) *
            ‖y - x‖)) →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ d z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, d z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, d z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, 1 / 2 ≤ metricScalarAt g (diskExtension
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))))
    {ι : Type*} (N : ι → Set X) (Z : ι → X → ℝ) (hN : ∀ b, IsOpen (N b))
    (hZ : ∀ b, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (Z b) (N b))
    (hcl : ∀ b, closure {p : X | p ∈ N b ∧ |Z b p| < 20} ⊆ N b)
    (hdz : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Z b) p w) ^ 2 ≤ 4 * g.inner p w w)
    (hR : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → 1 / 2 ≤ metricScalarAt g p)
    {γ : freeLoop X} (htr : DiskWeakJordanTrace γ
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q))
    (hγband : ∀ b θ, γ θ ∉ closure {p : X | p ∈ N b ∧ |Z b p| < 20})
    {Us V K₀ : Set X} (hUs : IsOpen Us) (hV : IsOpen V) (hUV : Disjoint Us V)
    (hsep : ∀ x, (∀ b, ¬ (x ∈ N b ∧ Z b x = 0)) → x ∈ Us ∪ V) (hUK : Us ⊆ K₀)
    (hγ : ∀ θ, γ θ ∈ Us) :
    range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ⊆ K₀ :=
  disk_range_subset_of_neck_exclusion g G hMor hloc hlam N Z
    (fun b h => not_mem_middle_sphere_of_stability_bound g
      (diskSmoothInterior_comp_val hMor.smoothInterior) (hN b) (hZ b) (hcl b) (hdz b) (hR b)
      (diskTrace_not_mem_of_weakTrace htr (hγband b)) h)
    hUs hV hUV hsep hUK hγ htr

private theorem hconf_of_neck_bands (g : SmoothRiemannianMetric 𝓘(ℝ, E) X) (γ : freeLoop X)
    (W : Set X)
    (hlamP : ∀ (U : TopologicalSpace.Opens X) (G : SmoothRiemannianMetric 𝓘(ℝ, E) U)
      (γU : freeLoop U) (q : C(closedDisk, U)),
      IsSmoothEmbeddedLoop (E := E) γU → IsMorreyDisk G γU q →
      (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y) →
      DiskWeakJordanTrace γ ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) →
      range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ⊆ W →
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z ∈ interior W) →
      (∀ Q : ℂ → U, SmoothDiskExtension (E := E) q Q →
        ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z)) →
      ∀ (d : ℂ → ℝ≥0∞) (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
        0 < (1 / 2 : ℝ) → d z₀ = 0 →
        (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, d y ≤ d x +
          ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (diskConformalFactor g
            ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) (x + t • (y - x))) *
              ‖y - x‖)) →
        IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ d z ≤ ENNReal.ofReal r} →
        (∃ z ∈ Metric.ball (0 : ℂ) 1, d z = ENNReal.ofReal r) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, d z ≤ ENNReal.ofReal r →
          ∀ᶠ w in 𝓝 z, 1 / 2 ≤ metricScalarAt g (diskExtension
            ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) w)) →
        r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))))
    {ι : Type*} (N : ι → Set X) (Z : ι → X → ℝ) (hN : ∀ b, IsOpen (N b))
    (hZ : ∀ b, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (Z b) (N b))
    (hcl : ∀ b, closure {p : X | p ∈ N b ∧ |Z b p| < 20} ⊆ N b)
    (hdz : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Z b) p w) ^ 2 ≤ 4 * g.inner p w w)
    (hR : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → 1 / 2 ≤ metricScalarAt g p)
    (hγband : ∀ b θ, γ θ ∉ closure {p : X | p ∈ N b ∧ |Z b p| < 20})
    {Us V K₀ : Set X} (hUs : IsOpen Us) (hV : IsOpen V) (hUV : Disjoint Us V)
    (hsep : ∀ x, (∀ b, ¬ (x ∈ N b ∧ Z b x = 0)) → x ∈ Us ∪ V) (hUK : Us ⊆ K₀)
    (hγ : ∀ θ, γ θ ∈ Us) :
    ∀ (U : TopologicalSpace.Opens X) (G : SmoothRiemannianMetric 𝓘(ℝ, E) U)
      (γU : freeLoop U) (q : C(closedDisk, U)),
      IsSmoothEmbeddedLoop (E := E) γU → IsMorreyDisk G γU q →
      (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y) →
      DiskWeakJordanTrace γ ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) →
      range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ⊆ W →
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z ∈ interior W) →
      (∀ Q : ℂ → U, SmoothDiskExtension (E := E) q Q →
        ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z)) →
      range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ⊆ K₀ :=
  fun U G γU q hsm hMor hloc htr hW hint himm =>
    confined_of_neck_bands g G hMor hloc (hlamP U G γU q hsm hMor hloc htr hW hint himm)
      N Z hN hZ hcl hdz hR htr hγband hUs hV hUV hsep hUK hγ

universe u

variable {P : OrientedThreeStage.{u}} {g₀ : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g₀} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

end DifferentialGeometry.RicciFlow.LongTime

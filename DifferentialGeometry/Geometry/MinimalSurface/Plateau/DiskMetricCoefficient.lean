module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.Connection.SourceSectionPairing
public import DifferentialGeometry.Geometry.Metric.SourceTangentSmooth
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential
public import DifferentialGeometry.Analysis.InnerProductSpace.ConformalLinearMap

@[expose] public section

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def diskMapConformalCoefficient (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z : ℂ) : ℝ :=
  g.inner (U z) (diskMapPartial U z 1) (diskMapPartial U z 1)

theorem DiskMapConformalAt.inner_partials
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {U : ℂ → M} {z : ℂ}
    (h : DiskMapConformalAt g U z) (v w : ℂ) :
    g.inner (U z) (diskMapPartial U z v) (diskMapPartial U z w) =
      diskMapConformalCoefficient g U z * inner ℝ v w := by
  let A : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (U z) :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z
  have hsymm : ∀ X Y : TangentSpace 𝓘(ℝ, E) (U z),
      g.inner (U z) X Y = g.inner (U z) Y X :=
    fun X Y => g.symm (U z) X Y
  have horth : g.inner (U z) (A 1) (A Complex.I) = 0 := by
    change g.inner (U z) (diskMapPartial U z 1) (diskMapPartial U z Complex.I) = 0
    exact h.1
  have hdiag : g.inner (U z) (A 1) (A 1) =
      g.inner (U z) (A Complex.I) (A Complex.I) := by
    change g.inner (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) =
      g.inner (U z) (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)
    exact h.2
  have hlam0 : g.inner (U z) (A 1) (A 1) =
      g.inner (U z) (A 1) (A 1) := rfl
  have hmain :=
    @DifferentialGeometry.Analysis.InnerProductSpace.bilin_map_map_of_conformal_of_symm
      (TangentSpace 𝓘(ℝ, E) (U z)) _ _ (g.inner (U z)) hsymm A
      (g.inner (U z) (A 1) (A 1)) horth hdiag hlam0 v w
  change g.inner (U z) (A v) (A w) =
    g.inner (U z) (A 1) (A 1) * inner ℝ v w
  exact hmain

theorem diskMapConformalCoefficient_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z : ℂ) : 0 ≤ diskMapConformalCoefficient g U z := by
  by_cases h : diskMapPartial (E := E) U z 1 = 0
  · simp [diskMapConformalCoefficient, h]
  · exact (g.pos (U z) (diskMapPartial U z 1) h).le

theorem DiskMapConformalAt.coefficient_eq_energy
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {U : ℂ → M} {z : ℂ}
    (h : DiskMapConformalAt g U z) :
    diskMapConformalCoefficient g U z = diskMapEnergyDensity g U z := by
  unfold diskMapConformalCoefficient diskMapEnergyDensity
  rw [← h.2]
  ring

theorem DiskMapConformalAt.coefficient_eq_zero_iff
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {U : ℂ → M} {z : ℂ}
    (h : DiskMapConformalAt g U z) :
    diskMapConformalCoefficient g U z = 0 ↔ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z = 0 := by
  constructor
  · intro ha
    have h1 : diskMapPartial (E := E) U z 1 = 0 := by
      by_contra hv
      have hp := g.pos (U z) (diskMapPartial U z 1) hv
      change 0 < diskMapConformalCoefficient g U z at hp
      linarith
    have hI : diskMapPartial (E := E) U z Complex.I = 0 := by
      by_contra hv
      have hp := g.pos (U z) (diskMapPartial U z Complex.I) hv
      rw [← h.2] at hp
      change 0 < diskMapConformalCoefficient g U z at hp
      linarith
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    change diskMapPartial U z v = 0
    rw [hv]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (v.re • (1 : ℂ) + v.im • Complex.I) = 0
    erw [map_add, map_smul, map_smul]
    change v.re • diskMapPartial U z 1 + v.im • diskMapPartial U z Complex.I = 0
    rw [h1, hI, smul_zero, smul_zero, add_zero]
  · intro hd
    unfold diskMapConformalCoefficient diskMapPartial
    rw [hd]
    change g.inner (U z) (0 : TangentSpace 𝓘(ℝ, E) (U z)) 0 = 0
    simp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem contDiffOn_diskMapMetricPairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) (v w : ℂ) :
    ContDiffOn ℝ ∞ (fun z => g.inner (U z) (diskMapPartial U z v) (diskMapPartial U z w)) s := by
  exact contDiffOn_sourceSectionPairing g hU
    (contMDiffOn_source_partial hs hU (by simp) v)
    (contMDiffOn_source_partial hs hU (by simp) w)

theorem contDiffOn_diskMapConformalCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) :
    ContDiffOn ℝ ∞ (diskMapConformalCoefficient g U) s :=
  contDiffOn_diskMapMetricPairing g hs hU 1 1

end DifferentialGeometry.Geometry

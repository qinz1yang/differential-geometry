import DifferentialGeometry.Analysis.Elliptic.HarmonicMap.AnalyticRegularityF3C
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionNodalF4AModel
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.SheetCoincidenceDiskR3B
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Collision.Nodal

set_option autoImplicit false

noncomputable section

open Set Filter Manifold Metric
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Analytic

universe u

section Pred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

end Pred

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

open DifferentialGeometry.Analysis.Elliptic.HarmonicMap DifferentialGeometry.Topology in
theorem pairwise_nodal_smooth_of_morrey_disk [T2Space M] (hd3 : Module.finrank ℝ E = 3)
    {P : Set M} (hPo : IsOpen P) {𝒜 : Set (OpenPartialHomeomorph M E)}
    (h𝒜 : IsAnalyticCompatibleAtlas P 𝒜) {G : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : IsAnalyticMetricOn 𝒜 P G) {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk G γ u) (hcgp : coincidentGermPairs (u : closedDisk → M) = ∅)
    (hrank : ∀ z ∈ ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z))
    (hP : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ P) :
    ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, z ≠ w → diskExtension u z = diskExtension u w →
      IsCollisionNodalSm (E := E) (diskExtension u) z w :=
  pairwise_nodal_smooth_of_analytic_morrey hd3 hPo h𝒜 hu.smoothInterior hu.conformal hu.harmonic
    hrank hP (fun e he => morrey_disk_analytic hPo h𝒜 hG hu e he)
    (fun V₁ V₂ h₁ h₂ hne hdisj hV₁ hV₂ hi₁ hi₂ hsub =>
      no_open_sheet_inclusion_of_coincidentGermPairs_eq_empty hcgp
        ⟨V₁, V₂, h₁, h₂, hne, hdisj, hV₁, hV₂, hi₁, hi₂, hsub⟩)

open DifferentialGeometry.Analysis.Elliptic.HarmonicMap DifferentialGeometry.Topology in
theorem pairwise_nodal_of_morrey_disk [T2Space M] (hd3 : Module.finrank ℝ E = 3)
    {P : Set M} (hPo : IsOpen P) {𝒜 : Set (OpenPartialHomeomorph M E)}
    (h𝒜 : IsAnalyticCompatibleAtlas P 𝒜) {G : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : IsAnalyticMetricOn 𝒜 P G) {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk G γ u) (hcgp : coincidentGermPairs (u : closedDisk → M) = ∅)
    (hrank : ∀ z ∈ ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z))
    (hP : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ P) :
    ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, z ≠ w → diskExtension u z = diskExtension u w →
      IsCollisionNodalHalfOpen (E := E) (diskExtension u) z w := fun z hz w hw hzw h =>
  (pairwise_nodal_smooth_of_morrey_disk hd3 hPo h𝒜 hG hu hcgp hrank hP z hz w hw hzw h).toCollisionNodal

end DifferentialGeometry.Geometry

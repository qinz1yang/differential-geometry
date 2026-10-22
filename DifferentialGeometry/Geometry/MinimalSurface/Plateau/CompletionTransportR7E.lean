import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmoothAT
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDiskCriterion
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricLocality_GB

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem minimality_transport_of_completion_R7E (G Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {C₀ : Set M} (hagree : ∀ x ∈ C₀, Ghat.inner x = G.inner x) {Γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk Ghat Γ u) (huC : Set.range u ⊆ C₀)
    (hcomp : ∀ v : C(closedDisk, M), DiskWeakJordanTrace Γ v →
      (∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
      ∃ w : C(closedDisk, M), Set.range w ⊆ C₀ ∧ DiskWeakJordanTrace Γ w ∧
        (∃ L : ℝ≥0, ∀ z z', riemannianEDistOf Ghat (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z') ∧
        riemannianDiskArea G w ≤ riemannianDiskArea G v)
    (v : C(closedDisk, M)) (hv : DiskWeakJordanTrace Γ v)
    (hvL : ∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) :
    riemannianDiskArea G u ≤ riemannianDiskArea G v := by
  obtain ⟨w, hwC, hwt, hwL, hwA⟩ := hcomp v hv hvL
  have h1 : riemannianDiskArea G u = riemannianDiskArea Ghat u :=
    riemannianDiskArea_congr_inner_AT fun z => (hagree _ (huC ⟨z, rfl⟩)).symm
  have h2 : riemannianDiskArea Ghat w = riemannianDiskArea G w :=
    riemannianDiskArea_congr_inner_AT fun z => hagree _ (hwC ⟨z, rfl⟩)
  calc riemannianDiskArea G u = riemannianDiskArea Ghat u := h1
    _ ≤ riemannianDiskArea Ghat w := hu.minimizesLipschitz _ hwt hwL
    _ = riemannianDiskArea G w := h2
    _ ≤ riemannianDiskArea G v := hwA

theorem minimality_transport_of_retraction_R7E (G Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {C₀ : Set M} (hagree : ∀ x ∈ C₀, Ghat.inner x = G.inner x) {Γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk Ghat Γ u) (huC : Set.range u ⊆ C₀)
    (r : C(M, M))
    (hr : ∀ v : C(closedDisk, M), DiskWeakJordanTrace Γ v →
        (∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
        Set.range (r.comp v) ⊆ C₀ ∧ DiskWeakJordanTrace Γ (r.comp v) ∧
        (∃ L : ℝ≥0, ∀ z w,
          riemannianEDistOf Ghat (r.comp v z) (r.comp v w) ≤ (L : ℝ≥0∞) * edist z w) ∧
        riemannianDiskArea G (r.comp v) ≤ riemannianDiskArea G v) :
    ∀ v : C(closedDisk, M), DiskWeakJordanTrace Γ v →
      (∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
      riemannianDiskArea G u ≤ riemannianDiskArea G v :=
  minimality_transport_of_completion_R7E G Ghat hagree hu huC
    (fun v hv hvL => ⟨r.comp v, hr v hv hvL⟩)

theorem isMorreyDisk_of_completion_R7E (G Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {C₀ : Set M} (hagree : ∀ x ∈ C₀, Ghat.inner x = G.inner x) {Γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk Ghat Γ u) (huC : Set.range u ⊆ C₀)
    (hgerm : ∀ z : closedDisk, ∀ᶠ y in 𝓝 (u z), Ghat.inner y = G.inner y)
    (hcomp : ∀ v : C(closedDisk, M), DiskWeakJordanTrace Γ v →
      (∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
      ∃ w : C(closedDisk, M), Set.range w ⊆ C₀ ∧ DiskWeakJordanTrace Γ w ∧
        (∃ L : ℝ≥0, ∀ z z', riemannianEDistOf Ghat (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z') ∧
        riemannianDiskArea G w ≤ riemannianDiskArea G v) :
    IsMorreyDisk G Γ u := by
  have hpt : ∀ z : ℂ, ∀ v w : TangentSpace 𝓘(ℝ, E) (diskExtension u z),
      Ghat.inner (diskExtension u z) v w = G.inner (diskExtension u z) v w := by
    intro z v w
    have h := (hgerm (diskRetraction z)).self_of_nhds
    change Ghat.inner (u (diskRetraction z)) v w = G.inner (u (diskRetraction z)) v w
    rw [h]
  have hnhds : ∀ z : ℂ, ∀ᶠ y in 𝓝 (diskExtension u z), ∀ v w : TangentSpace 𝓘(ℝ, E) y,
      Ghat.inner y v w = G.inner y v w := by
    intro z
    filter_upwards [hgerm (diskRetraction z)] with y hy v w
    rw [hy]
  have henergy : diskMapEnergyDensity Ghat (diskExtension u) =
      diskMapEnergyDensity G (diskExtension u) := by
    funext z
    unfold diskMapEnergyDensity
    rw [hpt z, hpt z]
  refine isMorreyDisk_of_minimizesLipschitz G hu.smoothInterior ?_ ?_ ?_ hu.trace ?_
  · intro z hz
    exact (diskMapConformalAt_congr_of_metric_GB Ghat G (hpt z)).mp (hu.conformal z hz)
  · intro z hz
    rw [← diskMapTension_congr_of_metric_eventuallyEq_GB Ghat G (hnhds z)]
    exact hu.harmonic z hz
  · rw [← henergy]
    exact hu.finiteEnergy
  · exact minimality_transport_of_completion_R7E G Ghat hagree hu huC hcomp

end DifferentialGeometry.Geometry

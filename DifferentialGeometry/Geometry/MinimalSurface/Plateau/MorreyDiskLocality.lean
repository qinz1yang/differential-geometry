module

public import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmooth
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricLocality

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def competitorTransport (G Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C₀ : Set M)
    (Γ : freeLoop M) : Prop :=
  ∀ v : C(closedDisk, M), DiskWeakJordanTrace Γ v →
    (∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
    ∃ w : C(closedDisk, M), Set.range w ⊆ C₀ ∧ DiskWeakJordanTrace Γ w ∧
      (∃ L : ℝ≥0, ∀ z z', riemannianEDistOf Ghat (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z') ∧
      riemannianDiskArea G w ≤ riemannianDiskArea G v

theorem minimality_transport_of_metric_eq_on
    (G Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) M) {C₀ : Set M}
    (hagree : ∀ x ∈ C₀, Ghat.inner x = G.inner x) {Γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk Ghat Γ u) (huC : Set.range u ⊆ C₀)
    (htransport : competitorTransport G Ghat C₀ Γ)
    (v : C(closedDisk, M)) (hv : DiskWeakJordanTrace Γ v)
    (hvL : ∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) :
    riemannianDiskArea G u ≤ riemannianDiskArea G v := by
  obtain ⟨w, hwC, hwt, hwL, hwA⟩ := htransport v hv hvL
  have h1 : riemannianDiskArea G u = riemannianDiskArea Ghat u :=
    riemannianDiskArea_congr_inner fun z => (hagree _ (huC ⟨z, rfl⟩)).symm
  have h2 : riemannianDiskArea Ghat w = riemannianDiskArea G w :=
    riemannianDiskArea_congr_inner fun z => hagree _ (hwC ⟨z, rfl⟩)
  calc riemannianDiskArea G u = riemannianDiskArea Ghat u := h1
    _ ≤ riemannianDiskArea Ghat w := hu.minimizesLipschitz _ hwt hwL
    _ = riemannianDiskArea G w := h2
    _ ≤ riemannianDiskArea G v := hwA

theorem isMorreyDisk_of_metric_eventuallyEq
    (G Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) M) {C₀ : Set M}
    (hagree : ∀ x ∈ C₀, Ghat.inner x = G.inner x) {Γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk Ghat Γ u) (huC : Set.range u ⊆ C₀)
    (hgerm : ∀ z : closedDisk, ∀ᶠ y in 𝓝 (u z), Ghat.inner y = G.inner y)
    (htransport : competitorTransport G Ghat C₀ Γ) :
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
    exact (diskMapConformalAt_congr_of_metric Ghat G (hpt z)).mp (hu.conformal z hz)
  · intro z hz
    rw [← diskMapTension_congr_of_metric_eventuallyEq Ghat G (hnhds z)]
    exact hu.harmonic z hz
  · rw [← henergy]
    exact hu.finiteEnergy
  · exact minimality_transport_of_metric_eq_on G Ghat hagree hu huC htransport

end DifferentialGeometry.Geometry

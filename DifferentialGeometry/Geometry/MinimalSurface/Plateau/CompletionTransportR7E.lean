import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmoothAT
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricLocality
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDiskLocality

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem minimality_transport_of_completion (G Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {C₀ : Set M} (hagree : ∀ x ∈ C₀, Ghat.inner x = G.inner x) {Γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk Ghat Γ u) (huC : Set.range u ⊆ C₀)
    (hcomp : ∀ v : C(closedDisk, M), DiskWeakJordanTrace Γ v →
      (∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
      ∃ w : C(closedDisk, M), Set.range w ⊆ C₀ ∧ DiskWeakJordanTrace Γ w ∧
        (∃ L : ℝ≥0, ∀ z z', riemannianEDistOf Ghat (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z') ∧
        riemannianDiskArea G w ≤ riemannianDiskArea G v)
    (v : C(closedDisk, M)) (hv : DiskWeakJordanTrace Γ v)
    (hvL : ∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) :
    riemannianDiskArea G u ≤ riemannianDiskArea G v :=
  minimality_transport_of_metric_eq_on G Ghat hagree hu huC
    (fun v hv hvL => hcomp v hv hvL) v hv hvL

theorem minimality_transport_of_retraction (G Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) M)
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
  minimality_transport_of_completion G Ghat hagree hu huC
    (fun v hv hvL => ⟨r.comp v, hr v hv hvL⟩)

theorem isMorreyDisk_of_completion (G Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {C₀ : Set M} (hagree : ∀ x ∈ C₀, Ghat.inner x = G.inner x) {Γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk Ghat Γ u) (huC : Set.range u ⊆ C₀)
    (hgerm : ∀ z : closedDisk, ∀ᶠ y in 𝓝 (u z), Ghat.inner y = G.inner y)
    (hcomp : ∀ v : C(closedDisk, M), DiskWeakJordanTrace Γ v →
      (∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
      ∃ w : C(closedDisk, M), Set.range w ⊆ C₀ ∧ DiskWeakJordanTrace Γ w ∧
        (∃ L : ℝ≥0, ∀ z z', riemannianEDistOf Ghat (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z') ∧
        riemannianDiskArea G w ≤ riemannianDiskArea G v) :
    IsMorreyDisk G Γ u :=
  isMorreyDisk_of_metric_eventuallyEq G Ghat hagree hu huC hgerm
    (fun v hv hvL => hcomp v hv hvL)

end DifferentialGeometry.Geometry

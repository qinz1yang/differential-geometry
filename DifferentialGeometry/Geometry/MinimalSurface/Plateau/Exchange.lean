module

public import DifferentialGeometry.Geometry.Metric.Bilipschitz
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CorneredReplacement
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_minimal_exchange
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) {Uext : ℂ → M} (hUext : SmoothDiskExtension (E := E) u Uext)
    {K₁ K₂ : Set ℂ} (hK₂ : IsCompact K₂)
    (hinside₁ : K₁ ⊆ Metric.ball (0 : ℂ) 1) (hinside₂ : K₂ ⊆ Metric.ball (0 : ℂ) 1)
    (hnull₁ : volume (frontier K₁) = 0) (hnull₂ : volume (frontier K₂) = 0)
    {B : ℂ → ℂ} (hB : BilipschitzOn B K₂) (hBK : BijOn B K₂ K₁)
    (hBfr : BijOn B (frontier K₂) (frontier K₁))
    (hboundary : ∀ z ∈ frontier K₂, diskExtension u (B z) = diskExtension u z)
    {W : Set M} (huW : Set.range u ⊆ W) :
    riemannianArea g (diskExtension u) K₁ = riemannianArea g (diskExtension u) K₂ ∧
    ∃ (v : C(closedDisk, M)) (L : ℝ≥0),
      (∀ z w : closedDisk, riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) ∧
      diskTrace v = diskTrace u ∧ Set.range v ⊆ W ∧
      (∀ z : closedDisk, (z : ℂ) ∈ K₂ → v z = diskExtension u (B z)) ∧
      (∀ z : closedDisk, (z : ℂ) ∉ interior K₂ → v z = u z) ∧
      riemannianDiskArea g v = riemannianDiskArea g u ∧
      ∀ w : C(closedDisk, M), diskTrace w = diskTrace v →
        (∃ K : ℝ≥0, ∀ z z' : closedDisk,
          riemannianEDistOf g (w z) (w z') ≤ (K : ℝ≥0∞) * edist z z') →
        riemannianDiskArea g v ≤ riemannianDiskArea g w := by
  have hfr₂ : frontier K₂ ⊆ K₂ := hK₂.isClosed.frontier_subset
  obtain ⟨v, L, hvLip, hvtr, hvW, hvin, hvout, hvA⟩ :=
    exists_bilipschitz_paired_replacement g u hUext hK₂ hinside₁ hinside₂ hnull₁ hnull₂
      hB hBK hBfr hboundary huW
  have hBgen : Metric.BilipschitzOn B K₂ := by
    simpa only [Metric.BilipschitzOn, BilipschitzOn] using hB
  obtain ⟨hB', hBK', hBfr'⟩ := Metric.BilipschitzOn.invFunOn hBgen hBK hBfr hfr₂
  have hB'' : BilipschitzOn (Function.invFunOn B K₂) K₁ := by
    simpa only [Metric.BilipschitzOn, BilipschitzOn] using hB'
  have hK₁ : IsCompact K₁ := by
    obtain ⟨A, hA, -⟩ := hB.lipschitzOnWith
    rw [← hBK.image_eq]
    exact hK₂.image_of_continuousOn hA.continuousOn
  have hboundary' : ∀ y ∈ frontier K₁,
      diskExtension u (Function.invFunOn B K₂ y) = diskExtension u y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hBfr.surjOn hy
    rw [hBK.injOn.leftInvOn_invFunOn (hfr₂ hx)]
    exact (hboundary x hx).symm
  obtain ⟨v', L', hv'Lip, hv'tr, -, -, -, hv'A⟩ :=
    exists_bilipschitz_paired_replacement g u hUext hK₁ hinside₂ hinside₁ hnull₂ hnull₁
      hB'' hBK' hBfr' hboundary' huW
  obtain ⟨σ, hσ, hσeq⟩ := hu.trace
  have hmin : ∀ w : C(closedDisk, M), diskTrace w = diskTrace u →
      (∃ K : ℝ≥0, ∀ z z' : closedDisk,
        riemannianEDistOf g (w z) (w z') ≤ (K : ℝ≥0∞) * edist z z') →
      riemannianDiskArea g u ≤ riemannianDiskArea g w :=
    fun w hw hwLip => hu.minimizesLipschitz w ⟨σ, hσ, hw.trans hσeq⟩ hwLip
  have h1 := hmin v hvtr ⟨L, hvLip⟩
  have h2 := hmin v' hv'tr ⟨L', hv'Lip⟩
  have heqA : riemannianArea g (diskExtension u) K₁ = riemannianArea g (diskExtension u) K₂ := by
    linarith
  refine ⟨heqA, v, L, hvLip, hvtr, hvW, hvin, hvout, by linarith, ?_⟩
  intro w hw hwLip
  have := hmin w (hw.trans hvtr) hwLip
  linarith

end DifferentialGeometry.Geometry

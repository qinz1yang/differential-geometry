import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CorneredJordanDisk
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CorneredReplacement
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Exchange

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

theorem BilipschitzOn.invFunOn {B : ℂ → ℂ} {K₁ K₂ : Set ℂ} (hB : BilipschitzOn B K₂)
    (hBK : BijOn B K₂ K₁) (hBfr : BijOn B (frontier K₂) (frontier K₁))
    (hfr₂ : frontier K₂ ⊆ K₂) :
    BilipschitzOn (Function.invFunOn B K₂) K₁ ∧ BijOn (Function.invFunOn B K₂) K₁ K₂ ∧
      BijOn (Function.invFunOn B K₂) (frontier K₁) (frontier K₂) := by
  have hBgen : Metric.BilipschitzOn B K₂ := by
    simpa only [Metric.BilipschitzOn, BilipschitzOn] using hB
  obtain ⟨hB', hbij, hfr⟩ := Metric.BilipschitzOn.invFunOn hBgen hBK hBfr hfr₂
  exact ⟨by simpa only [Metric.BilipschitzOn, BilipschitzOn] using hB', hbij, hfr⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_minimal_exchange_cornered
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) {Uext : ℂ → M} (hUext : SmoothDiskExtension (E := E) u Uext)
    {Ω₁ Ω₂ : Set ℂ} {c₁ c₂ : ℝ → ℂ} {C₁ C₂ : Finset ℝ}
    (h₁ : IsCorneredJordanDisk Ω₁ c₁ C₁) (h₂ : IsCorneredJordanDisk Ω₂ c₂ C₂)
    (hsub₁ : Ω₁ ⊆ Metric.ball (0 : ℂ) 1) (hsub₂ : Ω₂ ⊆ Metric.ball (0 : ℂ) 1)
    {b : ℂ → ℂ} (hbij : BijOn b (frontier Ω₂) (frontier Ω₁))
    (hfb : ∀ w ∈ frontier Ω₂, diskExtension u (b w) = diskExtension u w)
    {B : ℂ → ℂ} (hB : BilipschitzOn B Ω₂) (hBK : BijOn B Ω₂ Ω₁) (hBb : EqOn B b (frontier Ω₂))
    {W : Set M} (huW : Set.range u ⊆ W) :
    riemannianArea g (diskExtension u) Ω₁ = riemannianArea g (diskExtension u) Ω₂ ∧
    ∃ (v : C(closedDisk, M)) (L : ℝ≥0),
      (∀ z w : closedDisk, riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) ∧
      diskTrace v = diskTrace u ∧ Set.range v ⊆ W ∧
      (∀ z : closedDisk, (z : ℂ) ∈ Ω₂ → v z = diskExtension u (B z)) ∧
      (∀ z : closedDisk, (z : ℂ) ∉ interior Ω₂ → v z = u z) ∧
      riemannianDiskArea g v = riemannianDiskArea g u ∧
      ∀ w : C(closedDisk, M), diskTrace w = diskTrace v →
        (∃ K : ℝ≥0, ∀ z z' : closedDisk,
          riemannianEDistOf g (w z) (w z') ≤ (K : ℝ≥0∞) * edist z z') →
        riemannianDiskArea g v ≤ riemannianDiskArea g w :=
  exists_minimal_exchange hu hUext h₂.1 hsub₁ hsub₂ h₁.volume_frontier h₂.volume_frontier hB
    hBK (hbij.congr hBb.symm) (fun z hz => (congrArg (diskExtension u) (hBb hz)).trans (hfb z hz))
    huW

end DifferentialGeometry.Geometry

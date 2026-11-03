module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SecondTrimRegularity
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.TrimCollar

@[expose] public section

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_uniform_collision_bounds_of_second_trim
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Gn : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {Γ : freeLoop M} (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) (hd : Module.finrank ℝ E = 3)
    {q : C(closedDisk, M)} (hq : IsMorreyDisk G Γ q)
    (hqrank : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) z))
    {ρ₁ s : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁s : ρ₁ < s) (hs : s < 1)
    (hqcol : ∀ z w : closedDisk, ρ₁ < ‖(z : ℂ)‖ → q z = q w → z = w)
    {u : ℕ → C(closedDisk, M)} (hu : ∀ n, IsMorreyDisk (Gn n) Γ (u n))
    (hC0 : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ z, riemannianEDistOf G (u n z) (q z) < ε)
    (hCk : ∀ (p : M) (Kc : Set ℂ), IsCompact Kc →
      Kc ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension q ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      (∀ᶠ n in atTop, MapsTo (diskExtension (u n)) Kc (extChartAt 𝓘(ℝ, E) p).source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension (u n) z)))
        (iteratedFDeriv ℝ k (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension q z))) atTop Kc) :
    ∀ᶠ n in atTop,
      (∃ ε : ℝ, 0 < ε ∧ ∀ x y : closedDisk, x ≠ y →
        affineSubdisk (u n) 0 s x = affineSubdisk (u n) 0 s y → ε ≤ dist (x : ℂ) (y : ℂ)) ∧
      ∃ m : ℕ, ∀ p : M, ((affineSubdisk (u n) 0 s) ⁻¹' {p}).Finite ∧
        ((affineSubdisk (u n) 0 s) ⁻¹' {p}).ncard ≤ m := by
  have hs0 : 0 < s := hρ₁.trans hρ₁s
  obtain ⟨μ, hμ, h⟩ := second_trim_regular_collar hΓ hd hq hqrank hρ₁ hρ₁s hs hqcol hu hC0 hCk
  filter_upwards [h] with n ⟨h1, h2, h3, h4⟩
  have hQ : SmoothDiskExtension (E := E) (affineSubdisk (u n) 0 s)
      (fun z => diskExtension (u n) (s • z)) := by
    have := (hu n).smoothDiskExtension_affineSubdisk 0 s hs0.le (by rw [norm_zero, zero_add]; exact hs)
    simpa only [zero_add] using this
  have hsep : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ∀ θ : loopCircle,
      affineSubdisk (u n) 0 s z ≠ diskTrace (affineSubdisk (u n) 0 s) θ := by
    intro z hz θ hzθ
    have hb : ‖((diskBoundary θ : closedDisk) : ℂ)‖ = 1 := Circle.norm_coe _
    have h5 : diskBoundary θ = z := h2 (diskBoundary θ) z (by rw [hb]; exact hμ) hzθ.symm
    have h6 : ‖(z : ℂ)‖ = 1 := by rw [← h5]; exact hb
    exact absurd hz (by rw [h6]; exact lt_irrefl 1)
  obtain ⟨-, -, -, -, -, hε, hm⟩ := exists_collar_trim_radius h4 h3 hQ h1 hsep
  exact ⟨hε, hm⟩

end DifferentialGeometry.Geometry.MinimalSurface.Plateau

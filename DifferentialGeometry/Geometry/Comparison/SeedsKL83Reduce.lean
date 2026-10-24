import DifferentialGeometry.Geometry.Comparison.MicroGlueVolumeTest
import DifferentialGeometry.Analysis.Calculus.UniformRelativeContinuity
import DifferentialGeometry.Geometry.Comparison.AlmostEuclideanSubball

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem modelVolume_neg_one_ratio {σ₀ ε : ℝ} (hσ₀ : 0 < σ₀) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ s t : ℝ, σ₀ ≤ s → s ≤ 1 / 2 → 0 ≤ t → t ≤ δ →
      modelVolume (-((1 : ℝ) ^ 2)) 3 (s + t) ≤ (1 + ε) * modelVolume (-((1 : ℝ) ^ 2)) 3 s := by
  exact DifferentialGeometry.Analysis.exists_mul_le_of_continuousOn_pos
    (f := fun x : ℝ => modelVolume (-((1 : ℝ) ^ 2)) 3 x)
    (modelVolume_continuous (-((1 : ℝ) ^ 2)) 3).continuousOn
    (fun s hs => modelVolume_neg_one_pos (lt_of_lt_of_le hσ₀ hs.1)) ε hε

theorem almost_euclidean_subball_of_core
    (hcore : ∀ w : ℝ, 0 < w → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X) (r : ℝ), 0 < r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ ballVolume g p r →
        ∃ (y : X) (σ : ℝ), σ₀ * r ≤ σ ∧
          riemannianEDistOf g p y + ENNReal.ofReal (2 * σ) ≤ ENNReal.ofReal r ∧
          ENNReal.ofReal ((1 - ε₁) * modelVolume (-(r ^ 2)⁻¹) 3 σ) ≤ ballVolume g y σ) :
    ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∃ θ : ℝ, 0 < θ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X) (r : ℝ), 0 < r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ ballVolume g p r →
        ∃ y : X, riemannianBallOf g y (θ * r) ⊆ riemannianBallOf g p r ∧
          ∀ z ∈ riemannianBallOf g y (θ * r), ∀ b : ℝ, 0 < b → b ≤ θ * r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤ ballVolume g z b := by
  intro w hw ε hε
  obtain ⟨σ₀, hσ₀, hc⟩ := hcore w hw (ε / 2) (by positivity)
  obtain ⟨θ, hθ, hgen⟩ :=
    DifferentialGeometry.Geometry.almost_euclidean_subball_of_almost_model_ball hσ₀ ε hε
  refine ⟨θ, hθ, ?_⟩
  intro X _ _ _ _ _ g p r hr hsec hvol
  obtain ⟨y, σ, hsigma, hsub, hyvol⟩ := hc X g p r hr hsec hvol
  refine ⟨y, ?_⟩
  exact hgen (X := X) (g := g) (p := p) (y := y) (r := r) (σ := σ) (ε₁ := ε / 2)
    hr hsec hsigma hsub le_rfl hyvol

end DifferentialGeometry.RicciFlow.LongTime

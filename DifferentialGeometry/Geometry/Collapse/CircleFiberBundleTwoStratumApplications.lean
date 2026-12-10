module

public import DifferentialGeometry.Geometry.Collapse.CircleFiberBundleTwoStratum

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open DifferentialGeometry.Geometry.Comparison.Volume.Model

namespace DifferentialGeometry.Geometry.Collapse

universe uE uH u

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem eventually_circle_cutoff_family_two_stratum (hdim : Module.finrank ℝ E = 3) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ β : ℕ → ℝ, 0 < β 2 → β 2 ≤ β₀ → ∀ σ : ℝ, 0 < σ → σ < 1 → σ ≤ a₂ →
      ∀ Λ : ℝ, 0 < Λ → Λ * 2000000 ≤ 1 / 100 → ∃ w₀ : ℝ, 0 < w₀ ∧
      ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          Curvature.CurvatureRadius.curvatureRadius (g i) p) →
      ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p, ∃ J : Set (X i), J.Finite ∧
        J ⊆ scaledSplittingStratum.{u, 0} ρ hρpos β 2 ∧
        (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 2, ∃ j ∈ J,
          ball p (ρ p) ⊆ ball j (2 * ρ j)) ∧
        ∃ ζ : X i → X i → ℝ,
          (∀ j ∈ J, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ζ j) ∧ HasCompactSupport (ζ j) ∧
            (∀ x, ζ j x ∈ Icc 0 1) ∧ (∀ x ∈ ball j (2 * ρ j), ζ j x = 1) ∧
            tsupport (ζ j) ⊆ ball j (200 * ρ j)) ∧
          ∀ x : X i, ((J ∩ {j | x ∈ tsupport (ζ j)}).ncard : ℝ) ≤
            modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
              modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) := by
  obtain ⟨a₂, ha₂, h⟩ := eventually_circleFiberBundle_twoStratum.{uE, uH, u} (E := E) (H := H)
    (I := I) hdim
  refine ⟨a₂, ha₂, fun γ hγ hγone => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, h⟩ := h γ hγ hγone
  refine ⟨β₀, hβ₀, hβ₀a, fun β hβ hββ₀ σ hσ hσ1 hσa Λ hΛ hΛsmall => ?_⟩
  obtain ⟨w₀, hw₀, h⟩ := h β hβ hββ₀ σ hσ hσ1 hσa Λ hΛ hΛsmall
  refine ⟨w₀, hw₀, fun w hw hww₀ hwc X _ _ _ _ g hmetric α hα hstand => ?_⟩
  filter_upwards [h w hw hww₀ hwc X g hmetric α hα hstand] with i hi
  obtain ⟨ρ, hρpos, -, -, -, -, hpt, J, hfin, hJS, -, hcov, hmult⟩ := hi
  have hcut : ∀ j : X i, ∃ ζ : X i → ℝ, j ∈ J → (ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧
      HasCompactSupport ζ ∧ (∀ x, ζ x ∈ Icc 0 1) ∧ (∀ x ∈ ball j (2 * ρ j), ζ x = 1) ∧
      tsupport ζ ⊆ ball j (200 * ρ j)) := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨C, mC, c, hC⟩ := hpt j (hJS hj)
      obtain ⟨Y, mY, a, F, η, hη, hrank, hηdata⟩ := hC.2.2.2.2.2
      obtain ⟨ζ, hζ, hsupp, hζ01, hζdata⟩ := hηdata.2.2.2.2.2.2.2.2
      have hball := hζdata.2.2.2.2.1
      have hphys := hζdata.2.2.2.2.2
      exact ⟨ζ, fun _ => ⟨hζ, hsupp, hζ01, fun x hx => (hball hx).2, hphys⟩⟩
    · exact ⟨0, fun hj' => (hj hj').elim⟩
  choose ζ hζ using hcut
  refine ⟨ρ, hρpos, J, hfin, hJS, hcov, ζ, fun j hj => hζ j hj, fun x => ?_⟩
  refine le_trans ?_ (hmult x)
  have hsub : J ∩ {j | x ∈ tsupport (ζ j)} ⊆ J ∩ {j | x ∈ ball j (2000000 * ρ j)} := by
    rintro j ⟨hj, hx⟩
    refine ⟨hj, _root_.Metric.ball_subset_ball ?_ ((hζ j hj).2.2.2.2 hx)⟩
    linarith only [hρpos j]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub (hfin.subset inter_subset_left))

end DifferentialGeometry.Geometry.Collapse

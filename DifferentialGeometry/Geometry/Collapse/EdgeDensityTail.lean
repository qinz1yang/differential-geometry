module

public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Collapse.StrongEdgeRiemannian
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

universe u

theorem exists_strong_edge_density_tail {Δ β₂ s Λ₀ : ℝ} (hβ₂ : 0 < β₂)
    (hβ₂small : β₂ < 1 / 100) (hΔ : 100 / β₂ < Δ) (hs : 0 < s) (hssmall : s < 1 / 100)
    (hΛ₀ : 0 < Λ₀) :
    ∃ b₀ : ℝ → ℝ, (∀ βE : ℝ, 0 < βE → βE < 1 / 100 → 0 < b₀ βE) ∧
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        ∀ᶠ i in atTop, ∀ βE : ℝ, 0 < βE → βE < 1 / 100 →
        ∀ (Λ : NNReal) (ρ : X i → ℝ) (hρpos : ∀ x, 0 < ρ x), LipschitzWith Λ ρ →
          (Λ : ℝ) < 1 / (1000000 * Δ) →
        ∀ β : ℕ → ℝ, β 2 = β₂ → β 1 < b₀ βE →
        ∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1,
        firstVolumeScale (g i) p w / 2 ≤ ρ p →
        ρ p ≤ 2 * firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ₀⁻¹) ^ 3)) →
        (letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p));
          ∀ (A : Type) [MetricSpace A] (a : A), Bornology.IsBounded (univ : Set A) →
            diam (univ : Set A) < 1000 * Δ →
            ¬ Nonempty (KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) →
        (∃ a : X i, (@isEdgePoint.{u, 0} (X i)
            ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ βE s) ∧ dist a p < Δ * ρ a) ∧
          ∀ (b' s' : ℝ) (q : X i), b' < 1 / 100000000 → s' < 1 / 100000000 →
            (@isEdgePoint.{u, 0} (X i) ((mX i).rescale (ρ q)⁻¹ (inv_pos.mpr (hρpos q)))
              q Δ b' s') →
            dist q p < 10 * Δ * ρ p →
            ∃ a : X i, (@isEdgePoint.{u, 0} (X i)
              ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ βE s) ∧ dist q a < ρ a := by
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  obtain ⟨a₀, ha₀, hpar⟩ := exists_strong_edge_density_riemannian.{u, 0, 0, 0} (I := 𝓘(ℝ, E3))
    hβ₂ hβ₂small hΔ hs hssmall
  choose! b₀ hb₀ hdata using hpar
  obtain ⟨w₀, hw₀, htail⟩ := exists_metric_model_tail (I := 𝓘(ℝ, E3)) hdim
    (σ := min a₀ (1 / 2)) (lt_min ha₀ (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
    hΛ₀
  refine ⟨b₀, hb₀, w₀, hw₀, ?_⟩
  intro w hw hww hwc X mX _ _ _ g hmetric α hα hstand
  filter_upwards [htail w hw hww hwc X g hmetric α hα hstand] with i hi
  intro βE hβE hβE' Λ ρ hρpos hρ hscale β hβ2 hβ1 p hp hlow hup hnonslim
  obtain ⟨Y, mY, y, hcY, -, hdimY, hcompY, hsegY, hf⟩ := hi p (ρ p) (hρpos p) hlow hup
  exact hdata βE hβE hβE' (X i) (g i) (hmetric i) Λ ρ hρpos hρ hscale β hβ2 hβ1 p hp hnonslim
    Y y (min a₀ (1 / 2)) hsegY hdimY hcompY (min_le_left _ _) hf

end DifferentialGeometry.Geometry.Collapse

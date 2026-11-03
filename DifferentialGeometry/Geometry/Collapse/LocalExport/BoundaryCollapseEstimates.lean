module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem boundaryCounterexampleRatio_le_of (δ₀ : ℝ) {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn1 : 1 ≤ n) (hnc : 1 ≤ 16 * c * n) : boundaryCounterexampleRatio δ₀ n ≤ c := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hle : boundaryCounterexampleRatio δ₀ n ≤ 1 / (16 * (n : ℝ) ^ 4) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hn4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn
    nlinarith
  refine hle.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem volume_bounds {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w)
    (hwc : w < 4 * Real.pi / 3) :
    0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) ∧
      w / (2 * (1 + 2 * Λ⁻¹) ^ 3) < euclideanThreeUnitBallVolume := by
  have h1 : 1 ≤ 1 + 2 * Λ⁻¹ := by have := inv_pos.mpr hΛ; linarith
  have h2 : 1 ≤ 2 * (1 + 2 * Λ⁻¹) ^ 3 := by nlinarith [one_le_pow₀ (n := 3) h1]
  refine ⟨by positivity, ?_⟩
  calc w / (2 * (1 + 2 * Λ⁻¹) ^ 3) ≤ w := div_le_self hw.le h2
    _ < euclideanThreeUnitBallVolume := hwc

theorem one_le_sixteen_mul_of_ge {c n : ℝ} (hc : 0 < c) (hn : 1 / (16 * c) ≤ n) :
    1 ≤ 16 * c * n := by
  rw [div_le_iff₀ (by positivity)] at hn
  linarith

theorem ofReal_mul_lt_of_scale {n ρ r' r₁ : ℝ} {c : ℝ≥0∞}
    (hst : ENNReal.ofReal (2 * n * r₁) < c) (hanti : r' ≤ r₁) (hρ : ρ < 2 * r') (hn : 0 < n) :
    ENNReal.ofReal (n * ρ) < c := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hst
  nlinarith

theorem radius_add_five_le_of_distance_ratio {d ρ n V R : ℝ} (hd : 10 < d) (hρ : 0 < ρ)
    (hn : 300 * V < n) (hR : R ≤ V * ρ) (hbcp : n * d / (d + 3) < d / ρ) :
    R + 5 ≤ d := by
  have hd0 : 0 < d := by linarith
  have hd3 : 0 < d + 3 := by linarith
  have hnρ : n * ρ < d + 3 := by
    rw [div_lt_div_iff₀ hd3 hρ] at hbcp
    nlinarith
  have h300 : 300 * V * ρ ≤ n * ρ := mul_le_mul_of_nonneg_right hn.le hρ.le
  nlinarith

theorem ofReal_radius_add_five_le (W : CompactCarrier.{0})
    (g : SmoothRiemannianMetric W.model W.Carrier) (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p)
    {n V R : ℝ}
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 300 * V < n) (z : W.Carrier)
    (hz : ENNReal.ofReal 10 < distanceToBoundary W g z) (hR : R ≤ V * ρ z) :
    ENNReal.ofReal (R + 5) ≤ distanceToBoundary W g z := by
  have hpos : 0 < distanceToBoundary W g z := lt_of_le_of_lt zero_le hz
  have h := hbcp z hpos
  have htop : distanceToBoundary W g z ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h
    simp at h
  have hd : 10 < (distanceToBoundary W g z).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) htop).mp hz
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (radius_add_five_le_of_distance_ratio hd (hρ z) hn hR h)

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

end DifferentialGeometry.Geometry.Collapse

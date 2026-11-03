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
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Scale

def cuspPhysicalScale (βd L H ϑ c₃ : ℝ) : ℝ :=
  min (1 / (1000 * L)) (min (1 / 10000) (min (1 / (100 * H))
    (min (ϑ ^ 2 / (4 * 10 ^ 8 * (12 * L + 1000))) (min (1 / 1000000 / (20 * (c₃ + 1)))
      (βd ^ 3 / (2000 * (1 + H))))))) / 2

variable {βd L H ϑ c₃ : ℝ}

theorem cuspPhysicalScale_pos (hβd : 0 < βd) (hL : 0 < L) (hH : 0 < H) (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) : 0 < cuspPhysicalScale βd L H ϑ c₃ := by
  unfold cuspPhysicalScale
  have h1 : 0 < 1 / (1000 * L) := by positivity
  have h3 : 0 < 1 / (100 * H) := by positivity
  have h4 : 0 < ϑ ^ 2 / (4 * 10 ^ 8 * (12 * L + 1000)) := by positivity
  have h5 : 0 < 1 / 1000000 / (20 * (c₃ + 1)) := by positivity
  have h6 : 0 < βd ^ 3 / (2000 * (1 + H)) := by positivity
  have h := lt_min h1 (lt_min (by norm_num : (0 : ℝ) < 1 / 10000) (lt_min h3 (lt_min h4
    (lt_min h5 h6))))
  linarith

theorem two_mul_cuspPhysicalScale_le (βd L H ϑ c₃ : ℝ) :
    2 * cuspPhysicalScale βd L H ϑ c₃ ≤ 1 / (1000 * L) ∧
    2 * cuspPhysicalScale βd L H ϑ c₃ ≤ 1 / 10000 ∧
    2 * cuspPhysicalScale βd L H ϑ c₃ ≤ 1 / (100 * H) ∧
    2 * cuspPhysicalScale βd L H ϑ c₃ ≤ ϑ ^ 2 / (4 * 10 ^ 8 * (12 * L + 1000)) ∧
    2 * cuspPhysicalScale βd L H ϑ c₃ ≤ 1 / 1000000 / (20 * (c₃ + 1)) ∧
    2 * cuspPhysicalScale βd L H ϑ c₃ ≤ βd ^ 3 / (2000 * (1 + H)) := by
  unfold cuspPhysicalScale
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))⟩

theorem cuspPhysicalScale_mul_L (hβd : 0 < βd) (hL : 0 < L) (hH : 0 < H) (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) : cuspPhysicalScale βd L H ϑ c₃ * (1000 * L) < 1 := by
  have h0 := cuspPhysicalScale_pos hβd hL hH hϑ hc₃
  have h := (two_mul_cuspPhysicalScale_le βd L H ϑ c₃).1
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

theorem cuspPhysicalScale_lt_tenthousandth (hβd : 0 < βd) (hL : 0 < L) (hH : 0 < H)
    (hϑ : 0 < ϑ) (hc₃ : 0 ≤ c₃) : cuspPhysicalScale βd L H ϑ c₃ < 1 / 10000 := by
  have h0 := cuspPhysicalScale_pos hβd hL hH hϑ hc₃
  have h := (two_mul_cuspPhysicalScale_le βd L H ϑ c₃).2.1
  linarith

theorem cuspPhysicalScale_mul_H (hβd : 0 < βd) (hL : 0 < L) (hH : 0 < H) (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) : cuspPhysicalScale βd L H ϑ c₃ * (100 * H) < 1 := by
  have h0 := cuspPhysicalScale_pos hβd hL hH hϑ hc₃
  have h := (two_mul_cuspPhysicalScale_le βd L H ϑ c₃).2.2.1
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

theorem cuspPhysicalScale_taylor (hβd : 0 < βd) (hL : 0 < L) (hH : 0 < H) (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) :
    2 * cuspPhysicalScale βd L H ϑ c₃ * (12 * L + 1000) < ϑ ^ 2 / 10 ^ 8 := by
  have h0 := cuspPhysicalScale_pos hβd hL hH hϑ hc₃
  have h := (two_mul_cuspPhysicalScale_le βd L H ϑ c₃).2.2.2.1
  have hA : 0 < 12 * L + 1000 := by linarith
  rw [le_div_iff₀ (by positivity)] at h
  have hϑ2 : 0 < ϑ ^ 2 := by positivity
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

theorem cuspPhysicalScale_eps (hβd : 0 < βd) (hL : 0 < L) (hH : 0 < H) (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) : 20 * c₃ * cuspPhysicalScale βd L H ϑ c₃ < 1 / 1000000 := by
  have h0 := cuspPhysicalScale_pos hβd hL hH hϑ hc₃
  have h := (two_mul_cuspPhysicalScale_le βd L H ϑ c₃).2.2.2.2.1
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

theorem cuspPhysicalScale_le_betaDeriv_cube (hβd : 0 < βd) (hL : 0 < L) (hH : 0 < H)
    (hϑ : 0 < ϑ) (hc₃ : 0 ≤ c₃) :
    cuspPhysicalScale βd L H ϑ c₃ ≤ βd ^ 3 / (2000 * (1 + H)) := by
  have h0 := cuspPhysicalScale_pos hβd hL hH hϑ hc₃
  have h := (two_mul_cuspPhysicalScale_le βd L H ϑ c₃).2.2.2.2.2
  linarith

end Scale

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

end DifferentialGeometry.Geometry.Collapse

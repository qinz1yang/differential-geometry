module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusAdaptedTest
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCircleCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open scoped Manifold ContDiff Topology ENNReal

open DifferentialGeometry.FlatTorus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

section Adapted

def torusPlaneKleinerLottAtPoint (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hL2 : Λ.L 2 ≤ 2 * (R * δ)) (hLp : 4 * (R * δ⁻¹) ≤ FlatTorus.planePeriod Λ) (j : DifferentialGeometry.FlatTorus.Tor Λ) :
    @KleinerLottApprox (DifferentialGeometry.FlatTorus.Tor Λ) (WithLp 2 (ℝ² × PUnit.{1}))
      ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)) _ j
      (WithLp.toLp 2 ((0 : ℝ²), PUnit.unit)) δ := by
  have hbase : ell Λ (torLift Λ j) j = 0 := by
    have h := ell_base Λ (torLift Λ j)
    rwa [torPi_torLift] at h
  refine DifferentialGeometry.Geometry.Metric.Approximation.kleinerLottApproxOfThinChart (D := Λ.L 2 / 2) hR hδ hδ1 (ell Λ (torLift Λ j))
    hbase (fun q hq q' hq' => ?_) (by linarith) (fun u hu => ?_)
  · refine ell_dist_bounds Λ (torLift Λ j) q q' (r := R * δ⁻¹) (by linarith) ?_ ?_
    · rw [torPi_torLift, dist_comm]; exact hq
    · rw [torPi_torLift, dist_comm]; exact hq'
  · have hLp0 : 0 < FlatTorus.planePeriod Λ := lt_min (Λ.pos 0) (Λ.pos 1)
    obtain ⟨q, hq, hd⟩ := exists_ell_eq Λ (torLift Λ j) u (by linarith)
    rw [torPi_torLift] at hd
    exact ⟨q, by rw [mem_ball, dist_comm]; exact lt_of_le_of_lt hd hu, hq⟩

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} (hβ2 : 0 < β 2)
  (hβ2s : β 2 ≤ 1 / 10 ^ 7) (hL2 : Λ.L 2 ≤ R * β 2) (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ)
  (N : ℕ) (hL0 : Λ.L 0 = N * R) (hL1 : Λ.L 1 = N * R) (hβ3 : β 3 ≤ 3 / 20)

include hR hβ2 hβ2s hL2 hLp in
def torSplit (j : DifferentialGeometry.FlatTorus.Tor Λ) :
    @KleinerLottApprox (DifferentialGeometry.FlatTorus.Tor Λ) (WithLp 2 (ℝ² × PUnit.{1}))
      ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)) _ j
      (WithLp.toLp 2 ((0 : ℝ²), PUnit.unit)) (β 2) :=
  torusPlaneKleinerLottAtPoint Λ hR hβ2 (by linarith [hβ2s]) (by
    have : 0 ≤ R * β 2 := mul_nonneg hR.le hβ2.le
    linarith) (by
    have h : 4 * (R * (β 2)⁻¹) ≤ 8 * R / β 2 := by
      rw [div_eq_mul_inv]
      have : 0 ≤ R * (β 2)⁻¹ := mul_nonneg hR.le (inv_nonneg.mpr hβ2.le)
      nlinarith
    exact h.trans hLp) j

variable {γ : ℝ} (hγ : 0 < γ)

include hR hβ2 hβ2s hL2 hLp hL0 hL1 hβ3 hγ in
def torCircleAdapted (j : DifferentialGeometry.FlatTorus.Tor Λ)
    (hj : j ∈ (torCircleFamily Λ hR hβ2 hβ2s hL2 hLp N hL0 hL1 hβ3).centres) :
    CircleAdaptedCentre (DifferentialGeometry.FlatTorus.Tor Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) (fun _ => R)
      (fun _ => hR) β γ (torCircleFamily Λ hR hβ2 hβ2s hL2 hLp N hL0 hL1 hβ3) j hj where
  Y := PUnit.{1}
  a := PUnit.unit
  split := torSplit Λ hR hβ2 hβ2s hL2 hLp j
  adapted := fun x _ => by
    change ‖torEta Λ R j x - torEta Λ R j x‖ < γ
    rw [sub_self, norm_zero]
    exact hγ
  lipschitz := by
    intro c
    let _ := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hxp := torRescaledBall Λ hR (mem_ball.mp hx)
    have hyp := torRescaledBall Λ hR (mem_ball.mp hy)
    have h := (torEta_dist_bounds Λ hR hβ2 hβ2s hLp j x y (by linarith) (by linarith)).1
    rw [Real.coe_toNNReal _ (by linarith)]
    change dist (torEta Λ R j x) (torEta Λ R j y) ≤
      (1 + γ) * (R⁻¹ * @dist _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toDist x y)
    rw [dist_eq_norm]
    have : 0 ≤ R⁻¹ * @dist _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toDist x y :=
      mul_nonneg (inv_pos.mpr hR).le (@dist_nonneg _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toPseudoMetricSpace x y)
    nlinarith
  test := torTest Λ hR hβ2 hβ2s hLp j hγ

end Adapted

section Residual

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} (hβ2 : 0 < β 2)
  (hβ2s : β 2 ≤ 1 / 10 ^ 7) (hL2 : Λ.L 2 ≤ R * β 2) (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ)

include hR hβ2 hβ2s hL2 hLp in
theorem torCircle_residual (j : DifferentialGeometry.FlatTorus.Tor Λ) :
    letI := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    ∀ x ∈ ball j 200, ‖torEta Λ R j x‖ ≤ 8 → x ∈ ball j 10 := by
  intro x hx h8
  let _ := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
  have h := torEta_enclosure Λ hR hβ2 hβ2s hL2 hLp j x (a := 9) (mem_ball.mp hx)
    (by linarith)
  exact mem_ball.mpr (lt_trans h (by norm_num))

end Residual

end DifferentialGeometry.Geometry.Collapse

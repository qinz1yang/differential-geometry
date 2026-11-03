module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithScaleComparison
public import DifferentialGeometry.Topology.Manifold.SmallTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Manifold
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
open Set Filter

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓡 3

section OriginalFields

variable {M : Type u} [mM : MetricSpace M] [cM : ChartedSpace E3 M]
  [sM : IsManifold I3 ∞ M] [compactM : CompactSpace M]
  (S : SmallManifoldModel (I := I3) M)

local instance smallMetricResidual : MetricSpace S.Carrier := S.metricSpace
local instance smallCompactResidual : CompactSpace S.Carrier :=
  S.diffeo.toHomeomorph.symm.compactSpace

variable (g : SmoothRiemannianMetric I3 M)
  (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
  (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
  (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ)
  (P : LocalChartAtlasWithResidual S.Carrier (S.metric g) (S.metric_aligned g hmetric)
    (ρ ∘ S.diffeo) (fun p => hρ (S.diffeo p)) Λ β Δ σs K
    σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)

theorem smallModel_circle_residual_original (j : S.Carrier) (hj : j ∈ P.circle.centres) :
    let c := P.circle.chart j hj
    letI _smallRescaled := (smallMetricResidual (mM := mM) S).rescale ((ρ ∘ S.diffeo) j)⁻¹
      (inv_pos.mpr (hρ (S.diffeo j)))
    letI _sourceRescaled := mM.rescale (ρ (S.diffeo j))⁻¹ (inv_pos.mpr (hρ (S.diffeo j)))
    ∀ x ∈ Metric.ball (S.diffeo j) 200,
      ‖c.coord (S.diffeo.symm x)‖ ≤ 8 → x ∈ Metric.ball (S.diffeo j) 10 := by
  let c := P.circle.chart j hj
  have hnative := P.circle_residual j hj
  let eR := S.isometryEquiv.rescale (ρ (S.diffeo j))⁻¹
    (inv_pos.mpr (hρ (S.diffeo j)))
  let sourceRescaled := mM.rescale (ρ (S.diffeo j))⁻¹
    (inv_pos.mpr (hρ (S.diffeo j)))
  let smallRescaled := (smallMetricResidual (mM := mM) S).rescale ((ρ ∘ S.diffeo) j)⁻¹
    (inv_pos.mpr (hρ (S.diffeo j)))
  change ∀ x ∈ Metric.ball (S.diffeo j) 200,
    ‖c.coord (S.diffeo.symm x)‖ ≤ 8 → x ∈ Metric.ball (S.diffeo j) 10
  intro x hx hcoord
  have hd : dist (S.diffeo.symm x) j = dist x (S.diffeo j) := by
    have h := eR.symm.dist_eq x (S.diffeo j)
    change dist (S.diffeo.symm x) (S.diffeo.symm (S.diffeo j)) =
      dist x (S.diffeo j) at h
    simpa only [Diffeomorph.symm_apply_apply] using h
  have hsmall := hnative (S.diffeo.symm x)
    (by simpa only [Metric.mem_ball, hd] using hx) hcoord
  simpa only [Metric.mem_ball, hd] using hsmall

theorem smallModel_zero_local_comparison_original :
    letI _modelMetrics := P.instMetricN
    letI _modelCharts := P.instChartedN
    letI _coneMetrics := P.instMetricC
    ∀ (c : S.Carrier) (hc : c ∈ P.zero.centres) (q : M),
      dist (S.diffeo c) q ≤ 10 * (P.zero.zero c hc).radius →
      T / 20 ≤ (P.zero.zero c hc).radius / ρ q := by
  let modelMetrics := P.instMetricN
  let modelCharts := P.instChartedN
  let coneMetrics := P.instMetricC
  intro c hc q hq
  have hd : dist c (S.diffeo.symm q) = dist (S.diffeo c) q := by
    have h := S.isometryEquiv.dist_eq c (S.diffeo.symm q)
    change dist (S.diffeo c) (S.diffeo (S.diffeo.symm q)) =
      dist c (S.diffeo.symm q) at h
    rw [S.diffeo.apply_symm_apply] at h
    exact h.symm
  have ht := P.zero_local_comparison c hc (S.diffeo.symm q) (by rwa [hd])
  simpa only [Function.comp_apply, Diffeomorph.apply_symm_apply] using ht

end OriginalFields

end DifferentialGeometry.Geometry.Collapse

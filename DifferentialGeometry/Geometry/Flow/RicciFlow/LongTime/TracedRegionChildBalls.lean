module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds

public section
section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem child_ball {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (s : RegularSlice F.observation)
    (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (x z : ((sliceTowerHistory s).stageAt u).Carrier) {r θ ε : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hz : z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) x (r / 2))
    (hsec : (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) x (r),
      SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) q (-((r) ^ 2)⁻¹)))
    (hvol : (∀ w ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) x (r),
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
        ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) w ρ)) :
    (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) z (θ * r),
      SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) q (-((θ * r) ^ 2)⁻¹)) ∧
    (∀ w ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) z (θ * r),
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ θ * r →
        ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) w ρ) := by
  have hin : ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) z (θ * r), q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) x r := by
    intro q hq
    have hz' : riemannianEDistOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) x z < ENNReal.ofReal (r / 2) := hz
    have hq' : riemannianEDistOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) z q < ENNReal.ofReal (θ * r) := hq
    have h1 := riemannianEDistOf_triangle ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) x z q
    have h2 : ENNReal.ofReal (r / 2) + ENNReal.ofReal (θ * r) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    change riemannianEDistOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) x q < ENNReal.ofReal r
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (ENNReal.add_lt_add hz' hq') h2)
  have hθr : θ * r ≤ r := mul_le_of_le_one_left hr.le (by linarith)
  have hsq : (θ * r) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hθr 2
  refine ⟨fun q hq => (hsec q (hin q hq)).mono (neg_le_neg (inv_anti₀ (by positivity) hsq)),
    fun w hw ρ hρ hρr => hvol w (hin w hw) ρ hρ (le_trans hρr hθr)⟩

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem center_rm_of_tracedRegion {H : EventData.ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {ρ τ K : ℝ} (h : H.isTracedRegion t p ρ τ K) :
    normSq0S (H.stageMetric (H.activeStage t) t) p 4
      (metricRm04At (H.stageMetric (H.activeStage t) t) p) ≤ K ^ 2 := by
  obtain ⟨hρ, -, a, hat, -, hall⟩ := h
  have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ := by
    change riemannianEDistOf (H.stageMetric (H.activeStage t) t) p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  obtain ⟨A, hA⟩ := hall p hp
  have hb := hA.1 t hat le_rfl
  have he : A.point (H.activeStage t) (H.activeStage_mono hat) (H.activeStage_mono le_rfl) = p :=
    A.endpoint_eq
  rw [he] at hb
  exact hb

theorem children_at_parent_time {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (s : RegularSlice F.observation) (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
    (x : ((sliceTowerHistory s).stageAt u).Carrier) {ε θ K τ₁ τ₂ κ Λ b r : ℝ}
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΛ : 0 ≤ Λ) (hr : 0 < r)
    (hneck : Hp.parameters.neckRadius (u : ℝ) < r) (hrb : r ≤ b * Real.sqrt u)
    (hreg : 0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes)
    (hsec :
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)))
    (hvol :
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ))
    (IH :
        (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
          (y : ((sliceTowerHistory s).stageAt v).Carrier) (r' : ℝ), v ≤ u →
          (u : ℝ) - Λ * r ^ 2 ≤ v - Λ * r' ^ 2 → θ * Hp.parameters.neckRadius (u : ℝ) ≤ r' →
          r' ≤ θ * r → (0 < (v : ℝ) ∧ (v : ℝ) ∉ F.observation.eventTimes) → r' ≤ b * Real.sqrt v →
          (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) q (-(r' ^ 2)⁻¹)) →
          (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
              ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) z ρ) →
          (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ v)
            (X : BackwardPointTrace (sliceTowerHistory s)
              ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
              ((sliceTowerHistory s).activeStage_mono hau) y),
            (a : ℝ) = v - τ₁ * r' ^ 2 ∧
            ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ v),
              (sliceTowerHistory s).isTracedRegion w
                (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                  ((sliceTowerHistory s).activeStage_mono hwu))
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹)))) :
    ∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) x (r / 2),
      ∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
        (X : BackwardPointTrace (sliceTowerHistory s)
          ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
          ((sliceTowerHistory s).activeStage_mono hau) z),
        (a : ℝ) = u - τ₁ * (θ * r) ^ 2 ∧
        ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
          (sliceTowerHistory s).isTracedRegion w
            (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
              ((sliceTowerHistory s).activeStage_mono hwu))
            (κ * (θ * r)) (τ₂ * (θ * r) ^ 2) (K * ((θ * r) ^ 2)⁻¹) := by
  intro z hz
  obtain ⟨hsec', hvol'⟩ := child_ball s u x z hr hθ hθ2 hz hsec hvol
  have hθr : θ * r ≤ r := mul_le_of_le_one_left hr.le (by linarith)
  have hsq : (θ * r) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hθr 2
  have hwin : (u : ℝ) - Λ * r ^ 2 ≤ (u : ℝ) - Λ * (θ * r) ^ 2 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hsq hΛ) (u : ℝ)
  have hfloor : θ * Hp.parameters.neckRadius (u : ℝ) ≤ θ * r :=
    mul_le_mul_of_nonneg_left hneck.le hθ.le
  exact IH u z (θ * r) le_rfl hwin hfloor le_rfl hreg (hθr.trans hrb) hsec' hvol'

end DifferentialGeometry.RicciFlow.LongTime

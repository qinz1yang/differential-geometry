module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MinimalBadBackwardTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnlargedRmOfBackwardTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SubMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionCurvatureBound

public section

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

theorem exists_traced_region_of_parameter_bounds {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {ε C₁' K' τ₁' τ₂' Λ' T' κ' C K τ₁ τ₂ κ Λ b T : ℝ} (hC : C₁' ≤ C) (hΛ : Λ' ≤ Λ) (hT : T' ≤ T)
    (hK' : 0 < K') (hK : K' ≤ K) (hτ₁ : 0 < τ₁) (hτ₁' : τ₁ ≤ τ₁') (hτ₂ : 0 < τ₂)
    (hτ₂' : τ₂ ≤ τ₂') (hκ : 0 < κ) (hκ' : κ ≤ κ')
    (hsub :
    ∀ s : RegularSlice F.observation, T' ≤ s.time →
    ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T' ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
    (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
    ∀ (x0 : ((sliceTowerHistory s).stageAt u).Carrier) (r0 : ℝ), 0 < r0 →
      r0 ≤ Hp.parameters.neckRadius u →
      (∀ m (i : Fin (F.tower.history m).eventCount),
        (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ' * r0 ^ 2) u →
        ∀ h, C₁' * (Hp.records m i).nominalRadius h ≤ r0) →
      (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage u) u) x0 r0,
        SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage u) u) q (-(r0 ^ 2)⁻¹)) →
      (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage u) u) x0 (r0 / 2),
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 / 2 →
          ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
              ((sliceTowerHistory s).activeStage u) u) z ρ) →
      ∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hat : a ≤ u)
        (X : BackwardPointTrace (sliceTowerHistory s)
          ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
          ((sliceTowerHistory s).activeStage_mono hat) x0),
        (a : ℝ) = (u : ℝ) - τ₁' * r0 ^ 2 ∧
        ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
          (sliceTowerHistory s).isTracedRegion w
            (X.point ((sliceTowerHistory s).activeStage w)
              ((sliceTowerHistory s).activeStage_mono haw)
              ((sliceTowerHistory s).activeStage_mono hwu))
            (κ' * r0) (τ₂' * r0 ^ 2) (K' * (r0 ^ 2)⁻¹)) :
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ Hp.parameters.neckRadius (u : ℝ) →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹)) := by
  intro s hTs u hTu hus hreg x r hr hrn _ hgw hsec hvol
  exact tracedRegion_mono hr hκ hκ' hτ₁ hτ₁' hτ₂ hτ₂' hK'.le hK
    (hsub s (le_trans hT hTs) u (le_trans hT hTu) hus hreg x r hr hrn
      (fun m i hi h => le_trans
        (mul_le_mul_of_nonneg_right hC ((Hp.records m i).nominal_pos h).le)
        (hgw m i ⟨by nlinarith [hi.1, mul_le_mul_of_nonneg_right hΛ (sq_nonneg r)], hi.2⟩ h))
      hsec
      (fun z hz ρ hρ hρr => hvol z (lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal (by linarith)))
        ρ hρ (by linarith)))

end DifferentialGeometry.RicciFlow.LongTime

end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_uniform_traced_regions_of_base_and_step {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hsub86N :
    ∃ ε C₁ K τ₁ τ₂ Λ T κ₀ : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧
      τ₁ + τ₂ ≤ Λ ∧ 0 < T ∧ 0 < κ₀ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x0 : ((sliceTowerHistory s).stageAt u).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ Hp.parameters.neckRadius u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r0 ^ 2) u →
          ∀ h, C₁ * (Hp.records m i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x0 r0,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x0 (r0 / 2),
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 / 2 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
                ((sliceTowerHistory s).activeStage u) u) z ρ) →
        ∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hat : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hat) x0),
          (a : ℝ) = (u : ℝ) - τ₁ * r0 ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w)
                ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹))
    (hSTEP : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ θ C₆ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ C₆ ∧ ∀ C : ℝ, C₆ ≤ C →
      ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ K : ℝ, K₆ ≤ K →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₆ →
      ∃ τ₆ : ℝ, 0 < τ₆ ∧ ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₆ → 0 < τ₂ → τ₂ ≤ τ₆ →
      ∃ Λ₆ : ℝ, τ₁ + τ₂ ≤ Λ₆ ∧ ∀ Λ : ℝ, Λ₆ ≤ Λ →
      ∃ b₆ : ℝ, 0 < b₆ ∧ ∀ b : ℝ, 0 < b → b ≤ b₆ →
      ∃ T₆ : ℝ, ∀ T : ℝ, T₆ ≤ T →
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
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
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹)))) :
    ∃ ε θ C K τ₁ τ₂ κ Λ b T : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ C ∧ 0 < K ∧
      0 < τ₁ ∧ 0 < τ₂ ∧ 0 < κ ∧ τ₁ + τ₂ ≤ Λ ∧ 0 < b ∧ b ≤ 1 / (2 * (Λ + τ₁ + τ₂ + 1)) ∧ 0 < T ∧
      2 * Λ * Hp.parameters.neckRadius 0 ^ 2 ≤ T ∧
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ Hp.parameters.neckRadius (u : ℝ) →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) ∧
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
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
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) := by
  obtain ⟨ε, C₁', K', τ₁', τ₂', Λ', T', κ', hε, hε2, hC₁', hK', hτ₁', hτ₂', hΛ', hT', hκ', hsub⟩ :=
    hsub86N
  obtain ⟨θ, C₆, hθ, hθ2, hC₆, hS⟩ := hSTEP ε hε hε2
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₁' C₆ := ⟨_, rfl⟩
  have hCC₆ : C₆ ≤ C := hCdef ▸ le_max_right _ _
  have hCC₁ : C₁' ≤ C := hCdef ▸ le_max_left _ _
  obtain ⟨K₆, hK₆, hS⟩ := hS C hCC₆
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max K' K₆ := ⟨_, rfl⟩
  have hKK₆ : K₆ ≤ K := hKdef ▸ le_max_right _ _
  have hKK' : K' ≤ K := hKdef ▸ le_max_left _ _
  obtain ⟨κ₆, hκ₆, hS⟩ := hS K hKK₆
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min κ' κ₆ := ⟨_, rfl⟩
  have hκpos : 0 < κ := hκdef ▸ lt_min hκ' hκ₆
  have hκκ₆ : κ ≤ κ₆ := hκdef ▸ min_le_right _ _
  have hκκ' : κ ≤ κ' := hκdef ▸ min_le_left _ _
  obtain ⟨τ₆, hτ₆, hS⟩ := hS κ hκpos hκκ₆
  obtain ⟨τ₁, hτ₁def⟩ : ∃ τ : ℝ, τ = min τ₁' τ₆ := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂def⟩ : ∃ τ : ℝ, τ = min τ₂' τ₆ := ⟨_, rfl⟩
  have hτ₁pos : 0 < τ₁ := hτ₁def ▸ lt_min hτ₁' hτ₆
  have hτ₂pos : 0 < τ₂ := hτ₂def ▸ lt_min hτ₂' hτ₆
  have hτ₁₆ : τ₁ ≤ τ₆ := hτ₁def ▸ min_le_right _ _
  have hτ₂₆ : τ₂ ≤ τ₆ := hτ₂def ▸ min_le_right _ _
  have hτ₁' : τ₁ ≤ τ₁' := hτ₁def ▸ min_le_left _ _
  have hτ₂' : τ₂ ≤ τ₂' := hτ₂def ▸ min_le_left _ _
  obtain ⟨Λ₆, -, hS⟩ := hS τ₁ τ₂ hτ₁pos hτ₁₆ hτ₂pos hτ₂₆
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = max Λ' Λ₆ := ⟨_, rfl⟩
  have hΛΛ₆ : Λ₆ ≤ Λ := hΛdef ▸ le_max_right _ _
  have hΛΛ' : Λ' ≤ Λ := hΛdef ▸ le_max_left _ _
  have hτΛ : τ₁ + τ₂ ≤ Λ := by linarith
  obtain ⟨b₆, hb₆, hS⟩ := hS Λ hΛΛ₆
  have hden : 0 < 2 * (Λ + τ₁ + τ₂ + 1) := by linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = min b₆ (1 / (2 * (Λ + τ₁ + τ₂ + 1))) := ⟨_, rfl⟩
  have hbpos : 0 < b := hbdef ▸ lt_min hb₆ (by positivity)
  have hbb₆ : b ≤ b₆ := hbdef ▸ min_le_left _ _
  have hbL : b ≤ 1 / (2 * (Λ + τ₁ + τ₂ + 1)) := hbdef ▸ min_le_right _ _
  obtain ⟨T₆, hS⟩ := hS b hbpos hbb₆
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ,
      T = max (max T' T₆) (2 * Λ * Hp.parameters.neckRadius 0 ^ 2) := ⟨_, rfl⟩
  have hTT₆ : T₆ ≤ T := hTdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hTT' : T' ≤ T := hTdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hTn : 2 * Λ * Hp.parameters.neckRadius 0 ^ 2 ≤ T := hTdef ▸ le_max_right _ _
  have hC1 : 1 ≤ C := hC₁'.trans hCC₁
  have hKpos : 0 < K := hK'.trans_le hKK'
  exact ⟨ε, θ, C, K, τ₁, τ₂, κ, Λ, b, T, hε, hε2, hθ, hθ2, hC1, hKpos, hτ₁pos, hτ₂pos, hκpos,
    hτΛ, hbpos, hbL, hT'.trans_le hTT', hTn,
    exists_traced_region_of_parameter_bounds Hp (b := b) hCC₁ hΛΛ' hTT' hK' hKK' hτ₁pos hτ₁' hτ₂pos hτ₂' hκpos hκκ'
      hsub,
    hS T hTT₆⟩

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_uniform_traced_region_bounds {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hsub86N :
    ∃ ε C₁ K τ₁ τ₂ Λ T κ₀ : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧
      τ₁ + τ₂ ≤ Λ ∧ 0 < T ∧ 0 < κ₀ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x0 : ((sliceTowerHistory s).stageAt u).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ Hp.parameters.neckRadius u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r0 ^ 2) u →
          ∀ h, C₁ * (Hp.records m i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x0 r0,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x0 (r0 / 2),
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 / 2 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
                ((sliceTowerHistory s).activeStage u) u) z ρ) →
        ∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hat : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hat) x0),
          (a : ℝ) = (u : ℝ) - τ₁ * r0 ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w)
                ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹))
    (hSTEP : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ τ₆ : ℝ, 0 < τ₆ ∧ ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₆ → 0 < τ₂ → τ₂ ≤ τ₆ →
      ∃ θ C₆ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ C₆ ∧ ∀ C : ℝ, C₆ ≤ C →
      ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ K : ℝ, K₆ ≤ K →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₆ →
      ∃ Λ₆ : ℝ, τ₁ + τ₂ ≤ Λ₆ ∧ ∀ Λ : ℝ, Λ₆ ≤ Λ →
      ∃ b₆ : ℝ, 0 < b₆ ∧ ∀ b : ℝ, 0 < b → b ≤ b₆ →
      ∃ T₆ : ℝ, ∀ T : ℝ, T₆ ≤ T →
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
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
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹)))) :
    ∃ ε θ C K τ₁ τ₂ κ Λ b T : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ C ∧ 0 < K ∧
      0 < τ₁ ∧ 0 < τ₂ ∧ 0 < κ ∧ τ₁ + τ₂ ≤ Λ ∧ 0 < b ∧ b ≤ 1 / (2 * (Λ + τ₁ + τ₂ + 1)) ∧ 0 < T ∧
      2 * Λ * Hp.parameters.neckRadius 0 ^ 2 ≤ T ∧
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ Hp.parameters.neckRadius (u : ℝ) →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) ∧
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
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
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) := by
  obtain ⟨ε, C₁', K', τ₁', τ₂', Λ', T', κ', hε, hε2, hC₁', hK', hτ₁', hτ₂', hΛ', hT', hκ', hsub⟩ :=
    hsub86N
  obtain ⟨τ₆, hτ₆, hS⟩ := hSTEP ε hε hε2
  obtain ⟨τ₁, hτ₁def⟩ : ∃ τ : ℝ, τ = min τ₁' τ₆ := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂def⟩ : ∃ τ : ℝ, τ = min τ₂' τ₆ := ⟨_, rfl⟩
  have hτ₁pos : 0 < τ₁ := hτ₁def ▸ lt_min hτ₁' hτ₆
  have hτ₂pos : 0 < τ₂ := hτ₂def ▸ lt_min hτ₂' hτ₆
  have hτ₁₆ : τ₁ ≤ τ₆ := hτ₁def ▸ min_le_right _ _
  have hτ₂₆ : τ₂ ≤ τ₆ := hτ₂def ▸ min_le_right _ _
  have hτ₁' : τ₁ ≤ τ₁' := hτ₁def ▸ min_le_left _ _
  have hτ₂' : τ₂ ≤ τ₂' := hτ₂def ▸ min_le_left _ _
  obtain ⟨θ, C₆, hθ, hθ2, hC₆, hS⟩ := hS τ₁ τ₂ hτ₁pos hτ₁₆ hτ₂pos hτ₂₆
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₁' C₆ := ⟨_, rfl⟩
  have hCC₆ : C₆ ≤ C := hCdef ▸ le_max_right _ _
  have hCC₁ : C₁' ≤ C := hCdef ▸ le_max_left _ _
  obtain ⟨K₆, hK₆, hS⟩ := hS C hCC₆
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max K' K₆ := ⟨_, rfl⟩
  have hKK₆ : K₆ ≤ K := hKdef ▸ le_max_right _ _
  have hKK' : K' ≤ K := hKdef ▸ le_max_left _ _
  obtain ⟨κ₆, hκ₆, hS⟩ := hS K hKK₆
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min κ' κ₆ := ⟨_, rfl⟩
  have hκpos : 0 < κ := hκdef ▸ lt_min hκ' hκ₆
  have hκκ₆ : κ ≤ κ₆ := hκdef ▸ min_le_right _ _
  have hκκ' : κ ≤ κ' := hκdef ▸ min_le_left _ _
  obtain ⟨Λ₆, -, hS⟩ := hS κ hκpos hκκ₆
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = max Λ' Λ₆ := ⟨_, rfl⟩
  have hΛΛ₆ : Λ₆ ≤ Λ := hΛdef ▸ le_max_right _ _
  have hΛΛ' : Λ' ≤ Λ := hΛdef ▸ le_max_left _ _
  have hτΛ : τ₁ + τ₂ ≤ Λ := by linarith
  obtain ⟨b₆, hb₆, hS⟩ := hS Λ hΛΛ₆
  have hden : 0 < 2 * (Λ + τ₁ + τ₂ + 1) := by linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = min b₆ (1 / (2 * (Λ + τ₁ + τ₂ + 1))) := ⟨_, rfl⟩
  have hbpos : 0 < b := hbdef ▸ lt_min hb₆ (by positivity)
  have hbb₆ : b ≤ b₆ := hbdef ▸ min_le_left _ _
  have hbL : b ≤ 1 / (2 * (Λ + τ₁ + τ₂ + 1)) := hbdef ▸ min_le_right _ _
  obtain ⟨T₆, hS⟩ := hS b hbpos hbb₆
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ,
      T = max (max T' T₆) (2 * Λ * Hp.parameters.neckRadius 0 ^ 2) := ⟨_, rfl⟩
  have hTT₆ : T₆ ≤ T := hTdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hTT' : T' ≤ T := hTdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hTn : 2 * Λ * Hp.parameters.neckRadius 0 ^ 2 ≤ T := hTdef ▸ le_max_right _ _
  have hC1 : 1 ≤ C := hC₁'.trans hCC₁
  have hKpos : 0 < K := hK'.trans_le hKK'
  exact ⟨ε, θ, C, K, τ₁, τ₂, κ, Λ, b, T, hε, hε2, hθ, hθ2, hC1, hKpos, hτ₁pos, hτ₂pos, hκpos,
    hτΛ, hbpos, hbL, hT'.trans_le hTT', hTn,
    exists_traced_region_of_parameter_bounds Hp (b := b) hCC₁ hΛΛ' hTT' hK' hKK' hτ₁pos hτ₁' hτ₂pos hτ₂' hκpos hκκ'
      hsub,
    hS T hTT₆⟩

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem of_unscathed {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hU :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ ≤ 1 →
      ∃ σ τ₆ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < τ₆ ∧ ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₆ → 0 < τ₂ → τ₂ ≤ τ₆ →
      ∃ θ C₆ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ C₆ ∧ ∀ C : ℝ, C₆ ≤ C →
      ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ K : ℝ, K₆ ≤ K →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₆ →
      ∃ Λ₆ : ℝ, τ₁ + τ₂ ≤ Λ₆ ∧ ∀ Λ : ℝ, Λ₆ ≤ Λ →
      ∃ b₆ : ℝ, 0 < b₆ ∧ ∀ b : ℝ, 0 < b → b ≤ b₆ →
      ∃ T₆ : ℝ, ∀ T : ℝ, T₆ ≤ T →
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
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
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        ∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₀ * (σ * r) ^ 2 ∧ ∃ K' : ℝ,
          (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
                ((sliceTowerHistory s).activeStage v) v)
                (X.point ((sliceTowerHistory s).activeStage v)
                  ((sliceTowerHistory s).activeStage_mono hav)
                  ((sliceTowerHistory s).activeStage_mono hvu)) (σ * r),
              ∃ A' : BackwardPointTrace (sliceTowerHistory s)
                  ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
                  ((sliceTowerHistory s).activeStage_mono hav) q,
                A'.isRmBoundedBy (hat := hav) K') ∧
          (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
                ((sliceTowerHistory s).activeStage v) v)
                (X.point ((sliceTowerHistory s).activeStage v)
                  ((sliceTowerHistory s).activeStage_mono hav)
                  ((sliceTowerHistory s).activeStage_mono hvu)) (σ * r),
              SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
                ((sliceTowerHistory s).activeStage v) v) q (-((σ * r) ^ 2)⁻¹)))) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ τ₆ : ℝ, 0 < τ₆ ∧ ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₆ → 0 < τ₂ → τ₂ ≤ τ₆ →
      ∃ θ C₆ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ C₆ ∧ ∀ C : ℝ, C₆ ≤ C →
      ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ K : ℝ, K₆ ≤ K →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₆ →
      ∃ Λ₆ : ℝ, τ₁ + τ₂ ≤ Λ₆ ∧ ∀ Λ : ℝ, Λ₆ ≤ Λ →
      ∃ b₆ : ℝ, 0 < b₆ ∧ ∀ b : ℝ, 0 < b → b ≤ b₆ →
      ∃ T₆ : ℝ, ∀ T : ℝ, T₆ ≤ T →
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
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
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) := by
  intro ε hε hε2
  have hω : 0 < euclideanUnitBallVolume 3 := euclideanUnitBallVolume_pos 3
  have hw : 0 < (1 - ε) * euclideanUnitBallVolume 3 := mul_pos (by linarith) hω
  obtain ⟨τ₀, c, T₁, ρ, B, hτ₀, hτ₀1, hc, hcτ, hT₁, hρ, hB, henl⟩ :=
    enlarged_rm_bound_of_analytic_surgery_profile.{u} Hp 1 one_pos hw
  obtain ⟨σ, τ₆', hσ, hσ1, hτ₆', hU1⟩ := hU ε hε hε2 τ₀ hτ₀ hτ₀1
  have hBp : 0 < B + 16 := by linarith
  have hσ2 : 0 < σ ^ 2 := by positivity
  refine ⟨min τ₆' (min (c * σ ^ 2 / 4) (σ ^ 2 / (64 * (B + 16)))),
    lt_min hτ₆' (lt_min (by positivity) (by positivity)), ?_⟩
  intro τ₁ τ₂ hτ₁ hτ₁6 hτ₂ hτ₂6
  obtain ⟨hτ₁a, hτ₁b, hτ₁c⟩ : τ₁ ≤ τ₆' ∧ τ₁ ≤ c * σ ^ 2 / 4 ∧
      τ₁ ≤ σ ^ 2 / (64 * (B + 16)) := by
    simp only [le_min_iff] at hτ₁6
    exact ⟨hτ₁6.1, hτ₁6.2.1, hτ₁6.2.2⟩
  obtain ⟨hτ₂a, hτ₂b, hτ₂c⟩ : τ₂ ≤ τ₆' ∧ τ₂ ≤ c * σ ^ 2 / 4 ∧
      τ₂ ≤ σ ^ 2 / (64 * (B + 16)) := by
    simp only [le_min_iff] at hτ₂6
    exact ⟨hτ₂6.1, hτ₂6.2.1, hτ₂6.2.2⟩
  obtain ⟨θ, C₆, hθ, hθ2, hC₆, hU2⟩ := hU1 τ₁ τ₂ hτ₁ hτ₁a hτ₂ hτ₂a
  refine ⟨θ, C₆, hθ, hθ2, hC₆, fun C hC => ?_⟩
  obtain ⟨K₆, hK₆, hU3⟩ := hU2 C hC
  refine ⟨max K₆ (B / σ ^ 2), lt_max_of_lt_left hK₆, fun K hK => ?_⟩
  obtain ⟨hK6, hKB⟩ := max_le_iff.mp hK
  obtain ⟨κ₆, hκ₆, hU4⟩ := hU3 K hK6
  refine ⟨min κ₆ (σ / 4), lt_min hκ₆ (by positivity), fun κ hκ hκ6 => ?_⟩
  obtain ⟨hκa, hκb⟩ := le_min_iff.mp hκ6
  obtain ⟨Λ₆, hΛ₆, hU5⟩ := hU4 κ hκ hκa
  refine ⟨Λ₆, hΛ₆, fun Λ hΛ => ?_⟩
  obtain ⟨b₆, hb₆, hU6⟩ := hU5 Λ hΛ
  refine ⟨min b₆ (min (1 / 2) (ρ / 2)),
    lt_min hb₆ (lt_min (by norm_num) (by positivity)), fun b hb hb6 => ?_⟩
  obtain ⟨hba, hbb, hbc⟩ : b ≤ b₆ ∧ b ≤ 1 / 2 ∧ b ≤ ρ / 2 := by
    simp only [le_min_iff] at hb6
    exact ⟨hb6.1, hb6.2.1, hb6.2.2⟩
  obtain ⟨T₆, hU7⟩ := hU6 b hb hba
  refine ⟨max T₆ (2 * T₁), fun T hT => ?_⟩
  obtain ⟨hT6, hT1⟩ := max_le_iff.mp hT
  have hdatum := hU7 T hT6
  intro s hTs u hTu hus hreg x r hr hneck hrb hguard hsec hvol hIH
  obtain ⟨a, hau, X, ha, K', hSF, hsecU⟩ :=
    hdatum s hTs u hTu hus hreg x r hr hneck hrb hguard hsec hvol hIH
  have hr0 : 0 < σ * r := mul_pos hσ hr
  have hσr : σ * r ≤ r := mul_le_of_le_one_left hr.le hσ1
  have hvol0 : ENNReal.ofReal (((1 - ε) * euclideanUnitBallVolume 3) * (σ * r) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage u) u) x (σ * r) :=
    hvol x (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ x hr) (σ * r) hr0 hσr
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hrm : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a ≤ v) (hvt : v ≤ u),
      (u : ℝ) - c * (σ * r) ^ 2 ≤ v →
      ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v)
          (X.point ((sliceTowerHistory s).activeStage v)
            ((sliceTowerHistory s).activeStage_mono hav)
            ((sliceTowerHistory s).activeStage_mono hvt)) (20 * (1 * (σ * r))),
        Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) q 4
          (metricRm04At ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) q)) ≤ B / (σ * r) ^ 2 := by
    intro v hav hvt hv q hq
    obtain ⟨hTv, hrv⟩ := window hu0 hr hσ hσ1 hcτ hτ₀1 hb hbb hbc hρ hrb hT₁ hT1 hTu
      v.2.1 hv
    exact henl s u hus a hau x X (σ * r) K' hr0 ha hSF hsecU hvol0 v hav hvt hv hTv hrv q hq
  have hX0 : 0 ≤ (σ * r) ^ 2 := sq_nonneg _
  have hcX : c * (σ * r) ^ 2 ≤ τ₀ * (σ * r) ^ 2 := mul_le_mul_of_nonneg_right hcτ hX0
  have hcX0 : 0 ≤ c * (σ * r) ^ 2 := mul_nonneg hc.le hX0
  have h1 : τ₁ * r ^ 2 ≤ c * (σ * r) ^ 2 / 4 :=
    calc τ₁ * r ^ 2 ≤ c * σ ^ 2 / 4 * r ^ 2 := mul_le_mul_of_nonneg_right hτ₁b (sq_nonneg r)
      _ = c * (σ * r) ^ 2 / 4 := by ring
  have h2 : τ₂ * r ^ 2 ≤ c * (σ * r) ^ 2 / 4 :=
    calc τ₂ * r ^ 2 ≤ c * σ ^ 2 / 4 * r ^ 2 := mul_le_mul_of_nonneg_right hτ₂b (sq_nonneg r)
      _ = c * (σ * r) ^ 2 / 4 := by ring
  have ha'ge : (a : ℝ) ≤ (u : ℝ) - τ₁ * r ^ 2 := by rw [ha]; linarith
  let a' : Icc (0 : ℝ) (sliceTowerHistory s).horizon :=
    ⟨(u : ℝ) - τ₁ * r ^ 2, a.2.1.trans ha'ge,
      (sub_le_self _ (by positivity)).trans u.2.2⟩
  have haa' : a ≤ a' := ha'ge
  have ha'u : a' ≤ u := show (u : ℝ) - τ₁ * r ^ 2 ≤ u from sub_le_self _ (by positivity)
  refine ⟨a', ha'u, X.restrictFirst ((sliceTowerHistory s).activeStage_mono haa')
    ((sliceTowerHistory s).activeStage_mono ha'u), rfl, ?_⟩
  intro w haw hwu
  have hKb : B / (σ * r) ^ 2 ≤ K * (r ^ 2)⁻¹ := by
    have e : B / (σ * r) ^ 2 = B / σ ^ 2 * (r ^ 2)⁻¹ := by
      rw [mul_pow]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hKB (by positivity)
  have hδs : τ₂ * r ^ 2 ≤ (σ * r) ^ 2 / (64 * (B + 16)) :=
    calc τ₂ * r ^ 2 ≤ σ ^ 2 / (64 * (B + 16)) * r ^ 2 :=
          mul_le_mul_of_nonneg_right hτ₂c (sq_nonneg r)
      _ = (σ * r) ^ 2 / (64 * (B + 16)) := by rw [mul_pow]; ring
  have hac : (a : ℝ) ≤ (u : ℝ) - c * (σ * r) ^ 2 := by rw [ha]; linarith
  have hwcond : (u : ℝ) - c * (σ * r) ^ 2 + τ₂ * r ^ 2 ≤ w := by
    have hw' : (a' : ℝ) ≤ w := haw
    have h3 : (a' : ℝ) = (u : ℝ) - τ₁ * r ^ 2 := rfl
    linarith
  have hκr4 : κ * r ≤ σ * r / 4 :=
    calc κ * r ≤ σ / 4 * r := mul_le_mul_of_nonneg_right hκb hr.le
      _ = σ * r / 4 := by ring
  exact traced_region (sliceTowerHistory s) hau X hr0 hB (by positivity)
    (mul_pos hκ hr) hκr4 hδs hKb hac hSF hrm w (haa'.trans haw) hwu hwcond

end DifferentialGeometry.RicciFlow.LongTime
end
end

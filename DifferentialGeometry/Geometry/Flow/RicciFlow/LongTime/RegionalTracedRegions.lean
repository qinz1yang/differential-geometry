module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionsOfRegularModelProfile
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegionalScalarCurvatureBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_regionalVolumeAndCurvatureBounds :
    ∀ w : ℝ, 0 < w → ∃ τ₈₂ M : ℝ, 0 < τ₈₂ ∧ τ₈₂ ≤ 1 ∧ 0 < M ∧
      (∀ (H : ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
          (r0 τ : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
            (H.activeStage_mono hat) x0),
          0 < r0 → 0 < τ → τ ≤ τ₈₂ → (a : ℝ) = top - τ * r0 ^ 2 →
          Reg H hat X r0 →
          ENNReal.ofReal (w * r0 ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
          ENNReal.ofReal (w * (r0 / 4) ^ 3 / 10) ≤
            ballVolume (H.stageMetric (H.activeStage a) a)
              (X.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) (r0 / 4)) ∧
      (∀ (H : ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
          (r0 : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
            (H.activeStage_mono hat) x0),
          0 < r0 → (a : ℝ) = top - τ₈₂ / 2 * r0 ^ 2 →
          Reg H hat X r0 →
          ENNReal.ofReal (w * r0 ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
            (top : ℝ) - τ₈₂ / 2 * r0 ^ 2 / 2 ≤ v →
            ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
                (r0 / 4),
              Real.sqrt (normSq0S (H.stageMetric (H.activeStage v) v) q 4
                  (metricRm04At (H.stageMetric (H.activeStage v) v) q)) ≤ M / r0 ^ 2) := by
  intro w hw
  obtain ⟨τ₀, K₀, hτ₀, hτ₀1, hK₀, hmain⟩ := quarter_ball_scalar_and_volume_bound_of_regional_input.{u} w hw
  refine ⟨τ₀, 2 * Real.sqrt 3 * (K₀ / τ₀ + 2), hτ₀, hτ₀1, by positivity, ?_, ?_⟩
  · intro H top x0 r0 τ a hat X hr0 hτ hττ ha hReg hvol
    obtain ⟨hev, ⟨K, hfin⟩, hsec⟩ := regInput_of_reg H hat X hReg
    exact (hmain H top x0 r0 τ K a hat X hr0 hτ hττ ha (hev r0 le_rfl) hfin hsec hvol).2
  · intro H top x0 r0 a hat X hr0 ha hReg hvol v hav hvt hv q hq
    obtain ⟨hev, ⟨K, hfin⟩, hsec⟩ := regInput_of_reg H hat X hReg
    have hD : 0 < τ₀ / 2 := by positivity
    obtain ⟨h1, -⟩ := hmain H top x0 r0 (τ₀ / 2) K a hat X hr0 hD (by linarith) ha
      (hev r0 le_rfl) hfin hsec hvol
    have hp : 0 ≤ τ₀ * r0 ^ 2 := by positivity
    have hv' : (top : ℝ) - 3 / 4 * (τ₀ / 2) * r0 ^ 2 ≤ v := by nlinarith
    have hR := h1 v hav hvt hv' q hq
    have hqr0 : q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0 :=
      riemannianBallOf_mono _ _ (by linarith) hq
    have hRm := DimensionThree.normSq0S_metricRm04At_le_of_sectional_lower_scalar_upper _ q (κ := (r0 ^ 2)⁻¹)
      (Λ := K₀ * (τ₀ / 2)⁻¹ * (r0 ^ 2)⁻¹) (by positivity) (by positivity) (hsec v hav hvt q hqr0) hR
    have hc : 0 ≤ 2 * Real.sqrt 3 * (K₀ * (τ₀ / 2)⁻¹ * (r0 ^ 2)⁻¹ / 2 + 2 * (r0 ^ 2)⁻¹) := by
      positivity
    refine (Real.sqrt_le_sqrt hRm).trans (le_of_eq ?_)
    rw [Real.sqrt_sq hc]
    have hτ₀' : τ₀ ≠ 0 := hτ₀.ne'
    have hr0' : r0 ≠ 0 := hr0.ne'
    field_simp

theorem tracedRegionStep_of_region {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hprof : Hp.parameters.modelAccuracy ≤ (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ θ τ₆ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < τ₆ ∧
      ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₆ → 0 < τ₂ → τ₂ ≤ τ₆ →
      ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ K : ℝ, K₆ ≤ K →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₆ →
      ∃ C₆ Λ₆ : ℝ, 1 ≤ C₆ ∧ τ₁ + τ₂ ≤ Λ₆ ∧ ∀ C : ℝ, C₆ ≤ C → ∀ Λ : ℝ, Λ₆ ≤ Λ →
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
              ballVolume ((sliceTowerHistory s).stageMetric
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
                ballVolume ((sliceTowerHistory s).stageMetric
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
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) :=
  exists_tracedRegion_of_seed_and_regionalCurvatureBound Hp (hSeed Hp) (regular_trace_extension_of_strip_seed Hp hdec hprof) exists_regionalVolumeAndCurvatureBounds

theorem exists_tracedRegion_of_regularSlice {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (hprof : Hp.parameters.modelAccuracy ≤ (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius) :
    ∃ ε C₁ K τ₁ τ₂ κ₀ b T : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧
      0 < κ₀ ∧ 0 < b ∧ (τ₁ + τ₂) * b ^ 2 ≤ 1 / 2 ∧ 0 < T ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (x0 : (s.history.stageAt (sliceTop s)).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ b * Real.sqrt s.time →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, C₁ * (Hp.records n i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          SectionalBoundedBelowAt
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
            q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
                z ρ) →
        ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop s)
          (X : BackwardPointTrace s.history (s.history.activeStage a)
            (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) x0),
          (a : ℝ) = s.time - τ₁ * r0 ^ 2 ∧
          ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u) (hut : u ≤ sliceTop s),
            s.history.isTracedRegion u
              (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                (s.history.activeStage_mono hut))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹) :=
  exists_uniform_traced_regions_of_regular_model_profile Hp hdec hP2 hprof exists_regionalVolumeAndCurvatureBounds

end DifferentialGeometry.RicciFlow.LongTime

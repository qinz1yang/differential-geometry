module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgeryGuardWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionMonotonicity
public import DifferentialGeometry.Analysis.Order.WellFounded

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology
   DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u


theorem minimal_bad_history (H : EventData.ObservedHistory.{u})
    (D G : ∀ v : Icc (0 : ℝ) H.horizon, (H.stageAt v).Carrier → ℝ → Prop) {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hfloor : ∀ v y r, D v y r → ρ ≤ r)
    (hstep : ∀ v y r, D v y r →
      (∀ (w : Icc (0 : ℝ) H.horizon) (z : (H.stageAt w).Carrier) (r' : ℝ), (w : ℝ) ≤ v →
        0 ≤ r' → r' ≤ θ * r → D w z r' → G w z r') → G v y r) :
    ∀ v y r, D v y r → G v y r := fun v y r hD =>
  DifferentialGeometry.Analysis.minimal_bad_induction (ι := Σ v : Icc (0 : ℝ) H.horizon, (H.stageAt v).Carrier × ℝ)
    (fun i => (i.1 : ℝ)) (fun i => i.2.2) (fun i => D i.1 i.2.1 i.2.2)
    (fun i => G i.1 i.2.1 i.2.2) hρ hθ hθ1 (fun i _ => i.1.2.1) (fun _ hi => hfloor _ _ _ hi)
    (fun _ hi hIH => hstep _ _ _ hi fun w z r' hw hr' hrr hD' => hIH ⟨w, z, r'⟩ hw hr' hrr hD')
    ⟨v, y, r⟩ hD

theorem tracedRegion_mono {H : EventData.ObservedHistory.{u}} {U : Icc (0 : ℝ) H.horizon}
    {x : (H.stageAt U).Carrier} {r κ τ₁ τ₂ K κ' τ₁' τ₂' K' : ℝ} (hr : 0 < r)
    (hκ' : 0 < κ') (hκ : κ' ≤ κ) (hτ₁' : 0 < τ₁') (hτ₁ : τ₁' ≤ τ₁) (hτ₂' : 0 < τ₂')
    (hτ₂ : τ₂' ≤ τ₂) (hK : 0 ≤ K) (hKK : K ≤ K')
    (hG : ∃ (a : Icc (0 : ℝ) H.horizon) (hau : a ≤ U)
      (X : BackwardPointTrace H (H.activeStage a) (H.activeStage U) (H.activeStage_mono hau) x),
      (a : ℝ) = U - τ₁ * r ^ 2 ∧
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ U),
        H.isTracedRegion v (X.point (H.activeStage v) (H.activeStage_mono hav)
          (H.activeStage_mono hvu)) (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹)) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hau : a ≤ U)
      (X : BackwardPointTrace H (H.activeStage a) (H.activeStage U) (H.activeStage_mono hau) x),
      (a : ℝ) = U - τ₁' * r ^ 2 ∧
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ U),
        H.isTracedRegion v (X.point (H.activeStage v) (H.activeStage_mono hav)
          (H.activeStage_mono hvu)) (κ' * r) (τ₂' * r ^ 2) (K' * (r ^ 2)⁻¹) := by
  obtain ⟨a, hau, X, ha, hfam⟩ := hG
  have hr2 : 0 < r ^ 2 := by positivity
  have hle : (a : ℝ) ≤ (U : ℝ) - τ₁' * r ^ 2 := by
    rw [ha]; nlinarith
  have hb0 : 0 ≤ (U : ℝ) - τ₁' * r ^ 2 := a.2.1.trans hle
  have hbU' : (U : ℝ) - τ₁' * r ^ 2 ≤ U := by nlinarith
  let b : Icc (0 : ℝ) H.horizon := ⟨(U : ℝ) - τ₁' * r ^ 2, hb0, hbU'.trans U.2.2⟩
  have hab : a ≤ b := hle
  have hbU : b ≤ U := hbU'
  refine ⟨b, hbU, X.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbU), rfl, ?_⟩
  exact traced_family_mono (hat := hau) X hfam hab hbU (by positivity)
    (mul_le_mul_of_nonneg_right hκ hr.le) (by positivity)
    (mul_le_mul_of_nonneg_right hτ₂ hr2.le) (by positivity)
    (mul_le_mul_of_nonneg_right hKK (inv_nonneg.mpr hr2.le))

theorem exists_uniform_traced_regions_on_slice {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (s : RegularSlice F.observation) {ε θ C K τ₁ τ₂ κ Λ b T : ℝ} (hθ1 : θ ≤ 1 / 2)
    (hΛ : 0 < Λ) (hΛb : Λ * b ^ 2 ≤ 1 / 2) (hTs : T ≤ s.time)
    (hbase :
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
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹)))
    (hind : ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ),
      ((u : ℝ) ≤ s.time ∧ s.time / 2 ≤ (u : ℝ) - Λ * r ^ 2 ∧
      θ * Hp.parameters.neckRadius s.time ≤ r ∧ r ≤ b * Real.sqrt u ∧ (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) ∧
      (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
        SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) ∧
      (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
          ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ)) →
      (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
        (X : BackwardPointTrace (sliceTowerHistory s)
          ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
          ((sliceTowerHistory s).activeStage_mono hau) x),
        (a : ℝ) = u - τ₁ * r ^ 2 ∧
        ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
          (sliceTowerHistory s).isTracedRegion w
            (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
              ((sliceTowerHistory s).activeStage_mono hwu))
            (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) :
    ∀ (x0 : (s.history.stageAt (sliceTop s)).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ b * Real.sqrt s.time →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, C * (Hp.records n i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          SectionalBoundedBelowAt
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
            q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
                z ρ) →
        ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop s)
          (X : BackwardPointTrace s.history (s.history.activeStage a)
            (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) x0),
          (a : ℝ) = s.time - τ₁ * r0 ^ 2 ∧
          ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u) (hut : u ≤ sliceTop s),
            s.history.isTracedRegion u
              (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                (s.history.activeStage_mono hut))
              (κ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹) := by
  intro x0 r0 hr0 hr0b hguard hsec hvol
  have ht₀ : 0 < s.time := s.positive
  have hneck : 0 < Hp.parameters.neckRadius s.time := Hp.parameters.neckRadius_pos _ ht₀.le
  have hsecN := sectional_slice_to_tower s (sliceTop s) x0 r0 _ hsec
  have hvolN := volume_slice_to_tower s (sliceTop s) x0 r0 ε hvol
  have hr0sq : r0 ^ 2 ≤ b ^ 2 * s.time := by
    have h1 : r0 ^ 2 ≤ (b * Real.sqrt s.time) ^ 2 := pow_le_pow_left₀ hr0.le hr0b 2
    rwa [mul_pow, Real.sq_sqrt ht₀.le] at h1
  have hΛr0 : Λ * r0 ^ 2 ≤ s.time / 2 := by
    have h1 : Λ * r0 ^ 2 ≤ Λ * (b ^ 2 * s.time) := mul_le_mul_of_nonneg_left hr0sq hΛ.le
    nlinarith
  have hUval : (((restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) : Icc (0 : ℝ) (sliceTowerHistory s).horizon) : ℝ) = s.time := rfl
  have hregU : 0 < (((restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) : Icc (0 : ℝ) (sliceTowerHistory s).horizon) : ℝ) ∧
      (((restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) : Icc (0 : ℝ) (sliceTowerHistory s).horizon) : ℝ) ∉ F.observation.eventTimes := ⟨ht₀, s.regular⟩
  have hGoodN : (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)))
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)))
            ((sliceTowerHistory s).activeStage_mono hau) (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) x0)),
          (a : ℝ) = (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) - τ₁ * r0 ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s))),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹)) := by
    by_cases hr0n : r0 ≤ Hp.parameters.neckRadius s.time
    · exact hbase s hTs (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) hTs le_rfl hregU (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) x0) r0 hr0 hr0n hr0b
        (guardWin_of_guardHalf Hp hΛr0 hguard) hsecN hvolN
    · push Not at hr0n
      have hθn : θ * Hp.parameters.neckRadius s.time ≤ r0 :=
        le_trans (mul_le_of_le_one_left hneck.le (by linarith)) hr0n.le
      have hwinU : s.time / 2 ≤ (((restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) : Icc (0 : ℝ) (sliceTowerHistory s).horizon) : ℝ) - Λ * r0 ^ 2 := by
        rw [hUval]; linarith
      have hrbU : r0 ≤ b * Real.sqrt (((restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) : Icc (0 : ℝ) (sliceTowerHistory s).horizon) : ℝ) := by
        rw [hUval]; exact hr0b
      exact hind (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) x0) r0 ⟨hUval.le, hwinU, hθn, hrbU, hregU, hsecN, hvolN⟩
  obtain ⟨a', ha'U, X', ha', hfam'⟩ := hGoodN
  exact tracedFamily_slice_of_tower s ⟨(a' : ℝ), a'.2.1, le_trans ha'U (sliceTop s).2.2⟩
    ha'U ha' X' hfam'

end DifferentialGeometry.RicciFlow.LongTime

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedFamily
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceRegionBarrierTower

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
   DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
  DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

private theorem tube_time_scale (τ r : ℝ) :
    (1600 * τ) * (r / 40) ^ 2 = τ * r ^ 2 := by
  ring

private theorem tube_product_scale (τ K : ℝ) :
    9 * K * (1600 * (τ + τ)) = τ * (28800 * K) := by
  ring

private theorem tube_exp_bound {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (h28 : τ * (28800 * K) ≤ 1 / 2) : Real.exp (9 * K * (1600 * τ)) < 2 := by
  have hx0 : 0 < 9 * K * (1600 * τ) := by positivity
  have hx1 : 9 * K * (1600 * τ) ≤ 1 / 4 := by
    have : 9 * K * (1600 * τ) = τ * (28800 * K) / 2 := by ring
    linarith only [this, h28]
  have h := Real.exp_bound_div_one_sub_of_interval' hx0 (by linarith only [hx1])
  have : 1 / (1 - 9 * K * (1600 * τ)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith only [hx1])]
    linarith only [hx1]
  linarith only [h, this]

private theorem tube_depth_bound {τ θ a ρ R : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (ha1 : a ≤ 1) (hρ : 0 < ρ)
    (hρR : ρ ≤ R) (hR : 0 < R) (hb : a ≤ θ / (2 * τ) / R ^ 2) :
    (1600 * (τ + τ)) * (a * ρ / 40) ^ 2 ≤ θ := by
  have h1 : a * R ^ 2 ≤ θ / (2 * τ) := (le_div_iff₀ (by positivity)).mp hb
  have hRR : ρ ^ 2 ≤ R ^ 2 := by gcongr
  have hasq : a ^ 2 ≤ a := by nlinarith only [ha, ha1]
  have hB : (a * ρ) ^ 2 ≤ θ / (2 * τ) := by
    calc (a * ρ) ^ 2 = a ^ 2 * ρ ^ 2 := by ring
      _ ≤ a * R ^ 2 := by
        calc a ^ 2 * ρ ^ 2 ≤ a * ρ ^ 2 := by gcongr
          _ ≤ a * R ^ 2 := by gcongr
      _ ≤ θ / (2 * τ) := h1
  have h2 : (2 * τ) * (a * ρ) ^ 2 ≤ θ := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp hB
    linarith only [this]
  rw [tube_time_scale]
  linarith only [h2]

private theorem tube_curvature_scale (K r : ℝ) (hr : 0 < r) :
    K / (r / 40) ^ 2 = 1600 * K * (r ^ 2)⁻¹ := by
  field_simp [hr.ne']
  ring

theorem hFEcore_of_trace_T
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hFront : ∀ (θ Dcap : ℝ), DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < Dcap → ∃ (Tf εFr : ℝ), 0 < εFr ∧
      ∀ s : RegularSlice F.observation, Tf ≤ s.time → ∀ T₀ : ℝ, Tf ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (sliceHistory F s).eventCount,
          T₀ - θ ≤ (sliceHistory F s).time i.succ →
          GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εFr → 4 ≤ pp.modelOrder →
        (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b)) →
      ∀ (j : Fin (sliceHistory F s).eventCount)
        (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ),
        ∀ y ∈ frontier (range ((sliceHistory F s).toHistory.event j).oldOutput),
          ∃ (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
            ((records j hj).static b).window x = y ∧ ‖x.val‖ < Dcap - 1 + 1)
    (hshift : ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∀ (θ Dcap C0 : ℝ), 0 < θ → 0 < C0 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < Dcap → ∀ K : ℝ, 0 < K →
      ∃ (bH TH θH εH : ℝ), 0 < bH ∧ 0 < θH ∧ 0 < εH ∧
      ∀ s : RegularSlice F.observation, TH ≤ s.time → ∀ T₀ : ℝ, TH ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (sliceHistory F s).eventCount,
          T₀ - θ ≤ (sliceHistory F s).time i.succ →
          GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εH → 4 ≤ pp.modelOrder →
        (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b)) →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ bH * Real.sqrt s.time →
        (∃ n, ∃ i : Fin (F.tower.history n).eventCount, ∃ h,
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time ∧
          ρ < Λ * (Hp.records n i).nominalRadius h) →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
        (∀ x ∈ riemannianBallOf s.metric p (2 * ρ), metricScalarAt s.metric x ≤ C0 / ρ ^ 2) →
        ∀ q ∈ riemannianBallOf s.metric p ρ,
          ¬ (∃ (j : Fin (sliceHistory F s).eventCount)
            (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
            (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
            (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
              (Fin.last (sliceHistory F s).eventCount) hl q)
            (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
            B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧
              ‖x.val‖ < Dcap + 1 ∧
              s.time - (sliceHistory F s).time j.succ ≤
                θ * (((records j hj).static b).neck.scale)⁻¹) →
          ∀ θ' : ℝ, 0 < θ' → θ' ≤ θH → ∀ τ : ℝ, 0 < τ → 9 * K * τ ≤ 1 →
          ∀ (j : Fin (sliceHistory F s).eventCount)
            (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
            (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
              (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) q)
            (_ : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
              (hav : towerIdx s j.succ ≤ (sliceTowerHistory s).activeStage v)
              (hvt : (sliceTowerHistory s).activeStage v ≤
                towerIdx s (Fin.last (sliceHistory F s).eventCount)),
              v.val ≤ s.time →
              ∀ q ∈ riemannianBallOf
                ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v)
                ((towerTrace s B).point ((sliceTowerHistory s).activeStage v) hav hvt) (20 * (θ' * ρ / 40)),
              Real.sqrt (normSq0S
                ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q 4
                (metricRm04At
                  ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q)) ≤ K / (θ' * ρ / 40) ^ 2)
            (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius), ‖x.val‖ < Dcap - 1 + 1 →
            ((records j hj).static b).window x ∈
              riemannianBallOf ((sliceHistory F s).toHistory.event j).outputMetric
                (B.point j.succ le_rfl (Fin.le_last _)) (20 * (θ' * ρ / 40)) →
            metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
              (((records j hj).static b).window x) ≤ 9 * K / (θ' * ρ / 40) ^ 2 →
            s.time - (sliceHistory F s).time j.succ < τ * (θ' * ρ / 40) ^ 2 →
            40 * (θ' * ρ / 40) * Real.sqrt ((records j hj).static b).neck.scale ≤ 1)
    (hTrace : ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∀ (θ Dcap C0 : ℝ), 0 < θ → 0 < C0 → DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < Dcap →
          ∃ (K' τ₀ : ℝ), 0 < K' ∧ 0 < τ₀ ∧ ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₀ → 0 < τ₂ → τ₂ ≤ τ₀ →
          ∃ (bF TF θ₁ εF : ℝ), 0 < bF ∧ 0 < TF ∧ 0 < θ₁ ∧ 0 < εF ∧
          ∀ s : RegularSlice F.observation, TF ≤ s.time → ∀ T₀ : ℝ, TF ≤ T₀ → T₀ ≤ s.time →
          ∀ (pp : CutoffParameters)
            (records : ∀ i : Fin (sliceHistory F s).eventCount,
              T₀ - θ ≤ (sliceHistory F s).time i.succ →
              GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
            pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
            pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
            32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
            pp.modelAccuracy ≤ εF → 4 ≤ pp.modelOrder →
            (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b)) →
          ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ bF * Real.sqrt s.time →
            (∃ n, ∃ i : Fin (F.tower.history n).eventCount, ∃ h,
              (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time ∧
              ρ < Λ * (Hp.records n i).nominalRadius h) →
            (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
            (∀ q ∈ riemannianBallOf s.metric p ρ,
              SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
            ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
            (∀ x ∈ riemannianBallOf s.metric p (2 * ρ), metricScalarAt s.metric x ≤ C0 / ρ ^ 2) →
            ∀ q ∈ riemannianBallOf s.metric p ρ,
              ¬ (∃ (j : Fin (sliceHistory F s).eventCount)
                (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
                (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
                (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
                  (Fin.last (sliceHistory F s).eventCount) hl q)
                (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
                (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
                B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧
                  ‖x.val‖ < Dcap + 1 ∧
                  s.time - (sliceHistory F s).time j.succ ≤
                    θ * (((records j hj).static b).neck.scale)⁻¹) →
            ∀ θ' : ℝ, 0 < θ' → θ' ≤ θ₁ → ∀ q' : (s.history.stageAt (sliceTop s)).Carrier, HEq q' q →
              ∃ (a₀ : Icc (0 : ℝ) s.history.horizon) (hat : a₀ ≤ sliceTop s)
                (X : BackwardPointTrace s.history (s.history.activeStage a₀)
                  (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) q'),
                (a₀ : ℝ) = s.time - (τ₁ + τ₂) * (θ' * ρ) ^ 2 ∧
                ∀ (v : Icc (0 : ℝ) s.history.horizon) (hav : a₀ ≤ v) (hvt : v ≤ sliceTop s),
                  ∀ z ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v)
                    (X.point (s.history.activeStage v) (s.history.activeStage_mono hav)
                      (s.history.activeStage_mono hvt)) (20 * (θ' * ρ / 40)),
                    Real.sqrt (normSq0S (s.history.stageMetric (s.history.activeStage v) v) z 4
                      (metricRm04At (s.history.stageMetric (s.history.activeStage v) v) z)) ≤
                      K' / (θ' * ρ / 40) ^ 2) :
    ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∀ (θ Dcap C0 : ℝ), 0 < θ → 0 < C0 → DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < Dcap →
          ∃ (bF TF K τ₁ τ₂ θ₁ εF : ℝ), 0 < bF ∧ 0 < TF ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < θ₁ ∧ 0 < εF ∧
          ∀ s : RegularSlice F.observation, TF ≤ s.time → ∀ T₀ : ℝ, TF ≤ T₀ → T₀ ≤ s.time →
          ∀ (pp : CutoffParameters)
            (records : ∀ i : Fin (sliceHistory F s).eventCount,
              T₀ - θ ≤ (sliceHistory F s).time i.succ →
              GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
            pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
            pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
            32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
            pp.modelAccuracy ≤ εF → 4 ≤ pp.modelOrder →
            (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b)) →
          ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ bF * Real.sqrt s.time →
            (∃ n, ∃ i : Fin (F.tower.history n).eventCount, ∃ h,
              (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time ∧
              ρ < Λ * (Hp.records n i).nominalRadius h) →
            (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
            (∀ q ∈ riemannianBallOf s.metric p ρ,
              SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
            ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
            (∀ x ∈ riemannianBallOf s.metric p (2 * ρ), metricScalarAt s.metric x ≤ C0 / ρ ^ 2) →
            ∀ q ∈ riemannianBallOf s.metric p ρ,
              ¬ (∃ (j : Fin (sliceHistory F s).eventCount)
                (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
                (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
                (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
                  (Fin.last (sliceHistory F s).eventCount) hl q)
                (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
                (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
                B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧
                  ‖x.val‖ < Dcap + 1 ∧
                  s.time - (sliceHistory F s).time j.succ ≤
                    θ * (((records j hj).static b).neck.scale)⁻¹) →
            ∀ θ' : ℝ, 0 < θ' → θ' ≤ θ₁ → ∀ q' : (s.history.stageAt (sliceTop s)).Carrier, HEq q' q →
              ∃ (a' : Icc (0 : ℝ) s.history.horizon) (hat : a' ≤ sliceTop s)
                (X : BackwardPointTrace s.history (s.history.activeStage a')
                  (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) q'),
                (a' : ℝ) = s.time - τ₁ * (θ' * ρ) ^ 2 ∧
                (∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a' ≤ u) (hut : u ≤ sliceTop s),
                  s.history.isTracedRegion u
                    (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                      (s.history.activeStage_mono hut))
                    (θ' * ρ / 40) (τ₂ * (θ' * ρ) ^ 2) (K * ((θ' * ρ) ^ 2)⁻¹)) := by
  intro w hw Λ hΛ θ Dcap C0 hθ hC0 hDcap
  obtain ⟨ε₀', c₀, hε₀', hc₀, hscaleR⟩ := hscale_of_record.{u}
  obtain ⟨Tf, εFr, hεFr, hFr⟩ := hFront θ Dcap hDcap
  clear hFront
  obtain ⟨T₁, hT₁, hmic⟩ := micro_scale_le_neckRadius Hp Λ 1 (by linarith only [hΛ]) one_pos
  obtain ⟨K', τ₀, hK', hτ₀, hTr⟩ := hTrace w hw Λ hΛ θ Dcap C0 hθ hC0 hDcap
  clear hTrace
  obtain ⟨bH, TH, θH, εH, hbH, hθH, hεH, hHs⟩ := hshift w hw Λ hΛ θ Dcap C0 hθ hC0 hDcap K' hK'
  clear hshift
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hD3 : 3 < Dcap := by linarith only [hte, hDcap]
  set τs : ℝ := min τ₀ (min (c₀ * θ) (1 / 2) / (28800 * K'))
  have h28800K : 0 < 28800 * K' := mul_pos (by norm_num) hK'
  have hτs : 0 < τs :=
    lt_min hτ₀ (div_pos (lt_min (mul_pos hc₀ hθ) (by norm_num)) h28800K)
  have hτs₀ : τs ≤ τ₀ := min_le_left _ _
  have h28 : τs * (28800 * K') ≤ min (c₀ * θ) (1 / 2) :=
    (le_div_iff₀ h28800K).mp (min_le_right _ _)
  have h28a : τs * (28800 * K') ≤ c₀ * θ := h28.trans (min_le_left _ _)
  have h28b : τs * (28800 * K') ≤ 1 / 2 := h28.trans (min_le_right _ _)
  obtain ⟨bF, TFt, θ₁t, εFt, hbF, -, hθ₁t, hεFt, hTr'⟩ := hTr τs τs hτs hτs₀ hτs hτs₀
  clear hTr
  set R : ℝ := max (Hp.parameters.neckRadius 0) 1
  have hRpos : 0 < R := lt_max_of_lt_right one_pos
  refine ⟨min bH bF, max (max (max (max Tf TH) T₁) TFt) 1, 1600 * K', τs, τs,
    min θH (min θ₁t (min 1 (θ / (2 * τs) / R ^ 2))),
    min (min (min (3 / 4) ε₀') (min εFr εH)) εFt,
    lt_min hbH hbF, lt_max_of_lt_right one_pos, mul_pos (by norm_num) hK', hτs, hτs,
    lt_min hθH (lt_min hθ₁t (lt_min one_pos
      (div_pos (div_pos hθ (mul_pos (by norm_num) hτs)) (sq_pos_of_pos hRpos)))),
    lt_min (lt_min (lt_min (by norm_num) hε₀') (lt_min hεFr hεH)) hεFt, ?_⟩
  intro s hs T₀ hT₀a hT₀b pp records h1 h2 h3 h4 hmr hacc hord hlink p ρ hρ hρb hev hnn hsec hvol
    hRb q hq hnc θ' hθ' hθ'₁ q' hq'
  have hdest : ∀ x : ℝ, max (max (max (max Tf TH) T₁) TFt) 1 ≤ x →
      Tf ≤ x ∧ TH ≤ x ∧ T₁ ≤ x ∧ TFt ≤ x := by
    intro x hx
    obtain ⟨h5, -⟩ := max_le_iff.mp hx
    obtain ⟨h6, hxt⟩ := max_le_iff.mp h5
    obtain ⟨h7, hx1⟩ := max_le_iff.mp h6
    obtain ⟨hxf, hxh⟩ := max_le_iff.mp h7
    exact ⟨hxf, hxh, hx1, hxt⟩
  obtain ⟨hsTf, hsTH, hsT₁, hsTFt⟩ := hdest _ hs
  obtain ⟨hTf₀, hTH₀, -, hTFt₀⟩ := hdest _ hT₀a
  obtain ⟨hA, hacc₅⟩ := le_min_iff.mp hacc
  obtain ⟨hB, hC⟩ := le_min_iff.mp hA
  obtain ⟨hacc₁, hacc₂⟩ := le_min_iff.mp hB
  obtain ⟨hacc₃, hacc₄⟩ := le_min_iff.mp hC
  obtain ⟨hθ'H, hθ'B⟩ := le_min_iff.mp hθ'₁
  obtain ⟨hθ'T, hθ'C⟩ := le_min_iff.mp hθ'B
  obtain ⟨hθ'1, hθ'9⟩ := le_min_iff.mp hθ'C
  have hρbH : ρ ≤ bH * Real.sqrt s.time :=
    hρb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
  have hρbF : ρ ≤ bF * Real.sqrt s.time :=
    hρb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
  have hr : 0 < θ' * ρ / 40 := div_pos (mul_pos hθ' hρ) (by norm_num)
  have hρR : ρ ≤ R := by
    have h0 := hmic s hsT₁ ρ hev
    have h2 : Hp.parameters.neckRadius s.time ≤ Hp.parameters.neckRadius 0 :=
      Hp.radius_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr s.positive.le) s.positive.le
    have h3 : Hp.parameters.neckRadius 0 ≤ R := le_max_left _ _
    linarith only [h0, h2, h3]
  set τG : ℝ := 1600 * τs with hτG
  set τB : ℝ := 1600 * (τs + τs) with hτB
  have hτGpos : 0 < τG := mul_pos (by norm_num) hτs
  have hτBpos : 0 < τB := mul_pos (by norm_num) (add_pos hτs hτs)
  have hτB_scale_S147 : τB * (θ' * ρ / 40) ^ 2 = (τs + τs) * (θ' * ρ) ^ 2 := by
    rw [hτB, tube_time_scale]
  have hτK : 9 * K' * τB ≤ c₀ * θ := by
    rw [hτB, tube_product_scale]
    exact h28a
  have hτB9 : 9 * K' * τB ≤ 1 := by
    rw [hτB, tube_product_scale]
    exact h28b.trans (by norm_num)
  have hexpG : Real.exp (9 * K' * τG) < 2 := by
    rw [hτG]
    exact tube_exp_bound hK' hτs h28b
  have hτr_S147 : τB * (θ' * ρ / 40) ^ 2 ≤ θ := by
    rw [hτB_scale_S147]
    simpa only [tube_time_scale] using
      tube_depth_bound hτs hθ' hθ'1 hρ hρR hRpos hθ'9
  obtain ⟨a₀, hat, X, ha₀, hbound⟩ := hTr' s hsTFt T₀ hTFt₀ hT₀b pp records h1 h2 h3 h4 hmr hacc₅ hord
    hlink p ρ hρ hρbF hev hnn hsec hvol hRb q hq hnc θ' hθ' hθ'T q' hq'
  clear hTr'
  have hqe_endpoint_S147 : restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q' = q :=
    eq_of_heq ((restrictPoint_heq (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q').trans hq')
  rw [← hqe_endpoint_S147] at hq hnc
  have hDc : (Dcap - 1) + 2 ≤ pp.modelRadius := by linarith only [hmr, hD3]
  have hFr' := hFr s hsTf T₀ hTf₀ hT₀b pp records h1 h2 h3 h4 hmr hacc₃ hord hlink
  clear hFr
  have hHs' := hHs s hsTH T₀ hTH₀ hT₀b pp records h1 h2 h3 h4 hmr hacc₄ hord hlink p ρ hρ hρbH
    hev hnn hsec hvol hRb (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q')
    hq hnc θ' hθ' hθ'H τB hτBpos hτB9
  have hbarP := preconnected_subset_interior_oldOutput_of_scalar_bound s (Dc := Dcap - 1) (K := K') (c₀ := c₀) records
    (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q')
    hT₀b hτr_S147 hr hτBpos hc₀ hτK hDc hacc₁ hFr'
    (fun j hj b x hx => hscaleR hacc₂ hord (records j hj) b x
      (by linarith only [hx, hmr, hD3]))
    hHs'
    (fun h => by
      rcases h with ⟨j, hj, hl, B, b, x, he, hx, hag⟩
      exact hnc ⟨j, hj, hl, B, b, x, he, by linarith only [hx], hag⟩)
  clear hHs hscaleR hFr'
  have hl₀ : (a₀ : ℝ) ≤ s.time - τB * (θ' * ρ / 40) ^ 2 := by
    rw [ha₀, hτB_scale_S147]
  have hbarT := hbar_tower s hat hl₀ X hbound hbarP
  clear hbarP
  have hbound' := seed_trace_ball_bound_of_restriction (sliceTowerHistory s)
    (sliceTowerTime s) (hat := hat) X (R := 20 * (θ' * ρ / 40)) hbound
  clear hbound
  have ha₀0 := a₀.property.1
  have hdepth : 0 ≤ τs * (θ' * ρ) ^ 2 := mul_nonneg hτs.le (sq_nonneg _)
  have hdepth' : 0 < τs * (θ' * ρ) ^ 2 := mul_pos hτs (sq_pos_of_pos (mul_pos hθ' hρ))
  let a' : Icc (0 : ℝ) s.history.horizon :=
    ⟨s.time - τs * (θ' * ρ) ^ 2, by
      have : (a₀ : ℝ) ≤ s.time - τs * (θ' * ρ) ^ 2 := by
        rw [ha₀]; nlinarith only [hdepth']
      linarith only [this, ha₀0],
      (sub_le_self _ hdepth).trans (sliceTop s).property.2⟩
  have ha₀a' : a₀ ≤ a' := by
    change (a₀ : ℝ) ≤ s.time - τs * (θ' * ρ) ^ 2
    rw [ha₀]; nlinarith only [hdepth']
  have ha't : a' ≤ sliceTop s := by
    change s.time - τs * (θ' * ρ) ^ 2 ≤ s.time
    linarith only [hdepth]
  refine ⟨a', ha't, X.restrictFirst (s.history.activeStage_mono ha₀a') (s.history.activeStage_mono ha't),
    rfl, ?_⟩
  have hfinal_S147 : ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a' ≤ u)
      (hut : u ≤ sliceTop s),
      s.history.isTracedRegion u
        ((X.restrictFirst (s.history.activeStage_mono ha₀a') (s.history.activeStage_mono ha't)).point
          (s.history.activeStage u) (s.history.activeStage_mono hau) (s.history.activeStage_mono hut))
        (θ' * ρ / 40) (τs * (θ' * ρ) ^ 2) (1600 * K' * ((θ' * ρ) ^ 2)⁻¹) := by
    intro u hau hut
    have ha₀u : a₀ ≤ u := ha₀a'.trans hau
    have hτG_scale_S147 : τG * (θ' * ρ / 40) ^ 2 = τs * (θ' * ρ) ^ 2 := by
      rw [hτG, tube_time_scale]
    have hK_scale_S147 : K' / (θ' * ρ / 40) ^ 2 = 1600 * K' * ((θ' * ρ) ^ 2)⁻¹ := by
      simpa only [div_eq_mul_inv] using
        tube_curvature_scale K' (θ' * ρ) (mul_pos hθ' hρ)
    have hau' : (restrictTime (sliceTowerHistory s) (sliceTowerTime s) a₀).val + τG * (θ' * ρ / 40) ^ 2 ≤ (restrictTime (sliceTowerHistory s) (sliceTowerTime s) u).val := by
      change (a₀ : ℝ) + τG * (θ' * ρ / 40) ^ 2 ≤ (u : ℝ)
      have h0 : (a₀ : ℝ) + τG * (θ' * ρ / 40) ^ 2 = s.time - τs * (θ' * ρ) ^ 2 := by
        rw [ha₀, hτG_scale_S147]; ring
      have hau2 : s.time - τs * (θ' * ρ) ^ 2 ≤ (u : ℝ) := hau
      linarith only [h0, hau2]
    have hut' : (restrictTime (sliceTowerHistory s) (sliceTowerTime s) u) ≤ restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) := hut
    have hevent : ∀ (i : Fin (sliceTowerHistory s).eventCount)
        (hf : (sliceTowerHistory s).activeStage (restrictTime (sliceTowerHistory s) (sliceTowerTime s) a₀) ≤ i.castSucc)
        (hl : i.succ ≤ (sliceTowerHistory s).activeStage (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s))),
        (sliceTowerHistory s).time i.succ ∈ Ioc (s.time - τB * (θ' * ρ / 40) ^ 2) s.time := by
      intro i hf hl
      have h := ((sliceTowerHistory s).crossed_event_iff_mem_Ioc (restrictTime (sliceTowerHistory s) (sliceTowerTime s) a₀)
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) i).mp ⟨hf, hl⟩
      refine ⟨?_, h.2⟩
      have h1 := h.1
      change (a₀ : ℝ) < _ at h1
      have h0 : (a₀ : ℝ) = s.time - τB * (θ' * ρ / 40) ^ 2 := by
        rw [ha₀, hτB, tube_time_scale]
      rw [h0] at h1
      exact h1
    have htr := traced_family_of_trace (sliceTowerHistory s)
      (show restrictTime (sliceTowerHistory s) (sliceTowerTime s) a₀ ≤ restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) from hat)
      hτGpos hr hK' hexpG (traceAtOfRestriction (sliceTowerHistory s) (sliceTowerTime s) (hat := hat) X) hbound'
      (fun i hf hl U hU => hbarT i hf hl (hevent i hf hl) U hU) (restrictTime (sliceTowerHistory s) (sliceTowerTime s) u) hau' hut'
    have hpt := eq_of_heq ((traceAtOfRestriction_point_heq (sliceTowerHistory s) (sliceTowerTime s) (hat := hat) X u ha₀u hut).trans
      (restrictPoint_heq (sliceTowerHistory s) (sliceTowerTime s) u _).symm)
    rw [isTracedRegion_restrict_iff s u]
    simpa only [hpt, BackwardPointTrace.restrictFirst, slice_history_restrict s] using
      htr.mono hr (by linarith only [hr])
        (mul_pos hτs (sq_pos_of_pos (mul_pos hθ' hρ)))
        (le_of_eq hτG_scale_S147.symm)
        (mul_nonneg hK'.le (inv_nonneg.mpr (sq_nonneg _)))
        (le_of_eq hK_scale_S147)
  exact hfinal_S147

end DifferentialGeometry.RicciFlow.LongTime

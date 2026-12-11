module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedFamily
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceRegionBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceBall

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

private theorem hFEcore_exp_lt_two_S133 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 4) :
    Real.exp x < 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval' hx0 (by linarith only [hx1])
  have : 1 / (1 - x) ≤ 2 := by
    rw [div_le_iff₀ (by linarith only [hx1])]
    linarith only [hx1]
  linarith only [h, this]

private theorem hFEcore_depth_le_S133 {τ θ a ρ R : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (ha1 : a ≤ 1) (hρ : 0 < ρ)
    (hR : 0 < R) (hρR : ρ ≤ R) (haθ : a ≤ θ / (2 * τ) / R ^ 2) :
    (1600 * (τ + τ)) * (a * ρ / 40) ^ 2 ≤ θ := by
  have h1 : a * R ^ 2 ≤ θ / (2 * τ) := (le_div_iff₀ (by positivity)).mp haθ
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
  have : (1600 * (τ + τ)) * (a * ρ / 40) ^ 2 = (2 * τ) * (a * ρ) ^ 2 := by ring
  linarith only [this, h2]

private theorem hFEcore_inv_sq_S133 (x k : ℝ) :
    k / (x / 40) ^ 2 = 1600 * k * (x ^ 2)⁻¹ := by
  simp only [div_eq_mul_inv]
  norm_num
  ring

theorem hFEcore_of_trace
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
  have hposHalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hpos34 : (0 : ℝ) < 3 / 4 := by norm_num
  have hpos2 : (0 : ℝ) < 2 := by norm_num
  have hpos9 : (0 : ℝ) < 9 := by norm_num
  have hpos40 : (0 : ℝ) < 40 := by norm_num
  have hpos1600 : (0 : ℝ) < 1600 := by norm_num
  have hpos28800 : (0 : ℝ) < 28800 := by norm_num
  obtain ⟨ε₀', c₀, hε₀', hc₀, hscaleR⟩ := hscale_of_record.{u}
  obtain ⟨Tf, εFr, hεFr, hFr⟩ := hFront θ Dcap hDcap
  obtain ⟨T₁, -, hmic⟩ := micro_scale_le_neckRadius Hp Λ 1 (by linarith only [hΛ]) one_pos
  obtain ⟨K', τ₀, hK', hτ₀, hTr⟩ := hTrace w hw Λ hΛ θ Dcap C0 hθ hC0 hDcap
  obtain ⟨bH, TH, θH, εH, hbH, hθH, hεH, hHs⟩ := hshift w hw Λ hΛ θ Dcap C0 hθ hC0 hDcap K' hK'
  clear hFront hshift hTrace
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hD3 : 3 < Dcap := by linarith only [hte, hDcap]
  set τs : ℝ := min τ₀ (min (c₀ * θ) (1 / 2) / (28800 * K'))
  have hτs : 0 < τs :=
    lt_min hτ₀ (div_pos (lt_min (mul_pos hc₀ hθ) hposHalf)
      (mul_pos hpos28800 hK'))
  have hτs₀ : τs ≤ τ₀ := min_le_left _ _
  have h28 : τs * (28800 * K') ≤ min (c₀ * θ) (1 / 2) :=
    (le_div_iff₀ (mul_pos hpos28800 hK')).mp (min_le_right _ _)
  have h28a : τs * (28800 * K') ≤ c₀ * θ := h28.trans (min_le_left _ _)
  have h28b : τs * (28800 * K') ≤ 1 / 2 := h28.trans (min_le_right _ _)
  obtain ⟨bF, TFt, θ₁t, εFt, hbF, -, hθ₁t, hεFt, hTr'⟩ := hTr τs τs hτs hτs₀ hτs hτs₀
  clear hTr
  set R : ℝ := max (Hp.parameters.neckRadius 0) 1
  have hRpos : 0 < R := lt_max_of_lt_right one_pos
  refine ⟨min bH bF, max (max (max (max Tf TH) T₁) TFt) 1, 1600 * K', τs, τs,
    min θH (min θ₁t (min 1 (θ / (2 * τs) / R ^ 2))),
    min (min (min (3 / 4) ε₀') (min εFr εH)) εFt,
    lt_min hbH hbF, lt_max_of_lt_right one_pos,
    mul_pos hpos1600 hK', hτs, hτs,
    lt_min hθH (lt_min hθ₁t (lt_min one_pos
      (div_pos (div_pos hθ (mul_pos hpos2 hτs)) (pow_pos hRpos 2)))),
    lt_min (lt_min (lt_min hpos34 hε₀') (lt_min hεFr hεH)) hεFt, ?_⟩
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
  have hr : 0 < θ' * ρ / 40 := div_pos (mul_pos hθ' hρ) hpos40
  have hρR : ρ ≤ R := by
    have h0 := hmic s hsT₁ ρ hev
    have h2 : Hp.parameters.neckRadius s.time ≤ Hp.parameters.neckRadius 0 :=
      Hp.radius_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr s.positive.le) s.positive.le
    have h3 : Hp.parameters.neckRadius 0 ≤ R := le_max_left _ _
    linarith only [h0, h2, h3]
  clear hmic
  set τG : ℝ := 1600 * τs with hτG
  set τB : ℝ := 1600 * (τs + τs) with hτB
  have hτGpos : 0 < τG := by rw [hτG]; exact mul_pos hpos1600 hτs
  have hτBpos : 0 < τB := by
    rw [hτB]; exact mul_pos hpos1600 (add_pos hτs hτs)
  have hτBeq : 9 * K' * τB = τs * (28800 * K') := by rw [hτB]; ring
  have hτK : 9 * K' * τB ≤ c₀ * θ := by linarith only [hτBeq, h28a]
  have hτB9 : 9 * K' * τB ≤ 1 := by linarith only [hτBeq, h28b]
  clear hτBeq
  have hexpG : Real.exp (9 * K' * τG) < 2 := by
    have hx0 : 0 < 9 * K' * τG := mul_pos (mul_pos hpos9 hK') hτGpos
    have hx1 : 9 * K' * τG ≤ 1 / 4 := by
      have : 9 * K' * τG = τs * (28800 * K') / 2 := by rw [hτG]; ring
      linarith only [this, h28b]
    exact hFEcore_exp_lt_two_S133 hx0 hx1
  have hτr : τB * (θ' * ρ / 40) ^ 2 ≤ θ := by
    exact hFEcore_depth_le_S133 hτs hθ' hθ'1 hρ hRpos hρR hθ'9
  obtain ⟨a₀, hat, X, ha₀, hbound⟩ := hTr' s hsTFt T₀ hTFt₀ hT₀b pp records h1 h2 h3 h4 hmr hacc₅ hord
    hlink p ρ hρ hρbF hev hnn hsec hvol hRb q hq hnc θ' hθ' hθ'T q' hq'
  clear hTr'
  have hqe : restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q' = q :=
    eq_of_heq ((restrictPoint_heq (sliceTowerHistory s) (sliceTowerTime s)
      (sliceTop s) q').trans hq')
  rw [← hqe] at hq hnc
  clear hqe
  have hDc : (Dcap - 1) + 2 ≤ pp.modelRadius := by linarith only [hmr, hD3]
  have hFr' := hFr s hsTf T₀ hTf₀ hT₀b pp records h1 h2 h3 h4 hmr hacc₃ hord hlink
  clear hFr
  let z := restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q'
  have hshift' := hHs s hsTH T₀ hTH₀ hT₀b pp records h1 h2 h3 h4 hmr hacc₄ hord hlink p ρ hρ hρbH hev hnn hsec
    hvol hRb z hq hnc θ' hθ' hθ'H τB hτBpos hτB9
  have hbarP := LongTime.hbarP s (T₀ := T₀) (θ := θ) (Dc := Dcap - 1) (r := θ' * ρ / 40)
    (τ := τB) (K := K') (c₀ := c₀) records
    z hT₀b hτr hr hτBpos hc₀ hτK hDc hacc₁ hFr'
    (fun j hj b x hx => hscaleR hacc₂ hord (records j hj) b x
      (by linarith only [hx, hmr, hD3]))
    hshift'
    (by
      rintro ⟨j, hj, hl, B, b, x, he, hx, hag⟩
      exact hnc ⟨j, hj, hl, B, b, x, he, by linarith only [hx], hag⟩)
  clear hFr' hHs hshift' hscaleR hq hnc hnn hsec hvol hRb
  have hbarT := hbar_tower_of_prefix (r := θ' * ρ / 40) (τ := τB) (K := K') s hat X hbarP
  clear hbarP
  have hbound' := seed_trace_ball_bound_of_restriction (sliceTowerHistory s)
    (sliceTowerTime s) (hat := hat) X (R := 20 * (θ' * ρ / 40)) hbound
  clear hbound
  have ha₀0 := a₀.property.1
  have hdepth : 0 ≤ τs * (θ' * ρ) ^ 2 := mul_nonneg hτs.le (sq_nonneg (θ' * ρ))
  have hdepth' : 0 < τs * (θ' * ρ) ^ 2 := mul_pos hτs (pow_pos (mul_pos hθ' hρ) 2)
  have ha₀d : (a₀ : ℝ) ≤ s.time - τs * (θ' * ρ) ^ 2 := by
    rw [ha₀]; nlinarith only [hdepth']
  let a' : Icc (0 : ℝ) s.history.horizon :=
    ⟨s.time - τs * (θ' * ρ) ^ 2, by linarith only [ha₀d, ha₀0],
      (sub_le_self _ hdepth).trans (sliceTop s).property.2⟩
  have ha₀a' : a₀ ≤ a' := by
    change (a₀ : ℝ) ≤ s.time - τs * (θ' * ρ) ^ 2
    exact ha₀d
  have ha't : a' ≤ sliceTop s := by
    change s.time - τs * (θ' * ρ) ^ 2 ≤ s.time
    linarith only [hdepth]
  refine ⟨a', ha't, X.restrictFirst (s.history.activeStage_mono ha₀a') (s.history.activeStage_mono ha't),
    rfl, ?_⟩
  intro u hau hut
  let H := sliceTowerHistory s
  let cut := sliceTowerTime s
  let ru := restrictTime H cut u
  have ha₀u : a₀ ≤ u := ha₀a'.trans hau
  have hau' : (restrictTime H cut a₀).val + τG * (θ' * ρ / 40) ^ 2 ≤ ru.val := by
    change (a₀ : ℝ) + τG * (θ' * ρ / 40) ^ 2 ≤ (u : ℝ)
    have h0 : (a₀ : ℝ) + τG * (θ' * ρ / 40) ^ 2 = s.time - τs * (θ' * ρ) ^ 2 := by
      rw [ha₀, hτG]; ring
    have hau2 : s.time - τs * (θ' * ρ) ^ 2 ≤ (u : ℝ) := hau
    linarith only [h0, hau2]
  have hut' : ru ≤ restrictTime H cut (sliceTop s) := hut
  have hevent : ∀ (i : Fin H.eventCount)
      (hf : H.activeStage (restrictTime H cut a₀) ≤ i.castSucc)
      (hl : i.succ ≤ H.activeStage (restrictTime H cut (sliceTop s))),
      H.time i.succ ∈ Ioc (s.time - τB * (θ' * ρ / 40) ^ 2) s.time := by
    intro i hf hl
    have h := (H.crossed_event_iff_mem_Ioc (restrictTime H cut a₀)
      (restrictTime H cut (sliceTop s)) i).mp ⟨hf, hl⟩
    refine ⟨?_, h.2⟩
    have h1 := h.1
    change (a₀ : ℝ) < _ at h1
    have h0 : (a₀ : ℝ) = s.time - τB * (θ' * ρ / 40) ^ 2 := by rw [ha₀, hτB]; ring
    rw [h0] at h1
    exact h1
  have htr := traced_family_of_trace (τ := τG) (r := θ' * ρ / 40) (K := K') H
    (show restrictTime H cut a₀ ≤ restrictTime H cut (sliceTop s) from hat)
    hτGpos hr hK' hexpG (traceAtOfRestriction H cut (hat := hat) X) hbound'
    (fun i hf hl U hU => hbarT i hf hl (hevent i hf hl) U hU) ru hau' hut'
  clear hbound' hbarT hevent
  have hpt :=
    eq_of_heq ((traceAtOfRestriction_point_heq H cut (hat := hat) X u ha₀u hut).trans
      (restrictPoint_heq H cut u (X.point (s.history.activeStage u)
        (s.history.activeStage_mono ha₀u) (s.history.activeStage_mono hut))).symm)
  rw [isTracedRegion_restrict_iff s u]
  change H.isTracedRegion ru
      (restrictPoint H cut u (X.point (s.history.activeStage u)
        (s.history.activeStage_mono ha₀u) (s.history.activeStage_mono hut)))
      (θ' * ρ / 40) (τs * (θ' * ρ) ^ 2) (1600 * K' * ((θ' * ρ) ^ 2)⁻¹)
  rw [← hpt]
  refine htr.mono hr (by linarith only [hr]) hdepth' (le_of_eq ?_)
    (div_nonneg hK'.le (sq_nonneg (θ' * ρ / 40))) (le_of_eq ?_)
  · rw [hτG]; ring
  · exact hFEcore_inv_sq_S133 (θ' * ρ) K'

theorem hFEcore
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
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
            (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius), ‖x.val‖ < Dcap - 1 + 1 →
            ((records j hj).static b).window x ∈
              riemannianBallOf ((sliceHistory F s).toHistory.event j).outputMetric
                (B.point j.succ le_rfl (Fin.le_last _)) (20 * (θ' * ρ / 40)) →
            metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
              (((records j hj).static b).window x) ≤ 9 * K / (θ' * ρ / 40) ^ 2 →
            s.time - (sliceHistory F s).time j.succ < τ * (θ' * ρ / 40) ^ 2 →
            40 * (θ' * ρ / 40) * Real.sqrt ((records j hj).static b).neck.scale ≤ 1)
    (hCapWin : ∀ (θ Dcap : ℝ), DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < Dcap → ∃ (Tc εc : ℝ), 0 < εc ∧
      ∀ s : RegularSlice F.observation, Tc ≤ s.time → ∀ T₀ : ℝ, Tc ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (sliceHistory F s).eventCount,
          T₀ - θ ≤ (sliceHistory F s).time i.succ →
          GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εc → 4 ≤ pp.modelOrder →
        (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b)) →
      ∀ (j : Fin (sliceHistory F s).eventCount)
        (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
        (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
        ∃ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius, ‖x.val‖ < Dcap - 1 + 1 ∧
          ((records j hj).static b).window x =
            ((records j hj).static b).inclusion (((records j hj).static b).witness.cap z))
    (hBall : ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∀ (θ Dcap C0 : ℝ), 0 < θ → 0 < C0 → DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < Dcap →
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
              ∀ (a₀ : Icc (0 : ℝ) s.history.horizon) (hat : a₀ ≤ sliceTop s)
                (X : BackwardPointTrace s.history (s.history.activeStage a₀)
                  (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) q'),
                (a₀ : ℝ) = s.time - (τ₁ + τ₂) * (θ' * ρ) ^ 2 →
                (∀ (v : Icc (0 : ℝ) s.history.horizon) (hav : a₀ ≤ v) (hvt : v ≤ sliceTop s),
                  metricScalarAt (s.history.stageMetric (s.history.activeStage v) v)
                    (X.point (s.history.activeStage v) (s.history.activeStage_mono hav)
                      (s.history.activeStage_mono hvt)) ≤ 4 * max C0 1 / ρ ^ 2) →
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
                    (θ' * ρ / 40) (τ₂ * (θ' * ρ) ^ 2) (K * ((θ' * ρ) ^ 2)⁻¹)) :=
  hFEcore_of_trace Hp hFront hshift (hTrace Hp hP2 hCapWin hBall)

end DifferentialGeometry.RicciFlow.LongTime

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceKernelInputs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroWholeBallShi
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TubeThread

public section

set_option autoImplicit false

noncomputable section

section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Curvature.RicciRestriction
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem fwd_scalar_lower (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (s : RegularSlice F.observation) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hq : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ q₀)
    (first : Fin ((sliceHistory F s).eventCount + 1))
    (hle : first ≤ Fin.last (sliceHistory F s).eventCount)
    (y : s.stage.Carrier)
    (A : BackwardPointTrace (sliceHistory F s).toHistory first
      (Fin.last (sliceHistory F s).eventCount) hle y) :
    (max q₀ (metricScalarAt s.metric y))⁻¹ ≤
      (max q₀ (metricScalarAt ((sliceHistory F s).initialMetric first) (A.point first le_rfl hle)))⁻¹ +
        Ctime * (s.time - (sliceHistory F s).time first) := by
  let G := (sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl
  let L := (sliceSlab F s).endpointTerminalLimitMetric
    ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))
  have hyG : y ∈ G.terminalRegularRegion := by
    change y ∈ ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).terminalRegularRegion
    rw [(sliceSlab F s).terminalRegularRegion_eq_univ _]; exact mem_univ _
  let x' : G.terminalRegularOpen := ⟨y, hyG⟩
  have hLm : L.metric = s.metric.restrictOpen G.terminalRegularOpen := by
    change ((sliceSlab F s).flow.metric s.time).restrictOpen _ = _
    rw [sliceSlab_metric_time F s]
    rfl
  have hder := sliceHistory_eventSlabsDerivative Hp s Ctime q₀ hP2 hq
  have hfin := slice_hfinal Hp s Ctime q₀ hP2 hq
  have h := BackwardPointTrace.inv_max_scalar_initial_sub_incoming_terminal_le
    (H := (sliceHistory F s).toHistory) G L (sliceSlab_initial F s) x' A (q := q₀) (C := Ctime)
    hq₀ (fun i hf hl τ hτ hqτ => hder i (lt_of_lt_of_le i.castSucc_lt_succ hl) _ _ hτ hqτ)
    (fun t ht hqt => hfin y t ht hqt)
  let U : TopologicalSpace.Opens s.stage.Carrier := G.terminalRegularOpen
  let x'' : U := ⟨y, hyG⟩
  have e0 : metricScalarAt (I := Background.ThreeModel) (s.metric.restrictOpen U) x'' =
      metricScalarAt (I := Background.ThreeModel) s.metric y := by
    have : IsManifold Background.ThreeModel 1 U := IsManifold.of_le (I := Background.ThreeModel) (n := ∞) (by decide)
    exact metricScalarAt_restrictOpen (I := Background.ThreeModel) s.metric U x''
  have e1 : metricScalarAt L.metric x' = metricScalarAt s.metric y := by
    rw [hLm]; exact e0
  rw [e1] at h
  have h' := (abs_le.mp h).1
  linarith only [h']

theorem maxlower {q₀ a b C T : ℝ} (ha : 0 < a) (hq₀ : 0 < q₀) (hC : 0 ≤ C)
    (haT : a * T ≤ 1) (h : (max q₀ b)⁻¹ ≤ (max q₀ a)⁻¹ + C * T) :
    a / (1 + C) ≤ max q₀ b := by
  have hM : 0 < max q₀ b := lt_max_of_lt_left hq₀
  have h1 : (max q₀ a)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (le_max_right _ _)
  have h2 : (max q₀ b)⁻¹ ≤ (1 + C) / a := by
    have : C * T ≤ C / a := by
      rw [le_div_iff₀ ha]; nlinarith only [mul_le_mul_of_nonneg_left haT hC]
    calc (max q₀ b)⁻¹ ≤ a⁻¹ + C / a := by linarith only [h, h1, this]
      _ = (1 + C) / a := by field_simp
  have h3 : a / (1 + C) = ((1 + C) / a)⁻¹ := by rw [inv_div]
  rw [h3]
  exact inv_le_of_inv_le₀ hM h2

end DifferentialGeometry.RicciFlow.LongTime
end

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
   DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {δ : ℝ → ℝ}

theorem neck_scale_le_of_survival_time_budget {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (hsurv : ∀ {ε₀' c₀ : ℝ}, 0 < ε₀' → 0 < c₀ →
      (∀ {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters} {i : Fin H.eventCount},
      pp.modelAccuracy ≤ ε₀' → 4 ≤ pp.modelOrder → ∀ (R : GeometricCutoffRecord H i pp)
      (b : (H.event i).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
      ‖x.val‖ < pp.modelRadius → c₀ * (R.static b).neck.scale ≤
        metricScalarAt (H.event i).outputMetric ((R.static b).window x)) →
      ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∀ (θ Dcap C0 : ℝ), 0 < θ → 0 < C0 →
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
          ∀ θ' : ℝ, 0 < θ' → θ' ≤ θH → ∀ τ : ℝ, 0 < τ → 9 * K * τ ≤ 1 → 9 * K * τ ≤ c₀ * θ →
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
                ((towerTrace s B).point ((sliceTowerHistory s).activeStage v) hav hvt) (60 * (θ' * ρ)),
              Real.sqrt (normSq0S
                ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q 4
                (metricRm04At
                  ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q)) ≤ K / (θ' * ρ) ^ 2)
            (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius), ‖x.val‖ < Dcap - 1 + 1 →
            ((records j hj).static b).window x ∈
              riemannianBallOf ((sliceHistory F s).toHistory.event j).outputMetric
                (B.point j.succ le_rfl (Fin.le_last _)) (20 * (θ' * ρ)) →
            metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
              (((records j hj).static b).window x) ≤ 9 * K / (θ' * ρ) ^ 2 →
            s.time - (sliceHistory F s).time j.succ < τ * (θ' * ρ) ^ 2 →
            ∃ yf ∈ riemannianBallOf s.metric p (2 * ρ),
              ∃ A : BackwardPointTrace (sliceHistory F s).toHistory j.succ
                (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) yf,
                A.point j.succ le_rfl (Fin.le_last _) = ((records j hj).static b).window x)
    :
    ∀ {ε₀' c₀ : ℝ}, 0 < ε₀' → 0 < c₀ →
      (∀ {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters} {i : Fin H.eventCount},
      pp.modelAccuracy ≤ ε₀' → 4 ≤ pp.modelOrder → ∀ (R : GeometricCutoffRecord H i pp)
      (b : (H.event i).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
      ‖x.val‖ < pp.modelRadius → c₀ * (R.static b).neck.scale ≤
        metricScalarAt (H.event i).outputMetric ((R.static b).window x)) →
      ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∀ (θ Dcap C0 : ℝ), 0 < θ → 0 < C0 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < Dcap → ∀ K : ℝ, 0 < K →
      ∃ (Cb bH TH θH εH : ℝ), 0 < Cb ∧ 0 < bH ∧ 0 < θH ∧ 0 < εH ∧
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
          ∀ θ' : ℝ, 0 < θ' → θ' ≤ θH → ∀ τ : ℝ, 0 < τ → 9 * K * τ ≤ 1 → 9 * K * τ ≤ c₀ * θ →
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
                ((towerTrace s B).point ((sliceTowerHistory s).activeStage v) hav hvt) (60 * (θ' * ρ)),
              Real.sqrt (normSq0S
                ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q 4
                (metricRm04At
                  ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q)) ≤ K / (θ' * ρ) ^ 2)
            (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius), ‖x.val‖ < Dcap - 1 + 1 →
            ((records j hj).static b).window x ∈
              riemannianBallOf ((sliceHistory F s).toHistory.event j).outputMetric
                (B.point j.succ le_rfl (Fin.le_last _)) (20 * (θ' * ρ)) →
            metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
              (((records j hj).static b).window x) ≤ 9 * K / (θ' * ρ) ^ 2 →
            s.time - (sliceHistory F s).time j.succ < τ * (θ' * ρ) ^ 2 →
            ((records j hj).static b).neck.scale ≤ Cb / ρ ^ 2 := by
  intro ε₀' c₀ hε₀' hc₀ hscaleR w hw Λ hΛ θ Dcap C0 hθ hC0 hD K hK
  obtain ⟨bH, TH, θH, εH, hb, hθH, hεH, h⟩ := hsurv hε₀' hc₀ hscaleR w hw Λ hΛ θ Dcap C0 hθ hC0 hD K hK
  obtain ⟨T₁, hT₁, hmic⟩ := micro_scale_le_neckRadius Hp Λ 1 (by linarith) one_pos
  have hm : 0 < max C0 1 := lt_max_of_lt_right one_pos
  refine ⟨(1 + Ctime) * max C0 1 / c₀, bH, max TH T₁, θH, min εH ε₀', by positivity, hb, hθH,
    lt_min hεH hε₀', ?_⟩
  intro s hs T₀ hT₀ hT₀s pp records e1 e2 e3 e4 hmr hacc hord hlink p ρ hρ hρb h2 h3 h4 h5 h6 q hq hno
    θ' hθ' hθ'H τ hτ hτK hτθ j hj B htube b x hx hmem hsc hage
  obtain ⟨hsTH, hsT₁⟩ := max_le_iff.mp hs
  obtain ⟨hTH₀, -⟩ := max_le_iff.mp hT₀
  have hacc1 : pp.modelAccuracy ≤ εH := hacc.trans (min_le_left _ _)
  have hacc2 : pp.modelAccuracy ≤ ε₀' := hacc.trans (min_le_right _ _)
  obtain ⟨yf, hyf, A, hA⟩ := h s hsTH T₀ hTH₀ hT₀s pp records e1 e2 e3 e4 hmr hacc1 hord hlink p ρ hρ hρb h2
    h3 h4 h5 h6 q hq hno θ' hθ' hθ'H τ hτ hτK hτθ j hj B htube b x hx hmem hsc hage
  have hρ' : ρ ≤ Hp.parameters.neckRadius s.time := by simpa using hmic s hsT₁ ρ h2
  have hnr : 0 < Hp.parameters.neckRadius s.time := Hp.parameters.neckRadius_pos _ s.positive.le
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hq₀ : 0 < max C0 1 / ρ ^ 2 := by positivity
  have hqth : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ max C0 1 / ρ ^ 2 := by
    calc (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ :=
          inv_anti₀ hρ2 (pow_le_pow_left₀ hρ.le hρ' 2)
      _ = 1 / ρ ^ 2 := (one_div _).symm
      _ ≤ max C0 1 / ρ ^ 2 := by gcongr; exact le_max_right _ _
  have hfwd := fwd_scalar_lower Hp s Ctime hP2 hq₀ hqth j.succ (Fin.le_last _) yf A
  have hout : metricScalarAt ((sliceHistory F s).initialMetric j.succ)
      (A.point j.succ le_rfl (Fin.le_last _)) =
      metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
        (((records j hj).static b).window x) := by
    rw [hA]
    exact congrArg (fun m => metricScalarAt m (((records j hj).static b).window x))
      ((sliceHistory F s).toHistory.event_output j).symm
  rw [hout] at hfwd
  have hqpos : 0 < ((records j hj).static b).neck.scale := ((records j hj).static b).neck.scale_pos
  have hlow := hscaleR hacc2 hord (records j hj) b x (by
    have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    linarith only [hx, hmr, hD, hte])
  set a : ℝ := metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
    (((records j hj).static b).window x) with ha
  have hapos : 0 < a := lt_of_lt_of_le (mul_pos hc₀ hqpos) hlow
  have hts : (sliceHistory F s).time j.succ ≤ s.time :=
    (((sliceHistory F s).time_strictMono.monotone (Fin.le_last _)).trans
      (sliceSlab F s).lt.le)
  have hT0 : 0 ≤ s.time - (sliceHistory F s).time j.succ := sub_nonneg.2 hts
  have hr2 : 0 < (θ' * ρ) ^ 2 := by positivity
  have haT : a * (s.time - (sliceHistory F s).time j.succ) ≤ 1 := by
    have h1 : a ≤ 9 * K / (θ' * ρ) ^ 2 := hsc
    have h2' : a * (s.time - (sliceHistory F s).time j.succ) ≤
        9 * K / (θ' * ρ) ^ 2 * (τ * (θ' * ρ) ^ 2) :=
      mul_le_mul h1 hage.le hT0 (by positivity)
    have h3' : 9 * K / (θ' * ρ) ^ 2 * (τ * (θ' * ρ) ^ 2) = 9 * K * τ := by field_simp
    linarith only [h2', h3', hτK]
  have hml := maxlower (q₀ := max C0 1 / ρ ^ 2) hapos hq₀ Ctime.coe_nonneg haT hfwd
  have hyf' : metricScalarAt s.metric yf ≤ C0 / ρ ^ 2 := h6 yf hyf
  have hmax : max (max C0 1 / ρ ^ 2) (metricScalarAt s.metric yf) ≤ max C0 1 / ρ ^ 2 :=
    max_le le_rfl (hyf'.trans (by gcongr; exact le_max_left _ _))
  have hfin : a ≤ (1 + Ctime) * (max C0 1 / ρ ^ 2) := by
    have := hml.trans hmax
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have hc : c₀ * ((records j hj).static b).neck.scale ≤ (1 + Ctime) * (max C0 1 / ρ ^ 2) :=
    hlow.trans hfin
  rw [le_div_iff₀ hρ2, le_div_iff₀ hc₀]
  have e2 : (1 + (Ctime : ℝ)) * max C0 1 = (1 + Ctime) * (max C0 1 / ρ ^ 2) * ρ ^ 2 := by
    field_simp
  rw [e2]
  have := mul_le_mul_of_nonneg_right hc hρ2.le
  nlinarith only [this]

end DifferentialGeometry.RicciFlow.LongTime

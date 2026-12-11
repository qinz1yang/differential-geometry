module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BridgeTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CentreTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HAbs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroWholeBallShi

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

private theorem hTrace_S138_window_bounds
    (Cb C0' c₀ θ τG τ₁ τ₂ R θ' ρ : ℝ)
    (hCbp : 0 < Cb) (hC0'p : 0 < C0') (hτGp : 0 < τG)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₁G : τ₁ ≤ τG) (hτ₂G : τ₂ ≤ τG)
    (hτG1 : τG ≤ 1 / (16 * Cb * C0')) (hτG2 : τG ≤ c₀ * θ / (8 * C0'))
    (hRpos : 0 < R) (hθ' : 0 < θ') (hθ'1 : θ' ≤ 1) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hθ'R : θ' ≤ θ / ((τ₁ + τ₂) * R ^ 2)) :
    let L := (τ₁ + τ₂) * (θ' * ρ) ^ 2
    0 ≤ L ∧ L ≤ θ ∧ 2 * Cb * L ≤ ρ ^ 2 / (4 * C0') ∧
      L * (4 * C0' / ρ ^ 2) ≤ c₀ * θ := by
  dsimp only
  set L : ℝ := (τ₁ + τ₂) * (θ' * ρ) ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  have hθ'sq : θ' ^ 2 ≤ θ' := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hθ'1 hθ'.le
  have hρ2 : ρ ^ 2 ≤ R ^ 2 := by gcongr
  have hLle : L ≤ 2 * τG * ρ ^ 2 := by
    have h1' : (θ' * ρ) ^ 2 ≤ ρ ^ 2 := by
      calc (θ' * ρ) ^ 2 = θ' ^ 2 * ρ ^ 2 := by ring
        _ ≤ 1 * ρ ^ 2 := mul_le_mul_of_nonneg_right (hθ'sq.trans hθ'1) (sq_nonneg ρ)
        _ = ρ ^ 2 := one_mul _
    calc L ≤ (2 * τG) * ρ ^ 2 := by
          rw [hL]
          apply mul_le_mul (by simpa only [two_mul] using add_le_add hτ₁G hτ₂G)
            h1' (by positivity) (by positivity)
      _ = 2 * τG * ρ ^ 2 := rfl
  have hLθ : L ≤ θ := by
    have h3 : θ' * ((τ₁ + τ₂) * R ^ 2) ≤ θ := (le_div_iff₀ (by positivity)).mp hθ'R
    calc L = (τ₁ + τ₂) * (θ' ^ 2 * ρ ^ 2) := by rw [hL]; ring
      _ ≤ (τ₁ + τ₂) * (θ' * R ^ 2) := by gcongr
      _ = θ' * ((τ₁ + τ₂) * R ^ 2) := by ring
      _ ≤ θ := h3
  have hLb : 2 * Cb * L ≤ ρ ^ 2 / (4 * C0') := by
    have hρ2p : 0 < ρ ^ 2 := by positivity
    have h3 : 4 * Cb * τG ≤ 1 / (4 * C0') := by
      have : 4 * Cb * τG ≤ 4 * Cb * (1 / (16 * Cb * C0')) := by gcongr
      refine this.trans (le_of_eq ?_)
      field_simp; ring
    calc 2 * Cb * L ≤ 2 * Cb * (2 * τG * ρ ^ 2) := by gcongr
      _ = (4 * Cb * τG) * ρ ^ 2 := by ring
      _ ≤ (1 / (4 * C0')) * ρ ^ 2 := by gcongr
      _ = ρ ^ 2 / (4 * C0') := by ring
  have hLc : L * (4 * C0' / ρ ^ 2) ≤ c₀ * θ := by
    have hρ2p : 0 < ρ ^ 2 := by positivity
    have h3 : 8 * τG * C0' ≤ c₀ * θ := by
      have : 8 * τG * C0' ≤ 8 * (c₀ * θ / (8 * C0')) * C0' := by gcongr
      refine this.trans (le_of_eq ?_)
      field_simp
    calc L * (4 * C0' / ρ ^ 2) ≤ (2 * τG * ρ ^ 2) * (4 * C0' / ρ ^ 2) := by gcongr
      _ = 8 * τG * C0' := by field_simp; ring
      _ ≤ c₀ * θ := h3
  exact ⟨hL0, hLθ, hLb, hLc⟩

theorem hTrace
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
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
                      K' / (θ' * ρ / 40) ^ 2 := by
  intro w hw Λ hΛ θ Dcap C0 hθ hC0 hDcap
  obtain ⟨K', τB, hK', hτB, hB1⟩ := hBall w hw Λ hΛ θ Dcap C0 hθ hC0 hDcap
  obtain ⟨Tc, εc, hεc, hCW⟩ := hCapWin θ Dcap hDcap
  obtain ⟨ε₀', c₀, hε₀', hc₀, hscaleR⟩ := hscale_of_record.{u}
  obtain ⟨T₁, hT₁, hmic⟩ := micro_scale_le_neckRadius Hp Λ 1 (by linarith) one_pos
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hD3 : 3 < Dcap := by linarith
  set C0' : ℝ := max C0 1 with hC0'
  have hC0'1 : 1 ≤ C0' := le_max_right _ _
  have hC0'p : 0 < C0' := zero_lt_one.trans_le hC0'1
  have hC0C0' : C0 ≤ C0' := le_max_left _ _
  set Cb : ℝ := (Ctime : ℝ) + 1 with hCb
  have hCbp : 0 < Cb := by positivity
  set τG : ℝ := min (1 / (16 * Cb * C0')) (c₀ * θ / (8 * C0')) with hτG
  have hτGp : 0 < τG := lt_min (by positivity) (by positivity)
  have hτG1 : τG ≤ 1 / (16 * Cb * C0') := min_le_left _ _
  have hτG2 : τG ≤ c₀ * θ / (8 * C0') := min_le_right _ _
  refine ⟨K', min τB τG, hK', lt_min hτB hτGp, ?_⟩
  intro τ₁ τ₂ hτ₁ hτ₁₀ hτ₂ hτ₂₀
  have hτ₁B : τ₁ ≤ τB := hτ₁₀.trans (min_le_left _ _)
  have hτ₂B : τ₂ ≤ τB := hτ₂₀.trans (min_le_left _ _)
  have hτ₁G : τ₁ ≤ τG := hτ₁₀.trans (min_le_right _ _)
  have hτ₂G : τ₂ ≤ τG := hτ₂₀.trans (min_le_right _ _)
  obtain ⟨bF, TFB, θB, εB, hbF, hTFB, hθB, hεB, hmainB⟩ := hB1 τ₁ τ₂ hτ₁ hτ₁B hτ₂ hτ₂B
  set R : ℝ := max (Hp.parameters.neckRadius 0) 1 with hR
  have hRpos : 0 < R := lt_max_of_lt_right one_pos
  have hτ12 : 0 < τ₁ + τ₂ := by positivity
  refine ⟨bF, max (max (max (max Tc T₁) θ) TFB) 1, min θB (min 1 (θ / ((τ₁ + τ₂) * R ^ 2))),
    min (min εB εc) ε₀', hbF, lt_max_of_lt_right one_pos,
    lt_min hθB (lt_min one_pos (by positivity)), lt_min (lt_min hεB hεc) hε₀', ?_⟩
  intro s hs T₀ hT₀a hT₀b pp records h1 h2 h3 h4 hmr hacc hord hlink p ρ hρ hρb hev hnn hsec hvol
    hRb q hq hnc θ' hθ' hθ'₁ q' hq'
  have hdest : ∀ x : ℝ, max (max (max (max Tc T₁) θ) TFB) 1 ≤ x →
      Tc ≤ x ∧ T₁ ≤ x ∧ θ ≤ x ∧ TFB ≤ x := by
    intro x hx
    obtain ⟨h5, -⟩ := max_le_iff.mp hx
    obtain ⟨h6, hxt⟩ := max_le_iff.mp h5
    obtain ⟨h7, hxθ⟩ := max_le_iff.mp h6
    obtain ⟨hxc, hx1⟩ := max_le_iff.mp h7
    exact ⟨hxc, hx1, hxθ, hxt⟩
  obtain ⟨hsTc, hsT₁, hsθ, hsTB⟩ := hdest _ hs
  obtain ⟨hTc₀, -, -, hTB₀⟩ := hdest _ hT₀a
  obtain ⟨hA, haccS⟩ := le_min_iff.mp hacc
  obtain ⟨haccB, haccC⟩ := le_min_iff.mp hA
  obtain ⟨hθ'B, hθ'C⟩ := le_min_iff.mp hθ'₁
  obtain ⟨hθ'1, hθ'R⟩ := le_min_iff.mp hθ'C
  have hρN : ρ ≤ Hp.parameters.neckRadius s.time := by
    have h0 := hmic s hsT₁ ρ hev
    linarith only [h0]
  have hρR : ρ ≤ R := by
    have h2 : Hp.parameters.neckRadius s.time ≤ Hp.parameters.neckRadius 0 :=
      Hp.radius_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr s.positive.le) s.positive.le
    have h3 : Hp.parameters.neckRadius 0 ≤ R := le_max_left _ _
    exact hρN.trans (h2.trans h3)
  set L : ℝ := (τ₁ + τ₂) * (θ' * ρ) ^ 2 with hL
  obtain ⟨hL0, hLθ, hLb, hLc⟩ := hTrace_S138_window_bounds Cb C0' c₀ θ τG τ₁ τ₂ R θ' ρ
    hCbp hC0'p hτGp hτ₁ hτ₂ hτ₁G hτ₂G hτG1 hτG2 hRpos hθ' hθ'1 hρ hρR hθ'R
  have hLs : L ≤ s.time := hLθ.trans hsθ
  have hLy : T₀ - θ ≤ s.time - L := by linarith only [hT₀b, hLθ]
  have hqe : restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q' = q :=
    eq_of_heq ((restrictPoint_heq _ _ _ q').trans hq')
  have hq2 : restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q' ∈
      riemannianBallOf s.metric p (2 * ρ) := by
    rw [hqe]
    have hq0 := hq
    change riemannianEDistOf _ _ _ < ENNReal.ofReal ρ at hq0
    change riemannianEDistOf _ _ _ < ENNReal.ofReal (2 * ρ)
    exact lt_of_lt_of_le hq0 (ENNReal.ofReal_le_ofReal
      (by simpa only [two_mul] using le_add_of_nonneg_right hρ.le))
  have hx0 : metricScalarAt ((sliceTowerHistory s).stageMetric
      ((sliceTowerHistory s).activeStage (sliceTowerTime s)) (sliceTowerTime s))
      (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q') ≤
        C0' / ρ ^ 2 := by
    rw [← top_scalar s q' _ (restrictPoint_heq _ _ _ q').symm]
    exact (hRb _ hq2).trans (div_le_div_of_nonneg_right hC0C0' (sq_nonneg ρ))
  have hcap := hCW s hsTc T₀ hTc₀ hT₀b pp records h1 h2 h3 h4 hmr haccC hord hlink
  have hscale : ∀ (j : Fin (sliceHistory F s).eventCount)
      (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
      (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius), ‖x.val‖ < Dcap - 1 + 1 →
      c₀ * ((records j hj).static b).neck.scale ≤
        metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
          (((records j hj).static b).window x) :=
    fun j hj b x hx => hscaleR haccS hord (records j hj) b x
      (by linarith only [hx, hmr, hD3])
  have hnc' : ¬ ∃ (j : Fin (sliceHistory F s).eventCount)
      (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
      (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
      (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
        (Fin.last (sliceHistory F s).eventCount) hl
        (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q'))
      (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
      B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧
        ‖x.val‖ < Dcap - 1 + 1 ∧
        s.time - (sliceHistory F s).time j.succ ≤
          θ * (((records j hj).static b).neck.scale)⁻¹ := by
    rw [hqe]
    exact fun ⟨j, hj, hl, B, b, x, he, hx, hag⟩ =>
      hnc ⟨j, hj, hl, B, b, x, he, by linarith only [hx], hag⟩
  obtain ⟨a, ha, hau, XT, hXT⟩ := centreTrace Hp hP2 s (Dc := Dcap - 1) (T₀ := T₀) (θ := θ)
    (c₀ := c₀) (ρ := ρ) (L := L) (C0 := C0') pp records hc₀ hC0'1 hρ hρN hL0 hLs hLy hLb hLc hcap
    hscale _ hx0 hnc'
  let a' : Icc (0 : ℝ) s.history.horizon :=
    ⟨s.time - L, sub_nonneg.mpr hLs, (sub_le_self _ hL0).trans (sliceTop s).property.2⟩
  have hat' : a' ≤ sliceTop s := show s.time - L ≤ s.time from sub_le_self _ hL0
  have hae : a = restrictTime (sliceTowerHistory s) (sliceTowerTime s) a' :=
    Subtype.ext ha
  subst hae
  let X := traceAtToRestriction (sliceTowerHistory s) (sliceTowerTime s)
    (a := a') (t := sliceTop s) (hat := hat') (x := q') XT
  refine ⟨a', hat', X, rfl, ?_⟩
  refine hmainB s hsTB T₀ hTB₀ hT₀b pp records h1 h2 h3 h4 hmr haccB hord hlink p ρ hρ hρb hev hnn
    hsec hvol hRb _ hq hnc θ' hθ' hθ'B q' hq' a' hat' X rfl ?_
  intro v hav hvt
  exact (toRestriction_scalar (sliceTowerHistory s) (sliceTowerTime s) (hat := hat')
    XT v hav hvt).trans_le (hXT _ hav hvt)

end DifferentialGeometry.RicciFlow.LongTime

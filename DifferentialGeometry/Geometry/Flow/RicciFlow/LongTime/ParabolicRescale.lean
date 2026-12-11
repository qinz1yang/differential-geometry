module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.KappaNoncollapsingTowerForward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopBudget
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.RawCapsPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaVolumeRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedBallKappaSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BallVolume

public section
section KappaWireConstsSource


set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem blockData_consts_of_certifiedTower {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {εReserve : ℝ}
    (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j)) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (_ : F.tower = T.toChain.tower)
      (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
      (rad Df εf cap : ℕ → ℝ) (mf : ℕ → ℕ),
      (N.epsilon = Γ.epsilon ∧ N.C1 = chainC1 Γ ∧ N.C2 = chainC2 Γ ∧
        N.Ctime = Γ.Ctime ∧ N.params.fixed = pB.fixed ∧ N.params.modelRadius = pB.modelRadius ∧
        N.params.modelOrder = pB.modelOrder ∧ N.params.modelAccuracy = pB.modelAccuracy ∧
        N.params.recenterConstant = pB.recenterConstant) ∧
      (∀ t : ℝ, 0 ≤ t → N.params.delta t = (chainDiagonal T.toChain).delta t ∧
        N.params.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      (∀ m, 0 < rad m) ∧ (∀ s, 0 ≤ s → N.params.neckRadius s ≤ 1) ∧
      (∀ n (j : Fin (F.tower.history n).toHistory.eventCount), ∃ m : ℕ,
      preparedSpatialHorizon m < (F.tower.history n).toHistory.time j.succ ∧
      (F.tower.history n).toHistory.time j.succ ≤ (3 : ℝ) ^ m ∧
      N.params.delta ((F.tower.history n).toHistory.time j.succ) ≤ cap m ∧
      (∀ T ∈ Icc ((F.tower.history n).toHistory.time j.succ)
          (2 * (F.tower.history n).toHistory.time j.succ),
        rad (m + 1) ≤ N.params.neckRadius T) ∧
      (∀ A : ℝ, 0 < A → N.params.delta ((F.tower.history n).toHistory.time j.succ) <
        diagonalAccuracy N.params.delta A ((F.tower.history n).toHistory.time j.succ) →
        A < 12 * (3 : ℝ) ^ m) ∧
      ∀ b', ∃ raw : ((F.tower.history n).toHistory.event j).PresentedStaticCap N.params.fixed
          (Df m) (mf m) (εf m) b',
        raw.hasCanonicalWindow ∧ raw.neck.scale = ((N.records n j).static b').neck.scale ∧
        ∀ z, raw.inclusion (raw.witness.cap z) =
          ((N.records n j).static b').inclusion (((N.records n j).static b').witness.cap z)) ∧
      (∀ m : ℕ,
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ Df m ∧
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2 ≤ mf m ∧
      εf m ≤ (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ∧
      cap m ≤ (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤
        Df (m + 1) ∧
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2 ≤
        mf (m + 1) ∧
      εf (m + 1) ≤
        (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ∧
      cap (m + 1) ≤
        (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1) ∧
      (∀ m : ℕ,
      (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ≤ Df m ∧
      (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ mf m ∧
      εf m ≤ (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      cap m ≤
        (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2) ∧
      (∀ m : ℕ,
      (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ≤ Df m ∧
      (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ mf m ∧
      εf m ≤ (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      cap m ≤
        (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2) := by
  have hQ := hcert
  let W : ∀ n, History.PreparedSpatial.PreparedSpatialStepRetention (T.toChain.state n) (T.toChain.state (n + 1))
      (T.toChain.accuracy n) (1 / ((n : ℝ) + 2)) (T.request n).epsCut (T.request n).Dcut
      (T.request n).mcut := fun n => Classical.choice (T.extension n).retention
  have hraw := T.toChain.exists_surgery_with_retained_raw_caps (fun n => (T.inv n).distance)
    (fun n => (T.request n).epsCut) (fun n => (T.request n).Dcut)
    (fun n => (T.request n).mcut) W (fun n => (T.extension n).shift_eq)
    (fun n => (T.extension n).offset_eq) (fun n => T.toChain_accuracy_le_quarter n)
    (windowBarrierA₀ P g) (windowBarrierA₀_spec P g).2.1
  obtain ⟨F, q, κ, records, hbig⟩ := hraw
  obtain ⟨⟨hW1, hdiag, -, -, hmi, -⟩, hblock⟩ := hbig
  obtain ⟨hTower, -, hStatic, -, -, hδanti, hρanti, hpref, -, hcan, hwin, -, -, hδlim, hrecent⟩ :=
    hW1
  have hP2 := timeDerivativeSupply_of_astra T.toChain (fun n => (T.request n).epsCut)
    (fun n => (T.request n).Dcut) (fun n => (T.request n).mcut) W
    (fun n => (T.extension n).shift_eq) (fun n => (T.extension n).offset_eq) F hTower q hρanti
    (fun v hv => (hdiag v hv).2)
  let N := nativeDataOfSupplies F q records Γ.epsilon (chainC1 Γ) (chainC2 Γ)
    Γ.Ctime hρanti hδanti hδlim (canonicalConstantsSupply_of_closedBirthConstants Γ) hwin
    hcan hP2 hrecent
  have hrc : N.params.recenterConstant = pB.recenterConstant := hStatic.2.2.2.2
  have hdiagN : ∀ t : ℝ, 0 ≤ t → N.params.delta t = (chainDiagonal T.toChain).delta t ∧
      N.params.neckRadius t = (chainDiagonal T.toChain).neckRadius t := hdiag
  refine ⟨F, hTower, N, fun m => (T.block m).radius, fun m => (W m).fineParameters.modelRadius,
    fun m => (W m).fineParameters.modelAccuracy, fun m => T.accuracy m,
    fun m => (W m).fineParameters.modelOrder, ⟨rfl, rfl, rfl, rfl, hStatic.1, hStatic.2.1,
      hStatic.2.2.1, hStatic.2.2.2.1, hrc⟩, hdiagN,
    fun m => (T.block m).radius_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have h0 : q.neckRadius 0 ≤ 1 := by
      calc q.neckRadius 0 = (T.toChain.observation 0).parameters.neckRadius 0 :=
            (hpref 0 0 ⟨le_rfl, by norm_num⟩).2.1
        _ = (T.toChain.state 1).parameters.neckRadius 0 := rfl
        _ = (T.toChain.state 0).parameters.neckRadius 0 :=
            ((T.toChain.successor 0).parameters_past 0
              (by norm_num [preparedSpatialHorizon])).2.1
        _ = (T.toChain.state 0).radius :=
            (T.toChain.state 0).radius_after 0 (by norm_num [preparedSpatialHorizon])
        _ ≤ 1 := T.toChain.initial_radius_le
    exact (hρanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs).trans h0
  · intro n j
    have hb := hblock n j
    obtain ⟨m, -, i, -, -, -, htime, hIoc, -, hδ, -, -, -, hrawc⟩ := hb
    have htime' : (F.tower.history n).toHistory.time j.succ =
        (T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift := htime
    have hmi' := hmi m i
    obtain ⟨-, -, -, hnrT, hAg, -⟩ := hmi'
    refine ⟨m, hIoc.1, hIoc.2, hδ.le, ?_, ?_, ?_⟩
    · intro T hT
      rw [htime'] at hT
      exact hnrT T hT
    · intro A hA hlt
      rw [htime'] at hlt
      refine hAg A hA ?_
      rw [diagonalLargerBallAccuracy_eq T.toChain q (fun t ht => (hdiag t ht).1)]
      exact hlt
    · intro b'
      have hr := hrawc b'
      obtain ⟨b, raw, -, hcanr, -, -, -, -, -, -, -, -, -, -, -, -, hsc, hcap, -⟩ := hr
      exact ⟨raw, hcanr, hsc, hcap⟩
  · intro m
    have hrN : (T.block (m + 1)).radius = (T.lookahead m).rNext := (T.extension m).radius_eq
    have hcap0 : T.accuracy m ≤ (T.request m).accuracyCap := (T.extension m).accuracy_le_cap
    have hcap1 : T.accuracy (m + 1) ≤ (T.request (m + 1)).accuracyCap :=
      (T.extension (m + 1)).accuracy_le_cap
    have hQm := hQ m
    have hQm1 := hQ (m + 1)
    obtain ⟨⟨a1, a2, a3, a4⟩, -, -, -⟩ := hQm
    obtain ⟨-, ⟨b1, b2, b3, b4⟩, -, -⟩ := hQm1
    beta_reduce
    rw [hrc, hrN]
    rw [hrN] at b1 b2 b3 b4
    exact ⟨a1.trans (W m).fine_radius, a2.trans (W m).fine_order, (W m).fine_accuracy.trans a3,
      hcap0.trans a4, b1.trans (W (m + 1)).fine_radius, b2.trans (W (m + 1)).fine_order,
      (W (m + 1)).fine_accuracy.trans b3, hcap1.trans b4⟩
  · intro m
    have hrN : (T.block (m + 1)).radius = (T.lookahead m).rNext := (T.extension m).radius_eq
    have hcap0 : T.accuracy m ≤ (T.request m).accuracyCap := (T.extension m).accuracy_le_cap
    have hQm := hQ m
    obtain ⟨-, -, ⟨a1, a2, a3, a4⟩, -⟩ := hQm
    beta_reduce
    rw [hrc, hrN]
    exact ⟨a1.trans (W m).fine_radius, a2.trans (W m).fine_order, (W m).fine_accuracy.trans a3,
      hcap0.trans a4⟩
  · intro m
    have hrN : (T.block (m + 1)).radius = (T.lookahead m).rNext := (T.extension m).radius_eq
    have hcap0 : T.accuracy m ≤ (T.request m).accuracyCap := (T.extension m).accuracy_le_cap
    have hQm := hQ m
    obtain ⟨-, -, -, ⟨a1, a2, a3, a4⟩⟩ := hQm
    beta_reduce
    rw [hrc, hrN]
    exact ⟨a1.trans (W m).fine_radius, a2.trans (W m).fine_order, (W m).fine_accuracy.trans a3,
      hcap0.trans a4⟩

theorem gap2_of_consts {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {H : ℕ → EventData.ObservedHistory.{u}}
    {pB : CutoffParameters} {Γ : ClosedBirthConstants} (N : CanonicalCurvatureHypotheses H)
    (hε : N.epsilon = Γ.epsilon) (hC1 : N.C1 = chainC1 Γ) (hC2 : N.C2 = chainC2 Γ)
    (hacc : N.params.modelAccuracy = pB.modelAccuracy)
    (h : pB.modelAccuracy ≤ epsilon0 Γ.epsilon (chainC1 Γ) (chainC2 Γ) P) :
    N.params.modelAccuracy ≤ epsilon0 N.epsilon N.C1 N.C2 P := by
  rw [hε, hC1, hC2, hacc]
  exact h

theorem exists_kappa_noncollapsing_native_data_of_certified_tower {pB : CutoffParameters}
    {Γ : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0}
    {εReserve : ℝ} (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hF : F.tower = T.toChain.tower)
    (hacc₀ : pB.modelAccuracy ≤
      epsilon0 Γ.epsilon (chainC1 Γ) (chainC2 Γ) P) :
    ∃ N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory),
      (∀ t : ℝ, 0 ≤ t → N.params.delta t = (chainDiagonal T.toChain).delta t ∧
        N.params.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      (∀ {A : ℝ}, 0 < A → CollarWindowSupply.{u} N.params →
      ModelConstraintsSupply N.params εProf.{u} →
      ∀ (ind : ℕ → ℕ)
        (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ),
      Tendsto (fun n => (t n : ℝ)) atTop atTop →
      (∀ n, 2 * r n ^ 2 < (t n : ℝ)) →
      (∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
        (r n)) →
      (∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n)) →
      ∀ (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (haT : ∀ n, aSeed n ≤ t n), (∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2) →
      ∀ (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
        ((F.tower.history (ind n)).toHistory.activeStage (t n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
        (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (hst : ∀ n, s n ≤ t n)
        (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
        (hR : ∀ n, 0 < R n),
      Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (w : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hws : w ≤ s n),
          (s n : ℝ) - T / R n ≤ w →
        ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
          ((F.tower.history (ind n)).toHistory.activeStage w)
          ((F.tower.history (ind n)).toHistory.activeStage (s n))
          ((F.tower.history (ind n)).toHistory.activeStage_mono hws) x,
        ∀ haw : aSeed n ≤ w,
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
              ((F.tower.history (ind n)).toHistory.activeStage w) w)
            ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage w)
              ((F.tower.history (ind n)).toHistory.activeStage_mono haw)
              ((F.tower.history (ind n)).toHistory.activeStage_mono (hws.trans (hst n))))
            (tr.point ((F.tower.history (ind n)).toHistory.activeStage w) le_rfl
              ((F.tower.history (ind n)).toHistory.activeStage_mono hws)) <
            ENNReal.ofReal (A * r n)) →
      (∀ᶠ n in atTop, N.params.neckRadius (t n) ≤ r n) →
      Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR)) := by
  obtain ⟨F', hF', N, rad, Df, εf, cap, mf, hconst, hdiagN, hrad, hnr1, hev, hdomK3, hdomE,
    hdomU⟩ := blockData_consts_of_certifiedTower T hcert
  obtain rfl : F' = F := rawSurgery_ext (hF'.trans hF.symm)
  refine ⟨N, hdiagN, ?_⟩
  intro A hA hP3 hprof ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R
    hR hradii hwin hdist hratio
  exact nonempty_kappaNoncollapsing_of_retention_fwd N rad Df εf cap mf hrad hnr1 hev hdomK3 hdomE
    hdomU hA hP3 hprof
    (gap2_of_consts N hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.2.2.2.2.1 hacc₀) ind t p r
    hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R hR hradii hwin hdist hratio

end DifferentialGeometry.RicciFlow.LongTime
end
end KappaWireConstsSource

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable (K : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)

theorem hasSmallParabolicCurvature_of_rescale (t : Icc (0 : ℝ) K.toHistory.horizon)
    (p : (K.toHistory.stageAt t).Carrier) {r : ℝ}
    (h : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K.rescale c hc).toHistory
      (K.rescaleTime hc t) (K.castRescale hc t p) r) :
    DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory t p (r * Real.sqrt c) := by
  obtain ⟨hr, a', hat', ha', htr⟩ := h
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  obtain ⟨a, rfl⟩ : ∃ a, K.rescaleTime hc a = a' :=
    ⟨K.unscaleTime hc a', K.rescale_unscaleTime hc a'⟩
  have hat : a ≤ t := (div_le_div_iff_of_pos_right hc).mp
    (show (a : ℝ) / c ≤ (t : ℝ) / c from hat')
  refine ⟨mul_pos hr hs, a, hat, ?_, fun x hx => ?_⟩
  · have ha'' : (a : ℝ) / c = (t : ℝ) / c - r ^ 2 := ha'
    rw [div_eq_iff hc.ne'] at ha''
    rw [ha'', sub_mul, div_mul_cancel₀ _ hc.ne', mul_pow, Real.sq_sqrt hc.le]
  · have hx' : K.castRescale hc t x ∈ riemannianBallOf
        ((K.rescale c hc).toHistory.stageMetric
          ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t))
          (K.rescaleTime hc t)) (K.castRescale hc t p) r := by
      have h := K.ball_castRescale hc t p x hx
      rwa [mul_div_cancel_right₀ _ hs.ne'] at h
    obtain ⟨B, hB⟩ := htr _ hx'
    refine ⟨K.traceOfRescaleAt hc hat B, ?_⟩
    have hctl := K.isRmControlled_of_rescale hc hat B hB
    rwa [mul_assoc] at hctl

theorem kappaSeedWindowFwd_rescale {nr : ℝ → ℝ} {A κ T : ℝ}
    (h : LongTime.PickedBallKappaSeed.KappaSeedWindowFwd nr A κ T K.toHistory) :
    LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (fun w => nr (c * w) / Real.sqrt c) A κ (T / c)
      (K.rescale c hc).toHistory := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  intro t' p' r' hT ht hsm hvol hnr aSeed' haT' hclock seedTrace' v' hav' hvt' hv' x' hx' ρ' hρ0
    hρr hball
  obtain ⟨t, rfl⟩ : ∃ t, K.rescaleTime hc t = t' :=
    ⟨K.unscaleTime hc t', K.rescale_unscaleTime hc t'⟩
  obtain ⟨p, rfl⟩ := K.castRescale_surj hc t p'
  obtain ⟨a, rfl⟩ : ∃ a, K.rescaleTime hc a = aSeed' :=
    ⟨K.unscaleTime hc aSeed', K.rescale_unscaleTime hc aSeed'⟩
  obtain ⟨v, rfl⟩ : ∃ v, K.rescaleTime hc v = v' :=
    ⟨K.unscaleTime hc v', K.rescale_unscaleTime hc v'⟩
  obtain ⟨x, rfl⟩ := K.castRescale_surj hc v x'
  have hr2 : (r' * Real.sqrt c) ^ 2 = r' ^ 2 * c := by rw [mul_pow, Real.sq_sqrt hc.le]
  have hat : a ≤ t := (div_le_div_iff_of_pos_right hc).mp
    (show (a : ℝ) / c ≤ (t : ℝ) / c from haT')
  have hav : a ≤ v := (div_le_div_iff_of_pos_right hc).mp
    (show (a : ℝ) / c ≤ (v : ℝ) / c from hav')
  have hvt : v ≤ t := (div_le_div_iff_of_pos_right hc).mp
    (show (v : ℝ) / c ≤ (t : ℝ) / c from hvt')
  have hT0 : T ≤ (t : ℝ) := (div_le_div_iff_of_pos_right hc).mp
    (show T / c ≤ (t : ℝ) / c from hT)
  have ht0 : 2 * (r' * Real.sqrt c) ^ 2 < (t : ℝ) := by
    have h1 := (lt_div_iff₀ hc).mp (show 2 * r' ^ 2 < (t : ℝ) / c from ht)
    rw [hr2]
    linarith
  have hsm0 := K.hasSmallParabolicCurvature_of_rescale hc t p hsm
  have hvol0 : ENNReal.ofReal (A⁻¹ * (r' * Real.sqrt c) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (K.toHistory.stageMetric (K.toHistory.activeStage t) t) p (r' * Real.sqrt c) := by
    refine (le_ballVolume_castRescale_iff hc (v := t) (p := p) (κ := A⁻¹)
      (r := r' * Real.sqrt c)).mp ?_
    rw [mul_div_cancel_right₀ _ hs.ne']
    exact hvol
  have hnr0 : ∀ w : ℝ, (t : ℝ) - (r' * Real.sqrt c) ^ 2 / 2 ≤ w → w ≤ (t : ℝ) →
      nr w ≤ r' * Real.sqrt c := by
    intro w hw1 hw2
    rw [hr2] at hw1
    have hlo : (t : ℝ) / c - r' ^ 2 / 2 ≤ w / c := by
      rw [le_div_iff₀ hc, sub_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hhi : w / c ≤ (t : ℝ) / c := div_le_div_of_nonneg_right hw2 hc.le
    have h3 : nr (c * (w / c)) / Real.sqrt c ≤ r' := hnr (w / c) hlo hhi
    rw [mul_div_cancel₀ w hc.ne'] at h3
    exact (div_le_iff₀ hs).mp h3
  have hclock0 : (a : ℝ) = (t : ℝ) - (r' * Real.sqrt c) ^ 2 := by
    have h1 : (a : ℝ) / c = (t : ℝ) / c - r' ^ 2 := hclock
    rw [div_eq_iff hc.ne'] at h1
    rw [h1, sub_mul, div_mul_cancel₀ _ hc.ne', hr2]
  have hv0 : (t : ℝ) - (r' * Real.sqrt c) ^ 2 / 2 ≤ (v : ℝ) := by
    have h1 : (t : ℝ) / c - r' ^ 2 / 2 ≤ (v : ℝ) / c := hv'
    have h2 := mul_le_mul_of_nonneg_right h1 hc.le
    rw [sub_mul, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne'] at h2
    rw [hr2]
    linarith
  have h1' : (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc a) ≤
      K.toHistory.activeStage v :=
    (K.activeStage_rescaleTime hc a).le.trans (K.toHistory.activeStage_mono hav)
  have h2' : K.toHistory.activeStage v ≤
      (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t) :=
    (K.toHistory.activeStage_mono hvt).trans (K.activeStage_rescaleTime hc t).ge
  have hpt : seedTrace'.point ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v))
      ((K.rescale c hc).toHistory.activeStage_mono hav')
      ((K.rescale c hc).toHistory.activeStage_mono hvt') =
      K.castRescale hc v ((K.traceOfRescaleAt hc hat seedTrace').point
        (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
        (K.toHistory.activeStage_mono hvt)) := by
    have hh : HEq ((K.traceOfRescaleAt hc hat seedTrace').point (K.toHistory.activeStage v)
        (K.toHistory.activeStage_mono hav) (K.toHistory.activeStage_mono hvt))
        (seedTrace'.point ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v))
          ((K.rescale c hc).toHistory.activeStage_mono hav')
          ((K.rescale c hc).toHistory.activeStage_mono hvt')) := by
      rw [K.traceOfRescaleAt_point hc hat seedTrace' _ _ _ h1' h2']
      exact DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq seedTrace' (K.activeStage_rescaleTime hc v).symm _ _ _ _
    exact eq_of_heq (hh.symm.trans (K.heq_castRescale hc v _).symm)
  rw [hpt] at hx'
  have hx0 : x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
      ((K.traceOfRescaleAt hc hat seedTrace').point (K.toHistory.activeStage v)
        (K.toHistory.activeStage_mono hav) (K.toHistory.activeStage_mono hvt))
      (A * (r' * Real.sqrt c)) := by
    refine K.ball_of_castRescale hc v _ x ?_
    rw [mul_div_assoc, mul_div_cancel_right₀ _ hs.ne']
    exact hx'
  have hctrl := K.ctrl_of_rescale hc v x hball
  have hρ0' : 0 ≤ ρ' * Real.sqrt c := mul_nonneg hρ0 hs.le
  have hρr' : ρ' * Real.sqrt c < r' * Real.sqrt c / 100 := by
    have h1 := mul_lt_mul_of_pos_right hρr hs
    linarith
  have hres := h t p (r' * Real.sqrt c) hT0 ht0 hsm0 hvol0 hnr0 a hat hclock0
    (K.traceOfRescaleAt hc hat seedTrace') v hav hvt hv0 x hx0 (ρ' * Real.sqrt c) hρ0' hρr'
    hctrl
  have hfin := (le_ballVolume_castRescale_iff hc (v := v) (p := x) (κ := κ)
    (r := ρ' * Real.sqrt c)).mpr hres
  rwa [mul_div_cancel_right₀ _ hs.ne'] at hfin

end RetainedCoreHistory

theorem _root_.DifferentialGeometry.RicciFlow.LongTime.PickedBallKappaSeed.KappaSeedWindowFwd.congr_nr {nr nr' : ℝ → ℝ} {A κ T : ℝ}
    {H : EventData.ObservedHistory.{u}} (hnr : ∀ s : ℝ, 0 ≤ s → nr s = nr' s)
    (h : LongTime.PickedBallKappaSeed.KappaSeedWindowFwd nr A κ T H) : LongTime.PickedBallKappaSeed.KappaSeedWindowFwd nr' A κ T H := by
  intro t p r hT ht hsm hvol hw
  refine h t p r hT ht hsm hvol (fun w hw1 hw2 => ?_)
  have hw0 : 0 ≤ w := by nlinarith [sq_nonneg r]
  rw [hnr w hw0]
  exact hw w hw1 hw2

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery

theorem fresh_rescale_adapter {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ} {A κ T : ℝ}
    (hsup : ∀ n, PickedBallKappaSeed.KappaSeedWindowFwd nr A κ T (F.tower.history n).toHistory) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ),
      PickedBallKappaSeed.KappaSeedWindowFwd (fun w => nr (c k * w) / Real.sqrt (c k)) A κ
        (T / c k) ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory :=
  fun ind _ hc k => (F.tower.history (ind k)).kappaSeedWindowFwd_rescale (hc k) (hsup (ind k))

theorem params_eq_q {N q d : CutoffParameters}
    (hN : ∀ t : ℝ, 0 ≤ t → N.delta t = d.delta t ∧ N.neckRadius t = d.neckRadius t)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = d.delta t ∧ q.neckRadius t = d.neckRadius t) :
    ∀ t : ℝ, 0 ≤ t → N.delta t = q.delta t ∧ N.neckRadius t = q.neckRadius t :=
  fun t ht => ⟨(hN t ht).1.trans (hq t ht).1.symm, (hN t ht).2.trans (hq t ht).2.symm⟩

theorem freshSupply_q_of_certifiedTower {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {εReserve : ℝ}
    (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hF : F.tower = T.toChain.tower) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t)
    (hP3 : CollarWindowSupply.{u} pB) (hprof : ModelConstraintsSupply pB εProf.{u})
    (hacc₀ : pB.modelAccuracy ≤
      epsilon0 Γ.epsilon (chainC1 Γ) (chainC2 Γ) P)
    {A : ℝ} (hA : 0 < A) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, 0 < Tf ∧ ∀ n,
      PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory := by
  obtain ⟨F', hF', N, rad, Df, εf, cap, mf, hconst, hdiagN, hrad, hnr1, hev, hdomK3, hdomE,
    hdomU⟩ := blockData_consts_of_certifiedTower T hcert
  obtain rfl : F' = F := rawSurgery_ext (hF'.trans hF.symm)
  obtain ⟨hε, hC1, hC2, -, hfix, hmrad, hmord, hmacc, -⟩ := hconst
  have hP3N : CollarWindowSupply.{u} N.params := by
    refine ⟨?_, hP3.2.trans_eq hmrad.symm⟩
    have key : ∀ (A A' : ℝ) (_ : A = A') (h1 : 0 < A) (h2 : 0 < A'),
        collarAdmitsAllOrders.{u} A h1 → collarAdmitsAllOrders.{u} A' h2 := by
      intro A A' e h1 h2 h
      subst e
      exact h
    exact key _ _ (by rw [hfix]) _ _ hP3.1
  have hprofN : ModelConstraintsSupply N.params εProf.{u} := by
    unfold ModelConstraintsSupply
    rw [hmacc, hmord, hmrad]
    exact hprof
  have hacc₀N := gap2_of_consts N hε hC1 hC2 hmacc hacc₀
  obtain ⟨κ, hκ, Tf, hTf, hsup⟩ := kappaSeedWindowFwd_of_retention N rad Df εf cap mf hrad
    hnr1 hev hdomK3 hdomE hdomU hA hP3N hprofN hacc₀N
  have hNq := params_eq_q hdiagN hq
  refine ⟨κ, hκ, Tf, hTf, fun n => (hsup n).congr_nr (fun s hs => ?_)⟩
  exact (hNq (4 * s / 3) (by positivity)).2

theorem hsupA_of_certifiedTower {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {εReserve : ℝ}
    (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hF : F.tower = T.toChain.tower) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t)
    (hP3 : CollarWindowSupply.{u} pB) (hprof : ModelConstraintsSupply pB εProf.{u})
    (hacc₀ : pB.modelAccuracy ≤
      epsilon0 Γ.epsilon (chainC1 Γ) (chainC2 Γ) P) :
    ∀ Aseed : ℝ, 1 < Aseed → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ,
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ),
        PickedBallKappaSeed.KappaSeedWindowFwd
          (fun w => q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k)) (Aseed + 7) κ
          (Tf / c k) ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory := by
  intro Aseed hA
  obtain ⟨κ, hκ, Tf, -, hsup⟩ := freshSupply_q_of_certifiedTower T hcert F hF q hq hP3 hprof
    hacc₀ (A := Aseed + 7) (by linarith)
  exact ⟨κ, hκ, Tf, fresh_rescale_adapter hsup⟩

theorem model_constraints_and_accuracy_of_small_epsilon {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {pB : CutoffParameters}
    {Γ : ClosedBirthConstants} {εP6 : ℝ}
    (hεP6 : εP6 ≤ min εProf.{u}
      (epsilon0 Γ.epsilon (chainC1 Γ) (chainC2 Γ) P))
    (hacc : pB.modelAccuracy ≤ εP6) (hrad : capWindowRadius + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) :
    ModelConstraintsSupply pB εProf.{u} ∧
      pB.modelAccuracy ≤ epsilon0 Γ.epsilon (chainC1 Γ) (chainC2 Γ) P := by
  have h1 := hacc.trans hεP6
  refine ⟨⟨h1.trans (min_le_left _ _), hord, ?_⟩, h1.trans (min_le_right _ _)⟩
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  unfold capWindowRadius at hrad
  linarith

theorem exists_kappaSeedWindowFwd_rescaled_of_certifiedTower {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {εReserve : ℝ} {εP6 : ℝ}
    (hεP6 : εP6 ≤ min εProf.{u}
      (epsilon0 Γ.epsilon (chainC1 Γ) (chainC2 Γ) P))
    (hcollar : collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos)
    (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t)
    (hacc : pB.modelAccuracy ≤ εP6) (hrad : capWindowRadius + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) :
    ∀ Aseed : ℝ, 1 < Aseed → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ,
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ),
        PickedBallKappaSeed.KappaSeedWindowFwd
          (fun w => q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k)) (Aseed + 7) κ
          (Tf / c k) ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory := by
  obtain ⟨hprof, hacc₀⟩ := model_constraints_and_accuracy_of_small_epsilon hεP6 hacc hrad hord
  exact hsupA_of_certifiedTower T hcert F hF q hq ⟨hcollar, hrad⟩ hprof hacc₀

end DifferentialGeometry.RicciFlow.LongTime

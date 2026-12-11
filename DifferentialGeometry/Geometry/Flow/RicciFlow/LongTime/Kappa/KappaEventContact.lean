module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaEventStep
public import DifferentialGeometry.Analysis.Real.Sqrt

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology
open DifferentialGeometry.RicciFlow.EventData.ObservedHistory renaming
  exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests_at_closed_poles
    → closedPoleSupport_C11Q4

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem tracedMin_le_of_eventContact {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (Cderiv : ℝ≥0) (H : EventData.ObservedHistory.{u}) (identification : InitialIdentification P g H)
    (parameters : CutoffParameters) (records : ∀ j, GeometricCutoffRecord H j parameters)
    (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) {r A ϱ₀ : ℝ}
    (hA : 1 ≤ A) (hT : 2 * r ^ 2 < t.val) (hseed : H.isParabolicallyRmControlledBall t p r)
    (hdist : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x <
      ENNReal.ofReal (A * r))
    (htest : H.isParabolicallyRmControlledBall t x ϱ₀)
    (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    {nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ}
    (hnode : EventNodeData P g Cderiv H parameters records t x r A
      nodeA nodeE nodeR nodeQ nodeRho)
    (hcontact : EventLowSublevelContact H parameters (windowBarrierA₀ P g) t p x r A
      aSeed hSeedTime seedTrace) :
    ∀ w ∈ Ioc (0 : ℝ) (r / Real.sqrt 2),
      H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace
          (3 / windowBarrierA₀ P g) r A w ≤
        ((2 * r * w * Real.exp (cutoffBarrierConst A * w ^ 2 / r ^ 2 + 32 * w / r) : ℝ) :
          WithTop ℝ) := by
  have hr : 0 < r := hseed.1
  have hmain : ∀ n : ℕ, ∀ j : Fin (H.eventCount + 1), j.val + n = (H.activeStage t).val →
      ∀ c : ℝ, 0 < c → c ≤ r / Real.sqrt 2 → H.time j < t.val - c ^ 2 →
      ∀ w ∈ Ioc (0 : ℝ) c,
        H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace
            (3 / windowBarrierA₀ P g) r A w ≤
          ((2 * r * w * Real.exp (cutoffBarrierConst A * w ^ 2 / r ^ 2 + 32 * w / r) : ℝ) :
            WithTop ℝ) := by
    intro n
    induction n with
    | zero =>
      intro j hj c hc0 hc hage
      have hjl : j = H.activeStage t := Fin.ext (by simpa using hj)
      subst hjl
      exact tracedMin_le_of_stageStart H identification parameters records t p x hA hT
        hseed hdist htest aSeed hSeedTime hSeedClock seedTrace hc0 hc hage
    | succ n ih =>
      intro j hj c hc0 hc hage
      have hjlt : j.val < H.eventCount := by
        have := (H.activeStage t).isLt
        omega
      obtain ⟨i, rfl⟩ : ∃ i : Fin H.eventCount, j = i.castSucc := ⟨⟨j.val, hjlt⟩, Fin.ext rfl⟩
      change i.val + (n + 1) = (H.activeStage t).val at hj
      have hil : i.succ ≤ H.activeStage t := by
        change i.val + 1 ≤ (H.activeStage t).val
        omega
      have hIH := ih i.succ (by change i.val + 1 + n = (H.activeStage t).val; omega)
      rcases lt_or_ge (H.time i.succ) (t.val - c ^ 2) with hlt | hge
      · exact hIH c hc0 hc hlt
      have hsuccLe : H.time i.succ ≤ t.val :=
        (H.time_strictMono.monotone hil).trans (H.activeStage_time_le t)
      rcases eq_or_lt_of_le hsuccLe with hbirth | htlt
      · have hactive : H.activeStage t = i.succ := by
          refine le_antisymm ?_ hil
          by_contra hne
          have hlt' : i.succ < H.activeStage t := lt_of_not_ge hne
          have h1 := H.time_strictMono hlt'
          have h2 := H.activeStage_time_le t
          linarith
        exact tracedMin_le_of_birth Cderiv H identification parameters records t p x hA hT
          hseed hdist aSeed hSeedTime hSeedClock seedTrace hnode i hactive hbirth.symm hc0 hc hage
      have hkpos : 0 < t.val - H.time i.succ := by linarith
      obtain ⟨k, hk, hksq⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 = t.val - H.time i.succ :=
        ⟨Real.sqrt _, Real.sqrt_pos.mpr hkpos, Real.sq_sqrt hkpos.le⟩
      have hevent : t.val - k ^ 2 = H.time i.succ := by linarith
      have hkc : k ≤ c := (sq_le_sq₀ hk.le hc0.le).mp (by linarith)
      have hbelow : ∀ w ∈ Ioo (0 : ℝ) k,
          H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace
              (3 / windowBarrierA₀ P g) r A w ≤
            ((2 * r * w * Real.exp (cutoffBarrierConst A * w ^ 2 / r ^ 2 + 32 * w / r) :
              ℝ) : WithTop ℝ) := by
        intro w hw
        have hw2 : w ^ 2 < k ^ 2 := pow_lt_pow_left₀ hw.2 hw.1.le two_ne_zero
        exact hIH w hw.1 (hw.2.le.trans (hkc.trans hc)) (by linarith) w ⟨hw.1, le_rfl⟩
      have hstep := tracedMin_le_of_eventStep Cderiv H identification parameters records t
        p x hA hT hseed aSeed hSeedTime hSeedClock seedTrace hnode hcontact i hil hk hkc hc
        hevent hage hbelow
      intro w hw
      rcases lt_or_ge w k with hwk | hwk
      · exact hbelow w ⟨hw.1, hwk⟩
      · exact hstep w ⟨hwk, hw.2⟩
  have hlast : (H.activeStage aSeed).val ≤ (H.activeStage t).val := H.activeStage_mono hSeedTime
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hb2 : (r / Real.sqrt 2) ^ 2 = r ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hseedTime := H.activeStage_time_le aSeed
  have hr2 : 0 < r ^ 2 := by positivity
  exact hmain ((H.activeStage t).val - (H.activeStage aSeed).val) (H.activeStage aSeed)
    (by omega) (r / Real.sqrt 2) (div_pos hr hs2) le_rfl (by rw [hb2]; linarith)

theorem weightedMinBoundEnd_of_event {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (params : CutoffParameters)
    (records : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i params)
    (Cderiv : ℝ≥0)
    (hnode : ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        (t : ℝ) - r ^ 2 / 2 ≤ H.time (H.activeStage t) →
        ∃ nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ,
          EventNodeData P g Cderiv H params (records n) t x r (max A 1)
            nodeA nodeE nodeR nodeQ nodeRho)
    (hcontact : ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
          (H.activeStage_mono hbt) p,
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        (t : ℝ) - r ^ 2 / 2 ≤ H.time (H.activeStage t) →
        EventLowSublevelContact H params (windowBarrierA₀ P g) t p x r (max A 1) b
          hbt seedTrace) :
    WeightedMinBoundEnd F δ α nr (fun A => cutoffBarrierConst (max A 1)) := by
  refine weightedMinBoundEnd_of_noEvent params records ?_
  intro A hA n R H t p r hr hacc hsmall hvol b hbt hb seedTrace x hx ϱ₀ hϱ₀ hball Bf hBf hev
  have hr0 : 0 < r := hsmall.1
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hA1 : 1 ≤ max A 1 := le_max_right _ _
  have hx' : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x <
      ENNReal.ofReal (max A 1 * r) :=
    lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le))
  have hN := hnode A hA n t p r hr hacc hsmall hvol x hx ϱ₀ hϱ₀ hball hev
  obtain ⟨nodeA, nodeE, nodeR, nodeQ, nodeRho, hN'⟩ := hN
  have hC := hcontact A hA n t p r hr hacc hsmall hvol b hbt hb seedTrace x hx ϱ₀ hϱ₀ hball hev
  have hspec := windowBarrierA₀_spec P g
  have hbound := tracedMin_le_of_eventContact Cderiv H (F.tower.initial n) params
    (records n) t p x hA1 hr (isParabolicallyRmControlledBall_of_seed hsmall) hx' hball b hbt
    hb seedTrace hN' hC
  have h := weightedMinBound_of_traced R (F.tower.initial n) (records n) hspec.1 hspec.2.1
    hBf hbt seedTrace hb x hr hbound (r / Real.sqrt 2) ⟨div_pos hr0 hs2, le_rfl⟩
  rw [cutoffMin_halfClock_eq R hr0 A (max A 1) hbt seedTrace x]
  exact h

theorem two_le_eventLevelE {A : ℝ} (hA : 0 ≤ A) : 2 ≤ eventLevelE A := by
  have hC := cutoffBarrierConst_nonneg hA
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrootle : Real.sqrt 2 ≤ 2 := by nlinarith only [hsqrt2, hsqrt.le]
  have hlin : 2 ≤ 32 / Real.sqrt 2 := (le_div_iff₀ hsqrt).mpr (by linarith only [hrootle])
  have he := Real.add_one_le_exp (cutoffBarrierConst A / 2 + 32 / Real.sqrt 2)
  unfold eventLevelE
  linarith

theorem seedTrace_isRmControlled {H : EventData.ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r : ℝ} (hsmall : hasSmallParabolicCurvature H t p r)
    {aSeed : Icc (0 : ℝ) H.horizon} (hSeedTime : aSeed ≤ t)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p) :
    seedTrace.isRmControlled (hat := hSeedTime) r := by
  obtain ⟨hr, a, hat, ha, htr⟩ := hsmall
  have hpmem : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨T, hT⟩ := htr p hpmem
  have haeq : a = aSeed := Subtype.ext (ha.trans hSeedClock.symm)
  subst haeq
  have hsqrt : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hrr : r ≤ Real.sqrt 3 * r := le_mul_of_one_le_left hr.le hsqrt
  have h1 := BackwardPointTrace.isRmControlled.restrictFirst T hT hr.le hrr le_rfl hSeedTime
  have heq : T.restrictFirst (H.activeStage_mono (le_refl a)) (H.activeStage_mono hSeedTime) =
      seedTrace := Subsingleton.elim _ _
  rw [heq] at h1
  exact h1

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (exists_old_seed_and_endpoint_outside_retained_cap_windows_of_nonneg_clock)

theorem eventLowSublevelContact_of_nodeData {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (Cderiv : ℝ≥0) (H : ObservedHistory.{u}) (identification : InitialIdentification P g H)
    (parameters : CutoffParameters) (records : ∀ j, GeometricCutoffRecord H j parameters)
    (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) {r A : ℝ}
    (hA : 1 ≤ A) (hseed : H.isParabolicallyRmControlledBall t p r)
    (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    (htrace : seedTrace.isRmControlled (hat := hSeedTime) r)
    {nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ}
    (hnode : EventNodeData P g Cderiv H parameters records t x r A
      nodeA nodeE nodeR nodeQ nodeRho) :
    EventLowSublevelContact H parameters (windowBarrierA₀ P g) t p x r A
      aSeed hSeedTime seedTrace := by
  intro i hl k hk hk2 hevent _hfPost q L _hmin hcost hL
  have hr : 0 < r := hseed.1
  have hspec := windowBarrierA₀_spec P g
  have ha₀ := hspec.1
  obtain ⟨hfixed, hscalar⟩ := hspec.2.1 H identification
  have hwin : t.val - r ^ 2 / 2 ≤ H.time i.succ := by linarith
  have hN := hnode i hl hwin
  obtain ⟨hE, hR, hQ, hRho, hEge, hRle, hball, hdelta, hneck, hlater, hderiv, hcaps, hfit⟩ := hN
  obtain ⟨Dcap, εcap, ncap, S, hD, hn, hε, hcan, hscale⟩ := hcaps
  have hex := closedPoleSupport_C11Q4.{u} (windowBarrierA₀ P g)
    (max parameters.recenterConstant 1) (DifferentialGeometry.Geometry.Neck.transitionEnd + 10) Cderiv ha₀
    (lt_of_lt_of_le one_pos (le_max_right _ 1)) (le_add_of_nonneg_right (by norm_num))
  have hreq := Classical.choose_spec hex
  obtain ⟨hRequest, hWindow, -⟩ := hreq
  have hReqI := hRequest (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i) hE hR hQ hRho
  obtain ⟨-, hεreq, -, hDreq, -, -⟩ := hReqI
  have hεhalf : εcap ≤ 1 / 2 := hε.trans hεreq
  have hDlarge : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dcap := hDreq.trans_le hD
  have hHI := (H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hscalar).1
  have hscalarSt (j : Fin (H.eventCount + 1)) (s : ℝ) (hs : s ∈ H.stageDomain j)
      (y : (H.stage j).Carrier) :
      -(3 / windowBarrierA₀ P g) ≤ metricScalarAt (H.stageMetric j s) y := by
    have htime := (H.stageDomain_subset j hs).1
    have hratio : 3 / (windowBarrierA₀ P g + s) ≤ 3 / windowBarrierA₀ P g :=
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) ha₀ (le_add_of_nonneg_right htime)
    exact (show -(3 / windowBarrierA₀ P g) ≤ -3 / (windowBarrierA₀ P g + s) by
      simpa only [neg_div] using neg_le_neg hratio).trans (hHI j s hs y).2
  have hupperDomain : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain (H.activeStage t) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using H.activeStage_mem t
  have hscalarClock (j : H.StageInterval i.succ (H.activeStage t)) (s : ℝ)
      (hs : s ∈ Ioo (H.regularizedStageStart t.val 0 j.val)
        (H.regularizedStageEnd t.val k j.val)) (y : (H.stage j.val).Carrier) :
      -(3 / windowBarrierA₀ P g) ≤ metricScalarAt (H.stageMetric j.val (t.val - s ^ 2)) y :=
    hscalarSt j.val _ (H.mapsTo_regularizedStage_Ioo t.val 0 k j.val hs) y
  have hCostC1 := H.regularizedCost_eq_regularizedC1Cost i.succ (H.activeStage t) hl
    t.val (3 / windowBarrierA₀ P g) 0 k hupperDomain hscalarClock x q
  have hfiniteC1 : H.regularizedC1Cost i.succ (H.activeStage t) hl t.val 0 k x q ≠ ⊤ := by
    rw [← hCostC1, hcost]
    exact WithTop.coe_ne_top
  have hMin := H.exists_regularizedC1Cost_minimizer_of_ne_top i.succ (H.activeStage t) hl
    t.val (3 / windowBarrierA₀ P g) 0 k hupperDomain hscalarClock x q hfiniteC1
  obtain ⟨gamma, hC1, hInt, hPole, hEnd, hNodes, hSumC1⟩ := hMin
  have hSum : (∑ j : H.StageInterval i.succ (H.activeStage t),
      H.stageRegularizedAction j.val t.val (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val k j.val)) = L := by
    apply WithTop.coe_injective
    exact hSumC1.trans (hCostC1.symm.trans hcost)
  have hpast : t.val - k ^ 2 ∈ H.stageDomain i.succ := by
    rw [hevent]
    exact (H.mem_stageDomain_iff (H.stageTime i.succ) i.succ).mpr
      (H.activeStage_stageTime i.succ)
  have hkE : k ≤ nodeE i := (DifferentialGeometry.le_div_sqrt_two_of_sq_le hr hk2).trans hEge
  have hsqrtClock : Real.sqrt (t.val - H.time i.succ) = k := by
    have hclock : t.val - H.time i.succ = k ^ 2 := by linarith only [hevent]
    rw [hclock, Real.sqrt_sq hk.le]
  have hEndpoint (pole : (H.stageAt t).Carrier)
      (hballP : H.isParabolicallyRmControlledBall t pole (nodeR i))
      (Lc : ℝ) (qc : (H.stage i.succ).Carrier)
      (hCurve : Lc ∈ H.regularizedC1ActionValues i.succ (H.activeStage t) hl
        t.val 0 k pole qc) (hB : Lc ≤ nodeA i)
      (c : (H.event i).RetainedBoundaryIndex) :
      qc ∉ (S c).window ''
        {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
    obtain ⟨_hu, _huv, _hupper, _hpast, curve, hCurveC1, hCurveInt,
      hCurvePole, hCurveEnd, hCurveNodes, hCurveSum⟩ := hCurve
    have hsmall : (∑ j : H.StageInterval i.succ (H.activeStage t),
        H.stageRegularizedAction j.val t.val (curve j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val k j.val)) ≤
        nodeA i := by
      simpa only [hCurveSum] using hB
    have hexclude := hWindow (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
      hE hR hQ hRho H parameters records hfixed hscalar t i.succ hl k hk.le hkE
      hpast pole hballP curve hCurveC1 hCurveInt hCurvePole hCurveNodes hsmall
      i le_rfl hl hevent.le (le_max_left _ _) hdelta hneck hlater hderiv
      c Dcap εcap ncap (S c) hD hn hε (hcan c) (hscale c)
    simpa only [hsqrtClock, hCurveEnd] using hexclude
  have hEtwo := two_le_eventLevelE (by linarith : (0 : ℝ) ≤ A)
  have hSeedBudget : 3 * r ≤ nodeA i := by nlinarith only [hfit, hEtwo, hr]
  have hsmallGamma : (∑ j : H.StageInterval i.succ (H.activeStage t),
      H.stageRegularizedAction j.val t.val (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val k j.val)) ≤
      nodeA i := by
    rw [hSum]
    nlinarith only [hL, hfit, hr]
  have hEP := DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_old_seed_and_endpoint_outside_retained_cap_windows_of_nonneg_clock H parameters records
    t p x r k (nodeA i) (nodeR i) hr hk.le hk2 hseed hR hRle hball hSeedBudget aSeed hSeedTime
    hSeedClock seedTrace htrace i hl hevent S hcan hEndpoint gamma hC1 hInt hPole hNodes
    hsmallGamma
  obtain ⟨hfSeed, O, z, hOin, hOout, hzout, hO, hz⟩ := hEP
  exact ⟨hfSeed, Dcap, εcap, ncap, S, hcan, hεhalf, hDlarge, O, z, hOin, hOout,
    hzout.trans hEnd, hO, hz⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (eventLowSublevelContact_of_nodeData)

theorem eventContact_of_nodeData {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (params : CutoffParameters)
    (records : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i params)
    (Cderiv : ℝ≥0)
    (hnode : ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        (t : ℝ) - r ^ 2 / 2 ≤ H.time (H.activeStage t) →
        ∃ nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ,
          EventNodeData P g Cderiv H params (records n) t x r (max A 1)
            nodeA nodeE nodeR nodeQ nodeRho) :
    ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
          (H.activeStage_mono hbt) p,
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        (t : ℝ) - r ^ 2 / 2 ≤ H.time (H.activeStage t) →
        EventLowSublevelContact H params (windowBarrierA₀ P g) t p x r (max A 1) b
          hbt seedTrace := by
  intro A hA n R H t p r hr hacc hsmall hvol b hbt hb seedTrace x hx ϱ₀ hϱ₀ hball hev
  have hN := hnode A hA n t p r hr hacc hsmall hvol x hx ϱ₀ hϱ₀ hball hev
  obtain ⟨nodeA, nodeE, nodeR, nodeQ, nodeRho, hN'⟩ := hN
  exact eventLowSublevelContact_of_nodeData Cderiv H (F.tower.initial n) params (records n)
    t p x (le_max_right A 1) (isParabolicallyRmControlledBall_of_seed hsmall) b hbt hb
    seedTrace (seedTrace_isRmControlled hsmall hbt hb seedTrace) hN'

theorem weightedMinBoundEnd_of_nodeData {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (params : CutoffParameters)
    (records : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i params)
    (Cderiv : ℝ≥0)
    (hnode : ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        (t : ℝ) - r ^ 2 / 2 ≤ H.time (H.activeStage t) →
        ∃ nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ,
          EventNodeData P g Cderiv H params (records n) t x r (max A 1)
            nodeA nodeE nodeR nodeQ nodeRho) :
    WeightedMinBoundEnd F δ α nr (fun A => cutoffBarrierConst (max A 1)) :=
  weightedMinBoundEnd_of_event params records Cderiv hnode
    (eventContact_of_nodeData params records Cderiv hnode)

end DifferentialGeometry.RicciFlow.LongTime

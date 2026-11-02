import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaWire
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.KappaNoncollapsingTowerForward
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem blockData_consts_of_certifiedTower {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {εReserve : ℝ}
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
  let W : ∀ n, PreparedSpatialStepRetention (T.toChain.state n) (T.toChain.state (n + 1))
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

theorem gap2_of_consts {P : OrientedThreeStage.{u}} {H : ℕ → ObservedHistory.{u}}
    {pB : CutoffParameters} {Γ : ClosedBirthConstants} (N : CanonicalCurvatureHypotheses H)
    (hε : N.epsilon = Γ.epsilon) (hC1 : N.C1 = chainC1 Γ) (hC2 : N.C2 = chainC2 Γ)
    (hacc : N.params.modelAccuracy = pB.modelAccuracy)
    (h : pB.modelAccuracy ≤ epsilon0 Γ.epsilon (chainC1 Γ) (chainC2 Γ) P) :
    N.params.modelAccuracy ≤ epsilon0 N.epsilon N.C1 N.C2 P := by
  rw [hε, hC1, hC2, hacc]
  exact h

theorem exists_kappa_noncollapsing_native_data_of_certified_tower {pB : CutoffParameters}
    {Γ : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0}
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
        ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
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

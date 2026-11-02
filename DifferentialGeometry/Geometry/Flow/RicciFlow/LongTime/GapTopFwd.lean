import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSurgeryProfileFullOfSpineAndCore
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NominalLinkedRecordSupply
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.QcanThreshold
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.KappaNoncollapsingTowerForward
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology ContDiff Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

protected theorem LocalKappaWideFwdSupply.congr {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ δ' : ℝ → ℝ} {α α' : ℝ → ℝ → ℝ} {nr nr' : ℝ → ℝ}
    (h : LocalKappaWideFwdSupply F δ α nr)
    (hδ : ∀ s, 0 ≤ s → δ s = δ' s) (hα : ∀ A s, 0 ≤ s → α A s = α' A s)
    (hnr : ∀ t, 0 ≤ t → nr t = nr' t) :
    LocalKappaWideFwdSupply F δ' α' nr' := by
  intro A L hA hL
  obtain ⟨κ, hκ, hW⟩ := h A L hA hL
  refine ⟨κ, hκ, ?_⟩
  intro n H t p r hr hacc hsmall hvol hscale x hx ρ' hlow hup hball
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  obtain ⟨T, hT1, hT2, hT3⟩ := hscale
  refine hW n t p r hr (fun s hs => ?_) hsmall hvol ⟨T, hT1, hT2, ?_⟩ x hx ρ' ?_ hup hball
  · have hs0 : 0 ≤ s := by linarith [hs.1]
    rw [hδ s hs0, hα A s hs0]
    exact hacc s hs
  · rw [hnr T (ht0.trans hT1)]
    exact hT3
  · rw [hnr t ht0]
    exact hlow

theorem localKappaWideFwd_of_certifiedTower {pB : CutoffParameters}
    {Γ : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0}
    {εReserve : ℝ} (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) :
    LocalKappaWideFwdSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius := by
  obtain ⟨F', hF', N, rad, Df, εf, cap, mf, hdiagN, hrad, hnr1, hev, hdomK3, hdomE, hdomU⟩ :=
    blockData_of_certifiedTower T hcert
  obtain rfl : F' = F := rawSurgery_ext (hF'.trans hF.symm)
  obtain ⟨v, hK5⟩ :=
    seedReducedVolumeFwd_of_retention N rad Df εf cap mf hrad hnr1 hev hdomK3 hdomE hdomU
  refine (localKappaWideFwd_of_reducedVolumeFwd hK5).congr (fun s hs => ?_)
    (fun A s _ => ?_) (fun t ht => ?_)
  · exact (hdiagN s hs).1.trans (hq s hs).1.symm
  · have hm : 0 ≤ max 0 (A / 4) := le_max_left _ _
    change 2 * N.params.delta (max 0 (A / 4)) = 2 * q.delta (max 0 (A / 4))
    rw [(hdiagN _ hm).1.trans (hq _ hm).1.symm]
  · exact (hdiagN t ht).2.trans (hq t ht).2.symm

def SameConstructionRetentionSupplyPlus {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pB Γ P g Cdist cMax Dstar εReserve) : Prop :=
  ∃ (F₀ : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q₀ : CutoffParameters) (κ : ℝ → ℝ)
    (records : CutoffRecords F₀ q₀),
    (F₀.tower = T.toChain.tower ∧
      (∀ t : ℝ, 0 ≤ t → q₀.delta t = (chainDiagonal T.toChain).delta t ∧
        q₀.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      (q₀.fixed = pB.fixed ∧ q₀.modelRadius = pB.modelRadius ∧
        q₀.modelOrder = pB.modelOrder ∧ q₀.modelAccuracy = pB.modelAccuracy ∧
        q₀.recenterConstant = pB.recenterConstant)) ∧
    ((∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F₀.tower.history n).NoncollapsedBefore (κ t) Γ.epsilon t) ∧
    LocalKappaWideScaledSupply F₀ q₀.delta (diagonalAccuracy q₀.delta)
      q₀.neckRadius ∧
    (AntitoneOn q₀.delta (Ici 0) ∧ AntitoneOn q₀.neckRadius (Ici 0) ∧
      Tendsto q₀.delta atTop (𝓝 0)) ∧
    ((∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧ RecentCutoffSupply records ∧
      LinkedWindowsSupply records ∧ LateLinkedRecordsSupply F₀ q₀) ∧
    HistoryCanonicalSupply F₀ q₀.neckRadius Γ.epsilon (max Γ.C1s Γ.Cbirth)
      (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) ∧
    TimeDerivativeSupply F₀ q₀.neckRadius Γ.Ctime ∧
    LocalKappaWideFwdSupply F₀ q₀.delta (diagonalAccuracy q₀.delta) q₀.neckRadius ∧
    (∀ n, (F₀.tower.history n).EventSlabsDerivative Γ.Ctime
      (qcanSup T.toChain (F₀.tower.history n).horizon)
      (Fin.last (F₀.tower.history n).eventCount)) ∧
    ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
      p.delta = q₀.delta ∧ p.neckRadius = q₀.neckRadius ∧
      p.fixed = q₀.fixed ∧ p.recenterConstant = q₀.recenterConstant ∧
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F₀.tower.history n).eventCount,
          T₀ ≤ (F₀.tower.history n).time i.succ →
          GeometricCutoffRecord (F₀.tower.history n).toHistory i p,
        (∀ i hi b, linkedCanonicalWindow ((records' i hi).static b)) ∧
        ∀ i hi, (records' i hi).nominalRadius = (records n i).nominalRadius ∧
          (records' i hi).delta = (records n i).delta ∧
          (records' i hi).order = (records n i).order ∧
          (∀ α, HEq ((records' i hi).neck α) ((records n i).neck α)) ∧
          (∀ b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) ∧
          ∀ (b) (z : ThreeBall),
            ((records' i hi).static b).inclusion (((records' i hi).static b).witness.cap z) =
              ((records n i).static b).inclusion (((records n i).static b).witness.cap z)

theorem scrs_of_plus {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γ P g Cdist cMax Dstar εReserve}
    (h : SameConstructionRetentionSupplyPlus T) :
    SameConstructionRetentionSupply T := by
  obtain ⟨F₀, q₀, κ, records, h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := h
  exact ⟨F₀, q₀, κ, records, h1, h2, h3, h4, h5, h6, h7⟩

theorem sameConstructionRetentionSupplyPlus_of_tower (P : OrientedThreeStage.{u})
    (g : P.Metric) :
    ∃ εS : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εS Γ) ∧
    ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve : ℝ)
      (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j) (T.lookahead j)
        (T.request j) ∧ RequestCofinal j (T.request j)) →
      pB.modelAccuracy ≤ εS Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      SameConstructionRetentionSupplyPlus T := by
  obtain ⟨εκ, hεκ, hKp⟩ := exists_localKappaWideScaledSupply P g
  refine ⟨εκ, hεκ, ?_⟩
  intro pB Γ Cdist εReserve T hQ haccκ hradB hordB
  obtain ⟨a₀, hctrl⟩ := exists_initialControl P g
  have hS : ∀ n, (T.toChain.state n).DistanceData Cdist := fun n => (T.inv n).distance
  obtain ⟨W⟩ : Nonempty (∀ m, PreparedSpatialStepRetention (T.toChain.state m)
      (T.toChain.state (m + 1)) (T.toChain.accuracy m) (1 / ((m : ℝ) + 2))
      (T.request m).epsCut (T.request m).Dcut (T.request m).mcut) :=
    ⟨fun m => Classical.choice (T.extension m).retention⟩
  have hshift : ∀ m, (T.toChain.state (m + 1)).shift =
      (T.toChain.state m).history.time (Fin.last (T.toChain.state m).history.eventCount) :=
    fun m => (T.extension m).shift_eq
  have hoffset : ∀ m, (T.toChain.state (m + 1)).offset = (T.toChain.state m).history.eventCount :=
    fun m => (T.extension m).offset_eq
  obtain ⟨F, q, κ, records, hOld, hRaw⟩ := T.toChain.exists_surgery_with_retained_raw_caps hS
    (fun m => (T.request m).epsCut) (fun m => (T.request m).Dcut) (fun m => (T.request m).mcut)
    W hshift hoffset (fun n => T.toChain_accuracy_le_quarter n) a₀ hctrl
  obtain ⟨⟨hTower, -, ⟨hfixed, hradq, hordq, haccq, hrc⟩, hκ, hκanti, hδanti, hρanti, hpref,
    hrecHEq, hcan, hwin, hnc, -, hδlim, hrecent⟩, hdiag, -, -, hmi, -⟩ := hOld
  have hlinkS : LinkedWindowsSupply records :=
    (hlinkfine_of_chain T.toChain).linked_windows_supply F q records hTower
      ⟨hfixed, hradq, hordq, haccq, hrc⟩ (fun n i j hij => hrecHEq n i j hij)
  have hguard : ∀ (m : ℕ) (i : Fin (T.toChain.state (m + 1)).native.eventCount) (A : ℝ), 0 < A →
      q.delta ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) <
        diagonalAccuracy q.delta A
          ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) →
      A < 12 * (3 : ℝ) ^ m := by
    intro m i A hA hlt
    obtain ⟨-, -, -, -, hAg, -⟩ := hmi m i
    exact lt_of_accuracyGuard T.toChain q (fun t ht => (hdiag t ht).1) hA hAg hlt
  have hwide : LocalKappaWideScaledSupply F q.delta (diagonalAccuracy q.delta)
      q.neckRadius :=
    hKp Cdist _ T (fun j => (hQ j).1) F q hTower hdiag hguard haccκ hradB hordB
  have hwideF : LocalKappaWideFwdSupply F q.delta (diagonalAccuracy q.delta)
      q.neckRadius :=
    localKappaWideFwd_of_certifiedTower T (fun j => (hQ j).1) F q hTower hdiag
  have hTD := timeDerivativeSupply_of_astra T.toChain _ _ _ W hshift hoffset F hTower q
    hρanti (diagonal_neckRadius_of_prefix T.toChain q (fun n t ht => (hpref n t ht).2.1))
  have hcof : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (W k).fineParameters.modelRadius ∧ (W k).fineParameters.modelAccuracy ≤ ζ ∧
        m ≤ (W k).fineParameters.modelOrder := by
    intro D ζ m hζ
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1
      (tower_fine_request_eventually T (fun j => (hQ j).2) hζ D m)
    refine ⟨k₀, fun k hk => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hk₀ k hk (W k)
    exact ⟨h2, h1, h3⟩
  have hlate := lateLinkedRecordsSupply_of_outer T.toChain W F q records hfixed hrc hmi hRaw
    hcof ((hlinkfine_of_chain T.toChain).eventually_linked_canonical_window W)
  have hnom := lateLinkedRecordsSupplyNom_of_outer T.toChain W F q records hfixed hrc hmi
    hRaw hcof ((hlinkfine_of_chain T.toChain).eventually_linked_canonical_window W)
  have hSCRS : SameConstructionRetentionSupplyPlus T :=
    ⟨F, q, κ, records, ⟨hTower, hdiag, hfixed, hradq, hordq, haccq, hrc⟩, ⟨hκ, hκanti, hnc⟩,
      hwide, ⟨hδanti, hρanti, hδlim⟩, ⟨hwin, hrecent, hlinkS, hlate⟩, hcan, hTD, hwideF,
      fun n => eventSlabsDerivative_qcanSup T.toChain _ _ _ W hshift hoffset F hTower n,
      hnom⟩
  exact hSCRS

theorem exists_uniformCutoffRecord_of_certifiedTower {pB : CutoffParameters}
    {Γ : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0}
    {εReserve : ℝ} (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hF : F.tower = T.toChain.tower) :
    ∃ N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory),
      (∀ t : ℝ, 0 ≤ t → N.params.delta t = (chainDiagonal T.toChain).delta t ∧
        N.params.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      (∀ {A : ℝ}, 0 < A → CollarWindowSupply.{u} N.params →
      ModelConstraintsSupply N.params εProf.{u} →
      N.params.modelAccuracy ≤ epsilon0 N.epsilon N.C1 N.C2 P →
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
  obtain ⟨F', hF', N, rad, Df, εf, cap, mf, hdiagN, hrad, hnr1, hev, hdomK3, hdomE, hdomU⟩ :=
    blockData_of_certifiedTower T hcert
  obtain rfl : F' = F := rawSurgery_ext (hF'.trans hF.symm)
  refine ⟨N, hdiagN, ?_⟩
  intro A hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R
    hR hradii hwin hdist hratio
  exact nonempty_kappaNoncollapsing_of_retention_fwd N rad Df εf cap mf hrad hnr1 hev hdomK3 hdomE
    hdomU hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R
    hR hradii hwin hdist hratio

theorem s8_of_smallVolFwd (ε C1 C2 : ℝ) (P : OrientedThreeStage.{u}) :
    ∀ {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {pBase q : CutoffParameters},
      CollarWindowSupply.{u} pBase → ModelConstraintsSupply pBase εProf.{u} →
      q.fixed = pBase.fixed → q.modelRadius = pBase.modelRadius →
      q.modelOrder = pBase.modelOrder → q.modelAccuracy = pBase.modelAccuracy →
      pBase.modelAccuracy ≤ epsilon0 ε C1 C2 P →
      ∀ records : CutoffRecords F q, LinkedWindowsSupply records →
      AntitoneOn q.delta (Ici 0) → AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 →
      LocalKappaWideScaledSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius →
      LocalKappaWideFwdSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius →
      (∀ A : ℝ, 1 < A →
      (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          q.neckRadius t ≤ r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ'' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A) →
      LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) := by
  intro g F pBase q hP3 hprof hfixed hrad hord hacc hacc₀ records hlink hδanti hρanti hcanon hwideS
    hwideF hspine A hA
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hP3q : CollarWindowSupply.{u} q := by
    refine ⟨?_, ?_⟩
    · exact collarAdmitsAllOrders_congr _ _ _ _ (by rw [hfixed]) hP3.1
    · rw [hrad]
      exact hP3.2
  have hprofq : ModelConstraintsSupply q εProf.{u} := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hacc]
      exact hprof.1
    · rw [hord]
      exact hprof.2.1
    · rw [hrad]
      exact hprof.2.2
  have hq : q.modelAccuracy ≤ epsilon0 ε C1 C2 P := by
    rw [hacc]
    exact hacc₀
  have hS7 := largerBallAccuracySupply_diagonal q hδanti
  obtain ⟨κ₁, hκ₁, hW₁⟩ := localKappaWindow_of_late
    (localKappaLateSupply_of_envelope hS7 (localKappaSupply_of_wide_scaled hwideS)) A hA0
  obtain ⟨κ', hκ', hsmall⟩ := (hsmallSeedFwd_of_wideFwdSupply.{u} ε C1 C2 P).choose_spec.2
    hA0 hP3q hprofq hq records (hwin_of_linkedWindows hlink) hδanti hρanti hcanon hwideF
  obtain ⟨T, hT, hK⟩ := localKappaWindow_zero_of_window_and_smallFwd hW₁ hsmall
  refine hspine A hA ⟨min κ₁ κ', lt_min hκ₁ hκ', T, hT, ?_⟩
  intro n H t p r hTt hr hcurv hvol hnt aSeed haT hclock seedTrace v hav hvt hv x hx ρ' hρ0 hρr
    hball
  refine hK n t p r hTt hr hcurv hvol (fun w hw1 _ => ?_) aSeed haT hclock seedTrace v hav hvt hv
    x hx ρ' hρ0 hρr hball
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have hle : (t : ℝ) ≤ 4 * w / 3 := by linarith
  exact (hρanti (Set.mem_Ici.mpr ht0) (Set.mem_Ici.mpr (ht0.trans hle)) hle).trans hnt

theorem a12EnhancedFull_of_gaps_v6fwd_gen (P : OrientedThreeStage.{u}) (g : P.Metric)
    (X1 X2 : ClosedBirthConstants → ℝ)
    (hspine : ∃ εsp : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εsp Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εsp Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      ∀ A : ℝ, 1 < A →
      (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          q.neckRadius t ≤ r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ'' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
        LargerBallCanonicalLateSupply F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
          (secondClosedTermCeiling.{u} X2 Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A)
    (hP6b : ∃ εP6 : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εP6 Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j) (T.lookahead j)
        (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      CanonicalLateCore F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
        (secondClosedTermCeiling.{u} X2 Γ)) :
    enhancedSurgeryFullExistence P g := by
  obtain ⟨Cdist, Γ, hmake⟩ := hpbase_of_provider P g
  obtain ⟨εκ, hεκ, hKp⟩ := exists_localKappaWideScaledSupply P g
  obtain ⟨εsp, hεsp, hspinep⟩ := hspine
  obtain ⟨εP6, hεP6, hP6p⟩ := hP6b
  obtain ⟨εfull, hεfull, hfullp⟩ := hfull_ceiling P g
  have hε₀ := epsilon0_pos.{u} Γ.epsilon (max Γ.C1s Γ.Cbirth)
    (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) P
  have hεR : 0 < min εProf.{u} (min (εK_threshold εκ εsp εP6 εfull Γ)
      (epsilon0.{u} Γ.epsilon (max Γ.C1s Γ.Cbirth)
        (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) P)) :=
    lt_min εProf_pos (lt_min (εK_threshold_pos hεκ hεsp hεP6 hεfull Γ) hε₀)
  obtain ⟨pB, prepared, hbase, hdist, hres, hcollar, hstep⟩ := hmake _ hεR
  obtain ⟨hacc, hradB, hordB⟩ := pBase_bounds_of_reserve hbase hres
  have haccProf : pB.modelAccuracy ≤ εProf.{u} := hacc.trans (min_le_left _ _)
  have haccT : pB.modelAccuracy ≤ εK_threshold εκ εsp εP6 εfull Γ :=
    hacc.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨haccκ, haccsp, haccP6, haccfull⟩ := εK_threshold_le εκ εsp εP6 εfull Γ haccT
  have hacc₀ : pB.modelAccuracy ≤ epsilon0.{u} Γ.epsilon (max Γ.C1s Γ.Cbirth)
      (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) P :=
    hacc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP3 : CollarWindowSupply.{u} pB := ⟨hcollar, hradB⟩
  have hprof : ModelConstraintsSupply pB εProf.{u} := by
    refine ⟨haccProf, hordB, ?_⟩
    have hte := StandardCap.transitionEnd_pos
    unfold capWindowRadius at hradB
    linarith
  obtain ⟨X₀, hX₀, hhist, hrad₀⟩ := exists_inv_base Cdist 1 (capWindowRadius + 1) _
    one_pos prepared hbase hdist hres
  have hΛ : 0 < pB.recenterConstant := lt_of_lt_of_le (by norm_num) pB.recenterConstant_ge_four
  obtain ⟨T, hQ⟩ := exists_budget_tower hΛ Γ.Ctime (1 / 8646) (by norm_num) hstep X₀ hX₀
    hhist hrad₀
  obtain ⟨a₀, hctrl⟩ := exists_initialControl P g
  have hS : ∀ n, (T.toChain.state n).DistanceData Cdist := fun n => (T.inv n).distance
  obtain ⟨W⟩ : Nonempty (∀ m, PreparedSpatialStepRetention (T.toChain.state m)
      (T.toChain.state (m + 1)) (T.toChain.accuracy m) (1 / ((m : ℝ) + 2))
      (T.request m).epsCut (T.request m).Dcut (T.request m).mcut) :=
    ⟨fun m => Classical.choice (T.extension m).retention⟩
  have hshift : ∀ m, (T.toChain.state (m + 1)).shift =
      (T.toChain.state m).history.time (Fin.last (T.toChain.state m).history.eventCount) :=
    fun m => (T.extension m).shift_eq
  have hoffset : ∀ m, (T.toChain.state (m + 1)).offset = (T.toChain.state m).history.eventCount :=
    fun m => (T.extension m).offset_eq
  obtain ⟨F, q, κ, records, hOld, hRaw⟩ := T.toChain.exists_surgery_with_retained_raw_caps hS
    (fun m => (T.request m).epsCut) (fun m => (T.request m).Dcut) (fun m => (T.request m).mcut)
    W hshift hoffset (fun n => T.toChain_accuracy_le_quarter n) a₀ hctrl
  obtain ⟨⟨hTower, -, ⟨hfixed, hradq, hordq, haccq, hrc⟩, hκ, hκanti, hδanti, hρanti, hpref,
    hrecHEq, hcan, hwin, hnc, -, hδlim, hrecent⟩, hdiag, -, -, hmi, -⟩ := hOld
  have hconst := canonicalConstantsSupply_mono
    (canonicalConstantsSupply_of_closedBirthConstants Γ) (oldC1_le.{u} X1 Γ)
    (oldC2_le.{u} X2 Γ)
  have hdelta : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t :=
    fun t ht => (hdiag t ht).1
  have hlinkS : LinkedWindowsSupply records :=
    (hlinkfine_of_chain T.toChain).linked_windows_supply F q records hTower
      ⟨hfixed, hradq, hordq, haccq, hrc⟩ (fun n i j hij => hrecHEq n i j hij)
  have hguard : ∀ (m : ℕ) (i : Fin (T.toChain.state (m + 1)).native.eventCount) (A : ℝ), 0 < A →
      q.delta ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) <
        diagonalAccuracy q.delta A
          ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) →
      A < 12 * (3 : ℝ) ^ m := by
    intro m i A hA hlt
    obtain ⟨-, -, -, -, hAg, -⟩ := hmi m i
    exact lt_of_accuracyGuard T.toChain q (fun t ht => (hdiag t ht).1) hA hAg hlt
  have hwide : LocalKappaWideScaledSupply F q.delta (diagonalAccuracy q.delta)
      q.neckRadius :=
    hKp Cdist _ T (fun j => (hQ j).1) F q hTower hdiag hguard haccκ hradB hordB
  have hwideF : LocalKappaWideFwdSupply F q.delta (diagonalAccuracy q.delta)
      q.neckRadius :=
    localKappaWideFwd_of_certifiedTower T (fun j => (hQ j).1) F q hTower hdiag
  have hTD := timeDerivativeSupply_of_astra T.toChain _ _ _ W hshift hoffset F hTower q
    hρanti (diagonal_neckRadius_of_prefix T.toChain q (fun n t ht => (hpref n t ht).2.1))
  have hcof : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (W k).fineParameters.modelRadius ∧ (W k).fineParameters.modelAccuracy ≤ ζ ∧
        m ≤ (W k).fineParameters.modelOrder := by
    intro D ζ m hζ
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1
      (tower_fine_request_eventually T (fun j => (hQ j).2.1) hζ D m)
    refine ⟨k₀, fun k hk => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hk₀ k hk (W k)
    exact ⟨h2, h1, h3⟩
  have hlate := lateLinkedRecordsSupply_of_outer T.toChain W F q records hfixed hrc hmi hRaw
    hcof ((hlinkfine_of_chain T.toChain).eventually_linked_canonical_window W)
  have hnom := lateLinkedRecordsSupplyNom_of_outer T.toChain W F q records hfixed hrc hmi
    hRaw hcof ((hlinkfine_of_chain T.toChain).eventually_linked_canonical_window W)
  have hSCRS : SameConstructionRetentionSupplyPlus T :=
    ⟨F, q, κ, records, ⟨hTower, hdiag, hfixed, hradq, hordq, haccq, hrc⟩, ⟨hκ, hκanti, hnc⟩,
      hwide, ⟨hδanti, hρanti, hδlim⟩, ⟨hwin, hrecent, hlinkS, hlate⟩, hcan, hTD, hwideF,
      fun n => eventSlabsDerivative_qcanSup T.toChain _ _ _ W hshift hoffset F hTower n,
      hnom⟩
  have hP6 : LargerBallCanonicalLateSupply F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
      (secondClosedTermCeiling.{u} X2 Γ) :=
    largerBallCanonicalLateSupply_of_core
      (hP6p Cdist _ T (fun j => (hQ j).1) hSCRS F q hTower hdiag haccP6 hradB hordB)
  have hcanP6 := historyCanonicalSupply_mono hcan (oldC1_le.{u} X1 Γ)
    (oldC2_le.{u} X2 Γ)
  have hS8 : LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) :=
    s8_of_smallVolFwd.{u} Γ.epsilon (max Γ.C1s Γ.Cbirth)
      (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) P hP3 hprof hfixed hradq hordq haccq hacc₀
      records hlinkS hδanti hρanti hcan hwide hwideF
      (fun A hA hw => hspinep T.toChain F q hTower hdiag haccsp hradB hordB A hA hw hP6)
  have hStrong := strongCanonicalSupply_mono (strongCanonicalSupply_of_pointwise_full
    (hfullp T.toChain F q hTower hdiag haccfull hradB hordB)) (first_ceiling_le_first_closed_term_ceiling.{u} X1 Γ)
    (second_ceiling_le_second_closed_term_ceiling.{u} X2 Γ)
  have hacc17 : ∀ n, T.toChain.accuracy n ≤ 1 / 8646 :=
    fun n => ((T.extension n).accuracy_le_cap).trans (hQ n).2.2
  have hS17 := compatibleCapsSupply_of_eventDelta records
    (eventDelta_of_accuracy T.toChain (1 / 8646) hacc17 F q hdelta)
  exact a12EnhancedFull_of_chain hP3 hprof ⟨T.toChain, F, q, κ, records, Γ.epsilon,
    firstClosedTermCeiling.{u} X1 Γ, secondClosedTermCeiling.{u} X2 Γ, hTower, rfl,
    ⟨hfixed, hradq, hordq, haccq⟩, hconst, hκ, hκanti, hδanti, hρanti, hcanP6, hnc, hδlim,
    hrecent, hS8, hlinkS, hTD, hlate, hP6, hStrong, hS17, frontierCollarSupplyFull F q⟩

theorem a12EnhancedFull_of_gaps_v6fwd (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hspine : ∃ εsp : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εsp Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εsp Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      ∀ A : ℝ, 1 < A →
      (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          q.neckRadius t ≤ r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ'' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
        LargerBallCanonicalLateSupply F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
          (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A)
    (hP6b : ∃ εP6 : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εP6 Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j) (T.lookahead j)
        (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      CanonicalLateCore F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
        (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ)) :
    enhancedSurgeryFullExistence P g :=
  a12EnhancedFull_of_gaps_v6fwd_gen P g firstStandardAdditionalCeiling.{u} secondStandardAdditionalCeiling.{u} hspine hP6b

theorem hspineNrt_of_hspineOld (P : OrientedThreeStage.{u}) (g : P.Metric)
    (X1 X2 : ClosedBirthConstants → ℝ)
    (hspine : ∃ εsp : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εsp Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εsp Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      ∀ A : ℝ, 1 < A →
      (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          (∀ w : ℝ, (t : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (t : ℝ) → q.neckRadius w ≤ r) →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ'' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
        LargerBallCanonicalLateSupply F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
          (secondClosedTermCeiling.{u} X2 Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A) :
    ∃ εsp : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εsp Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εsp Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      ∀ A : ℝ, 1 < A →
      (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          q.neckRadius t ≤ r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ'' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
        LargerBallCanonicalLateSupply F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
          (secondClosedTermCeiling.{u} X2 Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A := by
  obtain ⟨εsp, hεsp, hp⟩ := hspine
  refine ⟨εsp, hεsp, fun S F q hT hd ha hr ho A hA hw hb => hp S F q hT hd ha hr ho A hA ?_ hb⟩
  obtain ⟨κ'', hκ'', T, hT, hK⟩ := hw
  refine ⟨κ'', hκ'', T, hT, fun n t p r hTt htr hcurv hvol hold => ?_⟩
  exact hK n t p r hTt htr hcurv hvol (hold t (by nlinarith [sq_nonneg r]) le_rfl)

theorem canonicalLateCore_of_extended_retention (P : OrientedThreeStage.{u}) (g : P.Metric)
    (X1 X2 : ClosedBirthConstants → ℝ)
    (hP6b : ∃ εP6 : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εP6 Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j) (T.lookahead j)
        (T.request j)) →
      SameConstructionRetentionSupply T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      CanonicalLateCore F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
        (secondClosedTermCeiling.{u} X2 Γ)) :
    ∃ εP6 : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εP6 Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j) (T.lookahead j)
        (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      CanonicalLateCore F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
        (secondClosedTermCeiling.{u} X2 Γ) := by
  obtain ⟨εP6, hεP6, hp⟩ := hP6b
  exact ⟨εP6, hεP6, fun Cdist εReserve T hB hS F q hT hd ha hr ho =>
    hp Cdist εReserve T hB (scrs_of_plus hS) F q hT hd ha hr ho⟩

end DifferentialGeometry.RicciFlow.LongTime

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistoryRescale.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalizedStageTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem edist_heq {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (hAB : A = B) {gA : A.Metric}
    {gB : B.Metric} (hg : HEq gA gB) {a a' : A.Carrier} {b b' : B.Carrier} (ha : HEq a b)
    (ha' : HEq a' b') :
    riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) gA a a' = riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) gB b b' := by
  subst hAB
  cases eq_of_heq hg
  cases eq_of_heq ha
  cases eq_of_heq ha'
  rfl

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.activeStage_eq_succ_of_time (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    (σ : Icc (0 : ℝ) H.horizon) (hσ : (σ : ℝ) = H.time i.succ) : H.activeStage σ = i.succ :=
  H.activeStage_eq_of_maximal σ i.succ (le_of_eq hσ.symm)
    (fun _ hk => H.time_strictMono.le_iff_le.mp (hk.trans (le_of_eq hσ)))

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stageMetric_heq_output (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    (σ : Icc (0 : ℝ) H.horizon) (hσ : (σ : ℝ) = H.time i.succ) :
    HEq (H.stageMetric (H.activeStage σ) σ) (H.event i).outputMetric := by
  refine (EventData.ObservedHistory.stageMetric_heq_of_idx H (H.activeStage_eq_succ_of_time i σ hσ) σ).trans
    (heq_of_eq ?_)
  rw [hσ, H.stageMetric_initial, H.event_output]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hcen_history (H : EventData.ObservedHistory.{u}) {ε C1f C2f m : ℝ} {kk : ℕ}
    {Tn aSeed : Icc (0 : ℝ) H.horizon} {haT : aSeed ≤ Tn} {pT : (H.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    (i : Fin H.eventCount) (σ : Icc (0 : ℝ) H.horizon) (hsT : σ ≤ Tn) (has : aSeed ≤ σ)
    (y : (H.stageAt σ).Carrier) (hσ : (σ : ℝ) = H.time i.succ)
    (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier) (hyq : HEq y q)
    (hcp : (H.event i).RegularCrossing p' q)
    (hSFP : ∃ (o : (H.stage i.castSucc).Carrier) (o' : (H.stage i.succ).Carrier)
      (hco : (H.event i).RegularCrossing o o') (r d : ℝ),
      (∀ (t : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ t) (hvt : t ≤ Tn),
        H.time i.castSucc ≤ t → (t : ℝ) < H.time i.succ →
        HEq (seedTrace.point (H.activeStage t) (H.activeStage_mono hav)
          (H.activeStage_mono hvt)) o) ∧
      HEq (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
        (H.activeStage_mono hsT)) o' ∧
      0 ≤ d ∧ riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.event i).outputMetric o' q =
        ENNReal.ofReal d ∧ 17 * (d + 1) < 16 * r ∧
      IsCompact (riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.event i).terminal.metric
        ⟨o, hco.mem_terminalRegularRegion (H.event i)⟩ r) ∧
      Subtype.val '' riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.event i).terminal.metric
        ⟨o, hco.mem_terminalRegularRegion (H.event i)⟩ r ⊆
          interior (Subtype.val '' (H.event i).old))
    (D : (H.event i).BufferedFootprintData p' q ε C1f C2f m kk) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ (t : Icc (0 : ℝ) H.horizon) (z : (H.stageAt t).Carrier),
      (t : ℝ) = D.v n → HEq z p' → ∀ (hav : aSeed ≤ t) (hvt : t ≤ Tn),
      riemannianEDistOf (H.stageMetric (H.activeStage t) t)
          (seedTrace.point (H.activeStage t) (H.activeStage_mono hav)
            (H.activeStage_mono hvt)) z ≤
        riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
            (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
              (H.activeStage_mono hsT)) y +
          ENNReal.ofReal η := by
  obtain ⟨o, o', hco, r, d, hot, hoσ, hd0, hd, hr, hK, hKold⟩ := hSFP
  have hev := (H.event i).seedDist_seq_le hco hcp hd0 hd hr hK hKold D.v_mem
    D.v_tendsto hη
  have hRHS : riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.stageMetric (H.activeStage σ) σ)
      (seedTrace.point (H.activeStage σ) (H.activeStage_mono has) (H.activeStage_mono hsT)) y =
      riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.event i).outputMetric o' q :=
    edist_heq (congrArg H.stage (H.activeStage_eq_succ_of_time i σ hσ))
      (H.stageMetric_heq_output i σ hσ) hoσ hyq
  filter_upwards [hev] with n hn t z ht hz hav hvt
  have ht0 : H.time i.castSucc ≤ t := by
    rw [ht]
    exact (D.v_mem n).1.le
  have ht1 : (t : ℝ) < H.time i.succ := by
    rw [ht]
    exact (D.v_mem n).2
  have hmet : HEq (H.stageMetric (H.activeStage t) t)
      ((H.event i).incoming.flow.metric (D.v n)) := by
    have h2 : (H.event i).incoming.flow.metric (t : ℝ) =
        (H.event i).incoming.flow.metric (D.v n) := by rw [ht]
    exact (EventData.ObservedHistory.stageMetric_slab_heq i ht0 ht1).trans (heq_of_eq h2)
  rw [edist_heq (congrArg H.stage (H.activeStage_eq_castSucc i t ht0 ht1)) hmet
    (hot t hav hvt ht0 ht1) hz, hRHS]
  exact hn

end ObservedHistory

theorem hcen_slot {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ε C1 C2 : ℝ) (Ctime : NNReal) (C1f C2f m : ℝ) (kk : ℕ) :
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (Tn aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ Tn) (pT : (H.stageAt Tn).Carrier)
        (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
          (H.activeStage_mono haT) pT)
        (i : Fin H.eventCount) (σ : Icc (0 : ℝ) H.horizon) (hsT : σ ≤ Tn) (has : aSeed ≤ σ)
        (y : (H.stageAt σ).Carrier), (σ : ℝ) = H.time i.succ →
        ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y →
        ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier), HEq y q →
        (H.event i).RegularCrossing p' q →
        (∃ (o : (H.stage i.castSucc).Carrier) (o' : (H.stage i.succ).Carrier)
          (hco : (H.event i).RegularCrossing o o') (r d : ℝ),
          (∀ (t : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ t) (hvt : t ≤ Tn),
            H.time i.castSucc ≤ t → (t : ℝ) < H.time i.succ →
            HEq (seedTrace.point (H.activeStage t) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) o) ∧
          HEq (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) o' ∧
          0 ≤ d ∧ riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.event i).outputMetric o' q =
            ENNReal.ofReal d ∧ 17 * (d + 1) < 16 * r ∧
          IsCompact (riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.event i).terminal.metric
            ⟨o, hco.mem_terminalRegularRegion (H.event i)⟩ r) ∧
          Subtype.val '' riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.event i).terminal.metric
            ⟨o, hco.mem_terminalRegularRegion (H.event i)⟩ r ⊆
              interior (Subtype.val '' (H.event i).old)) →
        ∀ (D : (H.event i).BufferedFootprintData p' q ε C1f C2f m kk) (η : ℝ), 0 < η →
        ∀ᶠ n in atTop, ∀ (t : Icc (0 : ℝ) H.horizon) (z : (H.stageAt t).Carrier),
          (t : ℝ) = D.v n → HEq z p' → ∀ (hav : aSeed ≤ t) (hvt : t ≤ Tn),
          riemannianEDistOf (H.stageMetric (H.activeStage t) t)
              (seedTrace.point (H.activeStage t) (H.activeStage_mono hav)
                (H.activeStage_mono hvt)) z ≤
            riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
                (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                  (H.activeStage_mono hsT)) y +
              ENNReal.ofReal η := by
  intro nn cc hcc H Tn aSeed haT pT seedTrace i σ hsT has y hσ _ p' q hyq hcp hSFP D η hη
  exact H.hcen_history (haT := haT) seedTrace i σ hsT has y hσ p' q hyq hcp hSFP D hη

end DifferentialGeometry.RicciFlow.LongTime

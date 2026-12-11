module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalizedBadSequence
public import DifferentialGeometry.Analysis.Calculus.LeftBadLocalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalizedStageTransfer

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {pp : CutoffParameters}

theorem stage_localizedBad (Rc : GeometricCutoffRecord H i pp)
    {ε C1 C2 ηfine C1f C2f m : ℝ} {kk : ℕ} {Ctime : ℝ≥0}
    (h1 : 2 * C1f ≤ C1) (h2 : 1000 * C2f ≤ C2) (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ε / 2))
    (hcapW : ∀ (b : (H.event i).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2
        ((Rc.static b).inclusion ((Rc.static b).witness.cap x)), W.capTubeHasNeckChart ε)
    {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier}
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (H.stageAt σ).Carrier)
    (hσ : (σ : ℝ) = H.time i.succ) (haσ : aSeed < σ)
    (hR : 0 < metricScalarAt (H.stageMetric (H.activeStage σ) σ) y) {L : ℝ} (hL : 0 < L)
    (hfoot : ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier), HEq y q →
      (H.event i).RegularCrossing p' q →
      Nonempty ((H.event i).BufferedFootprintData p' q ε C1f C2f m kk))
    (hcen : ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier), HEq y q →
      ∀ (D : (H.event i).BufferedFootprintData p' q ε C1f C2f m kk) (η : ℝ), 0 < η →
      ∀ᶠ n in atTop, ∀ (t : Icc (0 : ℝ) H.horizon) (z : (H.stageAt t).Carrier),
        (t : ℝ) = D.v n → HEq z p' → ∀ (hav : aSeed ≤ t) (hvt : t ≤ Tn),
        riemannianEDistOf (H.stageMetric (H.activeStage t) t)
            (seedTrace.point (H.activeStage t) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal η)
    (hsel : ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y) :
    LeftLocalizedBadAt (fun t : Icc (0 : ℝ) H.horizon => (t : ℝ))
      (fun t z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) ηfine C1f C2f
        z, W.capTubeHasNeckChart ηfine ∧ W.HasMargins m)
      (fun t z => metricScalarAt (H.stageMetric (H.activeStage t) t) z)
      (fun t z => if h : aSeed ≤ t ∧ t ≤ Tn then
        riemannianEDistOf (H.stageMetric (H.activeStage t) t)
          (seedTrace.point (H.activeStage t) (H.activeStage_mono h.1) (H.activeStage_mono h.2)) z
        else 0)
      σ (metricScalarAt (H.stageMetric (H.activeStage σ) σ) y) L
      (riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
        (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
          (H.activeStage_mono hsT)) y) := by
  obtain rfl : σ = H.stageTime i.succ := Subtype.ext hσ
  have hP : H.stageAt (H.stageTime i.succ) = H.stage i.succ :=
    congrArg H.stage (H.activeStage_stageTime i.succ)
  obtain ⟨q, hq⟩ : ∃ q : (H.stage i.succ).Carrier, HEq y q :=
    ⟨cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier hP) y, (cast_heq _ _).symm⟩
  have hg : HEq (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ))
      (H.event i).outputMetric :=
    (EventData.ObservedHistory.stageMetric_heq_of_idx H (H.activeStage_stageTime i.succ) _).trans
      (heq_of_eq ((H.stageMetric_initial i.succ).trans (H.event_output i).symm))
  rcases Rc.postCover q with ⟨b, x, hbx⟩ | ⟨p', hcross⟩
  · exact (Rc.false_of_stage_cap hcapW b x (hq.trans (heq_of_eq hbx)) hsel).elim
  obtain ⟨D⟩ := hfoot p' q hq hcross
  have hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 q,
      W.capTubeHasNeckChart ε := fun hW =>
    hsel ((EventData.ObservedHistory.hasSpatialCanonicalTimeControl_iff_of_boundary
      (Or.inl (H.boundary_of_stageTime i.succ))).mpr
        ((EventData.ObservedHistory.spatial_iff_heq hP hg hq).mpr hW))
  have hfreq := EventData.MetricCutCapEvent.frequently_not_fineMargin D hle h1 h2 hnot
  have hRy := DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.metricScalarAt_eq_of_heq hP hg hq
  intro δ hδ η hη
  have hratio : ∀ᶠ n in atTop, |metricScalarAt ((H.event i).incoming.flow.metric (D.v n)) p' /
      metricScalarAt (H.event i).outputMetric q - 1| < η := by
    filter_upwards [Metric.tendsto_nhds.mp D.ratio_tendsto_one η hη] with n hn
    rwa [Real.dist_eq] at hn
  have hsq : 0 < Real.sqrt (metricScalarAt
      (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ)) y) :=
    Real.sqrt_pos.mpr hR
  have hD := hcen p' q hq D (L / (4 * Real.sqrt (metricScalarAt
    (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ)) y))) (by positivity)
  have haσ' : (aSeed : ℝ) < H.time i.succ := haσ
  have hlow : ∀ᶠ n in atTop, (aSeed : ℝ) < D.v n := D.v_tendsto.eventually (lt_mem_nhds haσ')
  obtain ⟨n, hbad, hn1, hn2, hn3, hn4⟩ := (hfreq.and_eventually ((D.v_tendsto.eventually
    (lt_mem_nhds (sub_lt_self (H.time i.succ) hδ))).and (hratio.and (hD.and hlow)))).exists
  have hIcc := H.mem_Icc_of_mem_slab i (D.v_mem n)
  let t : Icc (0 : ℝ) H.horizon := ⟨D.v n, hIcc⟩
  have ht0 : H.time i.castSucc ≤ t := (D.v_mem n).1.le
  have ht1 : (t : ℝ) < H.time i.succ := (D.v_mem n).2
  have hPt : H.stageAt t = H.stage i.castSucc :=
    congrArg H.stage (H.activeStage_eq_castSucc i t ht0 ht1)
  obtain ⟨z, hz⟩ : ∃ z : (H.stageAt t).Carrier, HEq z p' :=
    ⟨cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier hPt).symm p', cast_heq _ _⟩
  have hsc := DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.metricScalarAt_eq_of_heq hPt (EventData.ObservedHistory.stageMetric_slab_heq i ht0 ht1) hz
  have hav : aSeed ≤ t := Subtype.coe_le_coe.mp hn4.le
  have hσT : H.time i.succ ≤ (Tn : ℝ) := Subtype.coe_le_coe.mpr hsT
  have hvt : t ≤ Tn := Subtype.coe_le_coe.mp (ht1.le.trans hσT)
  refine ⟨t, z, hn1, ht1, fun hW => hbad ((EventData.ObservedHistory.exists_witness_with_margins_slab_iff i ht0 ht1
    hz).mp hW), ?_, ?_⟩
  · change |metricScalarAt (H.stageMetric (H.activeStage t) t) z / _ - 1| < η
    rw [hsc, hRy]
    exact hn2
  · change (if h : aSeed ≤ t ∧ t ≤ Tn then _ else 0) ≤ _
    split_ifs with hh
    · exact hn3 t z rfl hz hav hvt
    · exact absurd ⟨hav, hvt⟩ hh

end GeometricCutoffRecord

namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rerun_data_of_localized {Kh : ℕ → EventData.ObservedHistory.{u}} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {Bad : ∀ k (t : Icc (0 : ℝ) (Kh k).horizon), ((Kh k).stageAt t).Carrier → Prop}
    (Tn aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k)
    (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier)
    (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
      ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
    (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
    (R L : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k)
    (hRpos : ∀ k, 0 < R k) (hRr : ∀ k : ℕ, (k : ℝ) + 1 ≤ R k) (hL : Tendsto L atTop atTop)
    (hgood : ∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
      (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
      ∀ z : ((Kh k).stageAt v).Carrier,
        riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
            ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
              ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
          riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
              ((seedTrace k).point ((Kh k).activeStage (σ k))
                ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
            ENNReal.ofReal (L k / Real.sqrt (R k)) →
        4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
        (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k)
    (hwin' : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k)
    (hroom : Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop)
    (lo : ℕ → ℝ) (hlo : ∀ k, lo k < σ k)
    (hloc : ∀ k, aSeed k < σ k → 0 < L k →
      LeftLocalizedBadAt (fun t : Icc (0 : ℝ) (Kh k).horizon => (t : ℝ)) (Bad k)
        (fun t z => metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage t) t) z)
        (fun t z => if h : aSeed k ≤ t ∧ t ≤ Tn k then
          riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage t) t)
            ((seedTrace k).point ((Kh k).activeStage t) ((Kh k).activeStage_mono h.1)
              ((Kh k).activeStage_mono h.2)) z
          else 0)
        (σ k) (R k) (L k)
        (riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
          ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
            ((Kh k).activeStage_mono (hsT k))) (y k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, k ≤ φ k) ∧
    ∃ (t : ∀ k, Icc (0 : ℝ) (Kh (φ k)).horizon) (z : ∀ k, ((Kh (φ k)).stageAt (t k)).Carrier)
      (R' : ℕ → ℝ) (hsT' : ∀ k, t k ≤ Tn (φ k)) (has' : ∀ k, aSeed (φ k) ≤ t k),
      (∀ k, R' k =
        metricScalarAt ((Kh (φ k)).stageMetric ((Kh (φ k)).activeStage (t k)) (t k)) (z k)) ∧
      (∀ k, lo (φ k) < t k ∧ (t k : ℝ) < σ (φ k)) ∧
      (∀ k, Bad (φ k) (t k) (z k)) ∧
      (∀ k, 0 < R' k) ∧ (∀ k : ℕ, (k : ℝ) + 1 < R' k) ∧
      (∀ k, ∀ (v : Icc (0 : ℝ) (Kh (φ k)).horizon) (hav : aSeed (φ k) ≤ v) (hvs : v ≤ t k),
        (t k : ℝ) - (L (φ k) / 2) ^ 2 / R' k ≤ (v : ℝ) →
        ∀ w : ((Kh (φ k)).stageAt v).Carrier,
          riemannianEDistOf ((Kh (φ k)).stageMetric ((Kh (φ k)).activeStage v) v)
              ((seedTrace (φ k)).point ((Kh (φ k)).activeStage v)
                ((Kh (φ k)).activeStage_mono hav)
                ((Kh (φ k)).activeStage_mono (hvs.trans (hsT' k)))) w ≤
            riemannianEDistOf ((Kh (φ k)).stageMetric ((Kh (φ k)).activeStage (t k)) (t k))
                ((seedTrace (φ k)).point ((Kh (φ k)).activeStage (t k))
                  ((Kh (φ k)).activeStage_mono (has' k))
                  ((Kh (φ k)).activeStage_mono (hsT' k))) (z k) +
              ENNReal.ofReal (L (φ k) / 2 / Real.sqrt (R' k)) →
          8 * R' k ≤ metricScalarAt ((Kh (φ k)).stageMetric ((Kh (φ k)).activeStage v) v) w →
          (Kh (φ k)).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v w) ∧
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed (φ k) : ℝ) ≤ t k - T / R' k) ∧
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop,
        (Tn (φ k) : ℝ) - 1 ^ 2 / 2 ≤ (t k : ℝ) - T / R' k) ∧
      Tendsto (fun k => R' k * ((t k : ℝ) - ((Tn (φ k) : ℝ) - 1 ^ 2 / 2))) atTop atTop ∧
      Tendsto (fun k => 1 / 200 * Real.sqrt (R' k)) atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hwin 1 one_pos).and (hL.eventually_gt_atTop 0))
  let φ : ℕ → ℕ := fun k => 2 * (k + N) + 2
  have hφmono : StrictMono φ := fun a b hab => by
    change 2 * (a + N) + 2 < 2 * (b + N) + 2
    omega
  have hφk : ∀ k, k ≤ φ k := fun k => by
    change k ≤ 2 * (k + N) + 2
    omega
  have hφN : ∀ k, N ≤ φ k := fun k => by
    change N ≤ 2 * (k + N) + 2
    omega
  have hφt : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  have haσ : ∀ k, aSeed (φ k) < σ (φ k) := fun k => by
    have h := (hN (φ k) (hφN k)).1
    have hr := hRpos (φ k)
    have : 0 < 1 / R (φ k) := by positivity
    exact Subtype.coe_lt_coe.mp (by linarith)
  have hLpos : ∀ k, 0 < L (φ k) := fun k => (hN (φ k) (hφN k)).2
  have ha : ∀ k, max (aSeed (φ k) : ℝ) (lo (φ k)) < σ (φ k) := fun k =>
    max_lt (Subtype.coe_lt_coe.mpr (haσ k)) (hlo (φ k))
  obtain ⟨t, z, hfact, hA, hρ⟩ := DifferentialGeometry.Analysis.Calculus.localized_left_bad_sequence
    (a := fun k => max (aSeed (φ k) : ℝ) (lo (φ k)))
    (fun k => hloc (φ k) (haσ k) (hLpos k)) ha (fun k => hRpos (φ k)) hLpos
  have has' : ∀ k, aSeed (φ k) ≤ t k := fun k =>
    Subtype.coe_le_coe.mp ((le_max_left _ _).trans (hfact k).1.le)
  have hsT' : ∀ k, t k ≤ Tn (φ k) := fun k =>
    Subtype.coe_le_coe.mp ((hfact k).2.1.le.trans (Subtype.coe_le_coe.mpr (hsT (φ k))))
  let R' : ℕ → ℝ := fun k =>
    metricScalarAt ((Kh (φ k)).stageMetric ((Kh (φ k)).activeStage (t k)) (t k)) (z k)
  have hhalf : ∀ k, R (φ k) / 2 ≤ R' k := fun k => (hfact k).2.2.2.1
  have hR'pos : ∀ k, 0 < R' k := fun k => by
    have := hRpos (φ k)
    have := hhalf k
    linarith
  have hR'r : ∀ k : ℕ, (k : ℝ) + 1 < R' k := fun k => by
    have hcast : ((φ k : ℕ) : ℝ) = 2 * ((k : ℝ) + N) + 2 := by
      change ((2 * (k + N) + 2 : ℕ) : ℝ) = _
      push_cast
      ring
    have := hRr (φ k)
    have := hhalf k
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  refine ⟨φ, hφmono, hφk, t, z, R', hsT', has', fun _ => rfl,
    fun k => ⟨(le_max_right _ _).trans_lt (hfact k).1, (hfact k).2.1⟩,
    fun k => (hfact k).2.2.1, hR'pos, hR'r, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hσσ : t k ≤ σ (φ k) := Subtype.coe_le_coe.mp (hfact k).2.1.le
    have hc := (hfact k).2.2.2.2.2
    have hcen : riemannianEDistOf ((Kh (φ k)).stageMetric ((Kh (φ k)).activeStage (t k)) (t k))
        ((seedTrace (φ k)).point ((Kh (φ k)).activeStage (t k))
          ((Kh (φ k)).activeStage_mono (has' k))
          ((Kh (φ k)).activeStage_mono (hσσ.trans (hsT (φ k))))) (z k) ≤
        riemannianEDistOf ((Kh (φ k)).stageMetric ((Kh (φ k)).activeStage (σ (φ k))) (σ (φ k)))
            ((seedTrace (φ k)).point ((Kh (φ k)).activeStage (σ (φ k)))
              ((Kh (φ k)).activeStage_mono (has (φ k)))
              ((Kh (φ k)).activeStage_mono (hsT (φ k)))) (y (φ k)) +
          ENNReal.ofReal (L (φ k) / (4 * Real.sqrt (R (φ k)))) := by
      split_ifs at hc with hh
      · exact hc
      · exact absurd ⟨has' k, hsT' k⟩ hh
    exact EventData.ObservedHistory.leftShift_rerun (haT (φ k)) (hsT (φ k)) (has (φ k)) hσσ (has' k)
      (seedTrace (φ k)) (y (φ k)) (z k) (hRpos (φ k)) (hhalf k) (hLpos k).le
      (hfact k).2.2.2.2.1 hcen (hgood (φ k))
  · intro T hT
    filter_upwards [hφt.eventually (hwin (3 * T) (by positivity)), hA.eventually (gt_mem_nhds hT)]
      with k hk1 hk2
    have hr := hRpos (φ k)
    have hr' := hR'pos k
    have e1 : (σ (φ k) : ℝ) - t k < T / R (φ k) := by
      rw [lt_div_iff₀ hr]
      linarith
    have e2 : T / R' k ≤ 2 * T / R (φ k) := by
      rw [div_le_div_iff₀ hr' hr]
      nlinarith [hhalf k]
    have e3 : 3 * T / R (φ k) = T / R (φ k) + 2 * T / R (φ k) := by ring
    linarith
  · intro T hT
    filter_upwards [hφt.eventually (hwin' (3 * T) (by positivity)), hA.eventually (gt_mem_nhds hT)]
      with k hk1 hk2
    have hr := hRpos (φ k)
    have hr' := hR'pos k
    have e1 : (σ (φ k) : ℝ) - t k < T / R (φ k) := by
      rw [lt_div_iff₀ hr]
      linarith
    have e2 : T / R' k ≤ 2 * T / R (φ k) := by
      rw [div_le_div_iff₀ hr' hr]
      nlinarith [hhalf k]
    have e3 : 3 * T / R (φ k) = T / R (φ k) + 2 * T / R (φ k) := by ring
    linarith
  · have hB := hroom.comp hφt
    have hlow := tendsto_atTop_add_const_right atTop (-2) (hB.atTop_div_const two_pos)
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [hB.eventually_gt_atTop 0, hA.eventually (gt_mem_nhds one_pos),
      hρ.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with k hk1 hk2 hk3
    have hr := hRpos (φ k)
    simp only [comp_apply] at hk1 ⊢
    have hX : 0 ≤ (σ (φ k) : ℝ) - ((Tn (φ k) : ℝ) - 1 ^ 2 / 2) :=
      (pos_of_mul_pos_right hk1 hr.le).le
    have hst : 0 ≤ (σ (φ k) : ℝ) - t k := sub_nonneg.mpr (hfact k).2.1.le
    have hR'2 : R' k ≤ 2 * R (φ k) := by
      rw [div_lt_iff₀ hr] at hk3
      linarith
    have i1 := mul_le_mul_of_nonneg_right (hhalf k) hX
    have i2 := mul_le_mul_of_nonneg_right hR'2 hst
    have e1 : R' k * ((t k : ℝ) - ((Tn (φ k) : ℝ) - 1 ^ 2 / 2)) =
        R' k * ((σ (φ k) : ℝ) - ((Tn (φ k) : ℝ) - 1 ^ 2 / 2)) - R' k * ((σ (φ k) : ℝ) - t k) := by
      ring
    have e2 : R (φ k) * ((σ (φ k) : ℝ) - ((Tn (φ k) : ℝ) - 1 ^ 2 / 2)) / 2 =
        R (φ k) / 2 * ((σ (φ k) : ℝ) - ((Tn (φ k) : ℝ) - 1 ^ 2 / 2)) := by ring
    have e3 : 2 * R (φ k) * ((σ (φ k) : ℝ) - t k) = 2 * (R (φ k) * ((σ (φ k) : ℝ) - t k)) := by
      ring
    linarith
  · have hR'top : Tendsto R' atTop atTop := tendsto_atTop_mono (fun k => (hR'r k).le)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_sqrt_atTop.comp hR'top)

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

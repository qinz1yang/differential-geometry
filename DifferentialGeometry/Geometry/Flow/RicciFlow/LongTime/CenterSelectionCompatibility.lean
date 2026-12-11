module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BadTransitionPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateLinkedCanonicalWindows

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling firstStandardAdditionalCeiling secondStandardAdditionalCeiling p6Ctime p6BadC htransMBad)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem scalar_le_of_notGood {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hcan : DifferentialGeometry.RicciFlow.LongTime.HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (n : ℕ) {c : ℝ} (hc : 0 < c)
    (v : Icc (0 : ℝ) ((F.tower.history n).rescale c hc).toHistory.horizon)
    (z : (((F.tower.history n).rescale c hc).toHistory.stageAt v).Carrier)
    (hbad : ¬ ((F.tower.history n).rescale c hc).toHistory.HasSpatialCanonicalTimeControl
      ε C1 C2 Ctime v z) :
    metricScalarAt (((F.tower.history n).rescale c hc).toHistory.stageMetric
        (((F.tower.history n).rescale c hc).toHistory.activeStage v) v) z ≤
      c * (q.neckRadius (c * (v : ℝ)) ^ 2)⁻¹ := by
  by_contra h
  rw [not_le] at h
  have hR : ((q.rescale c hc).neckRadius v ^ 2)⁻¹ <
      metricScalarAt (((F.tower.history n).rescale c hc).toHistory.stageMetric
        (((F.tower.history n).rescale c hc).toHistory.activeStage v) v) z := by
    rw [Surgery.Topology.RetainedCoreHistory.neckRadius_rescale_inv_sq hc q]
    exact h
  exact hbad ⟨(F.tower.history n).canonical_rescale hc (hcan n) v z hR,
    fun hlo hhi => (F.tower.history n).derivative_rescale hc
      (fun w x hlo' hhi' hR' =>
        DifferentialGeometry.RicciFlow.LongTime.stageDerivative_of_timeDerivativeSupply hder n w x hlo' hhi' hR')
      v z hlo hhi hR⟩

theorem hcompat_of_selection {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hcan : DifferentialGeometry.RicciFlow.LongTime.HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) :
    let Kh : ℕ → ObservedHistory.{u} := fun k =>
      ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
    ∀ (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
      (R : ℕ → ℝ),
      (∀ k, R k =
        metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
      (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
      (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
      ∀ k : ℕ, ((k : ℝ) + 1) * q.neckRadius (c k * (σ k : ℝ)) ^ 2 ≤ c k := by
  intro Kh σ y R hRdef hRr hbad k
  have h := scalar_le_of_notGood hcan hder (ind k) (hc k) (σ k) (y k) (hbad k)
  have ht : 0 ≤ c k * (σ k : ℝ) := mul_nonneg (hc k).le (σ k).2.1
  have hρ : 0 < q.neckRadius (c k * (σ k : ℝ)) ^ 2 := pow_pos (q.neckRadius_pos _ ht) 2
  have h2 : (k : ℝ) + 1 ≤ c k * (q.neckRadius (c k * (σ k : ℝ)) ^ 2)⁻¹ :=
    (hRr k).trans ((hRdef k).le.trans h)
  rw [← div_eq_mul_inv, le_div_iff₀ hρ] at h2
  exact h2

theorem six_lt_mul_scale_of_selection {H : Surgery.Topology.RetainedCoreHistory.{u}} {p : Surgery.Topology.CutoffParameters}
    {i : Fin H.eventCount} (Rc : Surgery.Topology.GeometricCutoffRecord H.toHistory i p) {c κ : ℝ}
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hsel : κ * p.neckRadius (H.time i.succ) ^ 2 ≤ c) (hκ : 12 ≤ κ)
    (b : (H.toHistory.event i).RetainedBoundaryIndex) :
    6 < c * (Rc.static b).neck.scale := by
  have ht : 0 ≤ H.time i.succ := H.toHistory.time_nonneg i.succ
  have hδ0 := p.delta_pos _ ht
  have hδ1 := p.delta_lt_one _ ht
  have hρ0 := p.neckRadius_pos _ ht
  set δ := p.delta (H.time i.succ)
  set ρ := p.neckRadius (H.time i.succ)
  have hS := Surgery.Topology.RetainedCoreHistory.inv_two_mul_sq_lt_static_scale_record_delta Rc
    (δ₀ := δ) (ρ₁ := ρ) (ρ₀ := δ ^ 2 * ρ) hΛδ le_rfl le_rfl le_rfl b
  set S := (Rc.static b).neck.scale
  have hSpos : 0 < S := (Rc.static b).neck.scale_pos
  have hκρ : 0 < κ * ρ ^ 2 := by positivity
  have hδ4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
  have hA : κ * ρ ^ 2 * (2 * (δ ^ 2 * ρ) ^ 2)⁻¹ = κ / (2 * δ ^ 4) := by
    field_simp
  have h6 : 6 ≤ κ / (2 * δ ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h1 : κ * ρ ^ 2 * (2 * (δ ^ 2 * ρ) ^ 2)⁻¹ < κ * ρ ^ 2 * S :=
    mul_lt_mul_of_pos_left hS hκρ
  have h2 : κ * ρ ^ 2 * S ≤ c * S := mul_le_mul_of_nonneg_right hsel hSpos.le
  linarith

theorem hrec6_of_selection {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (hP5L : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q)
    (hδq : Tendsto q.delta atTop (𝓝 0)) (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) :
    let Kh : ℕ → ObservedHistory.{u} := fun k =>
      ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
    ∀ i : ∀ k, Fin (Kh k).eventCount,
      Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
      (∀ᶠ k : ℕ in atTop,
        ((k : ℝ) + 1) * q.neckRadius (c k * (Kh k).time (i k).succ) ^ 2 ≤ c k) →
      ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
      ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
        (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
          Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale := by
  intro Kh i hlate hsel εcap Rcap mcap hεcap
  obtain ⟨T, hT⟩ := hP5L Rcap εcap mcap hεcap
  have hΛ : 0 < q.recenterConstant := by linarith [q.recenterConstant_ge_four]
  obtain ⟨Tδ, hTδ⟩ := Filter.eventually_atTop.mp
    (hδq.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * q.recenterConstant))))
  have e : ∀ k, c k * (Kh k).time (i k).succ = (F.tower.history (ind k)).time (i k).succ :=
    fun k => mul_div_cancel₀ _ (hc k).ne'
  have hev : ∀ᶠ k in atTop, max T Tδ ≤ (F.tower.history (ind k)).time (i k).succ := by
    filter_upwards [hlate.eventually_ge_atTop (max T Tδ)] with k hk
    exact e k ▸ hk
  filter_upwards [hev, hsel, eventually_ge_atTop 11] with k hk hks hk11
  obtain ⟨p, hpδ, hpρ, -, hprc, hD, hacc, hord, records, hlink⟩ := hT (ind k)
  have hkT : T ≤ (F.tower.history (ind k)).time (i k).succ := (le_max_left _ _).trans hk
  have hkδ : q.delta ((F.tower.history (ind k)).time (i k).succ) ≤
      1 / (2 * q.recenterConstant) := hTδ _ ((le_max_right _ _).trans hk)
  refine ⟨p.rescale (c k) (hc k), (records (i k) hkT).rescale (c k) (hc k),
    fun b => ?_, hacc, hD, hord, fun b => ?_⟩
  · exact ((records (i k) hkT).static b).hasCanonicalWindow_rescale
      (DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow _ (hlink (i k) hkT b))
      (c k) (hc k)
  · have hΛδ : p.recenterConstant * p.delta ((F.tower.history (ind k)).time (i k).succ) ≤
        1 / 2 := by
      rw [hprc, hpδ]
      have h1 := (le_div_iff₀ (by positivity)).1 hkδ
      linarith
    have hsel' : ((k : ℝ) + 1) * p.neckRadius ((F.tower.history (ind k)).time (i k).succ) ^ 2 ≤
        c k := by
      rw [hpρ, ← e k]
      exact hks
    have h12 : (12 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk11
      linarith
    have e2 : (((records (i k) hkT).rescale (c k) (hc k)).static b).neck.scale =
        c k * ((records (i k) hkT).static b).neck.scale :=
      ((records (i k) hkT).static b).rescale_scale (c k) (hc k)
    rw [e2]
    exact six_lt_mul_scale_of_selection (records (i k) hkT) hΛδ hsel' h12 b

theorem hcenE_sel {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (qq : Surgery.Topology.CutoffParameters) {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {C1f C2f m : ℝ} {kk : ℕ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    (hCs1 : DifferentialGeometry.RicciFlow.LongTime.capCollarCs.{u} ε ≤ C1)
    (hCs2 : DifferentialGeometry.RicciFlow.LongTime.capCollarCs.{u} ε ≤ C2)
    (hP5L : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F qq)
    (hδq : Tendsto qq.delta atTop (𝓝 0))
    (hcan : DifferentialGeometry.RicciFlow.LongTime.HistoryCanonicalSupply F qq.neckRadius ε C1 C2)
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F qq.neckRadius Ctime) :
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
          (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
          ((Kh k).event (i k)).RegularCrossing p' q →
          ∀ D : ((Kh k).event (i k)).BufferedFootprintData p' q ε C1f C2f m kk,
          ∀ᶠ n in atTop, ∀ (t : Icc (0 : ℝ) (Kh k).horizon) (z : ((Kh k).stageAt t).Carrier),
            (t : ℝ) = D.v n → HEq z p' → ∀ (hav : aSeed k ≤ t) (hvt : t ≤ Tn k),
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage t) t)
                ((seedTrace k).point ((Kh k).activeStage t) ((Kh k).activeStage_mono hav)
                  ((Kh k).activeStage_mono hvt)) z ≤
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                  ((seedTrace k).point ((Kh k).activeStage (σ k))
                    ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                ENNReal.ofReal (L k / (4 * Real.sqrt (R k))) := by
  intro ind c hc Kh Tn pT hTc aSeed haT hclock h1 hsm seedTrace σ y R hsT has L hRdef hRpos hRr hL
    hsel hgood hwin hwin' hroom hradii i hi
  have hlate : ∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ := by
    intro k
    have hck := hc k
    have has' : (aSeed k : ℝ) ≤ σ k := Subtype.coe_le_coe.mpr (has k)
    have hcl := hclock k
    have h1k := h1 k
    have hT := hTc k
    rw [← hi k]
    nlinarith [mul_le_mul_of_nonneg_left has' hck.le,
      mul_nonneg hck.le (by nlinarith : (0 : ℝ) ≤ (Tn k : ℝ) - 2)]
  obtain ⟨ε₀, hε₀, hseedprot⟩ := LongTime.exists_seed_not_mem_innerWindow.{u}
  obtain ⟨Rcap, mcap, εcap, -, hεcap, hRcap, hcolev⟩ :=
    DifferentialGeometry.RicciFlow.LongTime.capCollar_of_record.{u} hε hε'
  have hselK : ∀ k : ℕ,
      ((k : ℝ) + 1) * qq.neckRadius (c k * (Kh k).time (i k).succ) ^ 2 ≤ c k := by
    intro k
    have h := hcompat_of_selection hcan hder ind c hc σ y R hRdef hRr hsel k
    rwa [hi k] at h
  have hrecEv := hrec6_of_selection hP5L hδq ind c hc i (tendsto_atTop_mono hlate ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_div_const two_pos))
    (Eventually.of_forall hselK) (min (min (1 / 2) ε₀) εcap) Rcap (max mcap 2)
    (lt_min (lt_min (by norm_num) hε₀) hεcap)
  have haσ : ∀ᶠ k in atTop, aSeed k < σ k := by
    filter_upwards [hwin 1 one_pos] with k hk
    have h0 : (0 : ℝ) < 1 / R k := by
      have := hRpos k
      positivity
    exact Subtype.coe_lt_coe.mp (by linarith)
  have hLpos : ∀ᶠ k in atTop, 0 < L k := hL.eventually_gt_atTop 0
  filter_upwards [hrecEv, haσ, hLpos] with k hk haσk hLk
  obtain ⟨pp, Rc, hcan, hacc, hrad, hord, hscale⟩ := hk
  have hacc1 : pp.modelAccuracy ≤ 1 / 2 := hacc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hacc2 : pp.modelAccuracy ≤ ε₀ := hacc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hacc3 : pp.modelAccuracy ≤ εcap := hacc.trans (min_le_right _ _)
  have hord1 : mcap ≤ pp.modelOrder := (le_max_left _ _).trans hord
  have hord2 : 2 ≤ pp.modelOrder := (le_max_right _ _).trans hord
  have hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < pp.modelRadius := hRcap.trans_le hrad
  have hcol := hcolev Rc hcan hacc3 hrad hord1 C1 C2 hCs1 hCs2
  have hseedk : ∀ (b : ((Kh k).event (i k)).RetainedBoundaryIndex)
      (h1' : (Kh k).activeStage (aSeed k) ≤ (i k).succ)
      (h2' : (i k).succ ≤ (Kh k).activeStage (Tn k)),
      (seedTrace k).point (i k).succ h1' h2' ∉ (Rc.static b).window ''
        {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} :=
    fun b h1' h2' => hseedprot Rc hcan hacc2 hord2 hD hscale
      ((Kh k).seed_scalar_succ_le (i k) (haT k) (hsm k) (hclock k) (seedTrace k) (hsT k)
        (has k) (hi k) h1' h2') b
  have hδ : 0 < L k / (4 * Real.sqrt (R k)) := by
    have := Real.sqrt_pos.mpr (hRpos k)
    positivity
  exact (Kh k).hcenE_history (i k) Rc hcan hacc1 hD hcol (haT k) (seedTrace k) (hsT k)
    (has k) (hi k) haσk hseedk (y k) (hsel k) hδ

theorem hcenE_bad (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (kk : ℕ)
    (εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ) :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ LongTime.εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {ε C1 C2 C1f C2f m : ℝ} {Ctime : ℝ≥0}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.firstStandardAdditionalCeiling.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.secondStandardAdditionalCeiling.{u} Γ →
      Ctime = LongTime.p6Ctime.{u} Γ →
      C1f = max (LongTime.p6BadC.{u} Γ) 9 + Real.sqrt (LongTime.p6BadC.{u} Γ) →
      C2f = 1200 * LongTime.p6BadC.{u} Γ → m = LongTime.htransMBad.{u} Γ →
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
          (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
          ((Kh k).event (i k)).RegularCrossing p' q →
          ∀ D : ((Kh k).event (i k)).BufferedFootprintData p' q ε C1f C2f m kk,
          ∀ᶠ n in atTop, ∀ (t : Icc (0 : ℝ) (Kh k).horizon) (z : ((Kh k).stageAt t).Carrier),
            (t : ℝ) = D.v n → HEq z p' → ∀ (hav : aSeed k ≤ t) (hvt : t ≤ Tn k),
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage t) t)
                ((seedTrace k).point ((Kh k).activeStage t) ((Kh k).activeStage_mono hav)
                  ((Kh k).activeStage_mono hvt)) z ≤
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                  ((seedTrace k).point ((Kh k).activeStage (σ k))
                    ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                ENNReal.ofReal (L k / (4 * Real.sqrt (R k)))
    := by
  intro pB Γ Γf hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord ε C1 C2 C1f C2f m
    Ctime hε1 hC1 hC2 hCt hC1f hC2f hm
  subst hε1 hC1 hC2 hCt hC1f hC2f hm
  obtain ⟨F₀, q₀, -, -, ⟨hF₀, hq₀, -⟩, -, -, ⟨-, -, hδ₀⟩, ⟨-, -, -, hP5L₀⟩, -⟩ := id hS
  have hFF : F = F₀ := DifferentialGeometry.RicciFlow.LongTime.rawSurgery_ext (hF.trans hF₀.symm)
  subst F₀
  obtain ⟨-, hcanS, -, hTD⟩ := DifferentialGeometry.RicciFlow.LongTime.outerSupply_twoLevel hS hfine F q₀ hF hq₀
    (DifferentialGeometry.RicciFlow.LongTime.first_ceiling_le_first_closed_term_ceiling LongTime.firstStandardAdditionalCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.second_ceiling_le_second_closed_term_ceiling LongTime.secondStandardAdditionalCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.timeConstant_le_twoLevelTimeBound Γ)
  have hΓ : Γ.epsilon < 1 / 11 := by
    have := Γ.epsilon_small
    linarith
  exact hcenE_sel F q₀ Γ.epsilon_pos hΓ (DifferentialGeometry.RicciFlow.LongTime.cap_collar_constant_le_first_ceiling Γ)
    (DifferentialGeometry.RicciFlow.LongTime.capCollarCeiling_le_secondCeiling Γ) hP5L₀ hδ₀ hcanS hTD



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

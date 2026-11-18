module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.Protection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SurgeryNoShortcut
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedTermCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CenterHistoryDistance
public import DifferentialGeometry.Topology.Filter.AtTop

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open Perelman.CanonicalNeighborhood

theorem BackwardPointTrace.point_heq {H : ObservedHistory.{u}}
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {endpoint : (H.stage last).Carrier}
    (tr : BackwardPointTrace H first last hle endpoint) {j k : Fin (H.eventCount + 1)} (h : j = k)
    (a : first ≤ j) (b : j ≤ last) (c : first ≤ k) (d : k ≤ last) :
    HEq (tr.point j a b) (tr.point k c d) := by
  subst h
  rfl

private theorem six_lt_of_nominal_scale {n : ℕ} (hn : 2 ≤ n) {Q s : ℝ}
    (h : ((n : ℝ) + 1) * max ((n : ℝ) + 1) Q ≤ s) : 6 < s := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmax : (3 : ℝ) ≤ max ((n : ℝ) + 1) Q := hn'.trans (le_max_left _ _)
  nlinarith

theorem six_lt_rescaled_scale {n : ℕ} (hn : 2 ≤ n) {c Q s : ℝ} (hc : 0 < c)
    (h : ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c) Q ≤ s) : 6 < c * s := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : ((n : ℝ) + 1) * (((n : ℝ) + 1) / c) ≤ s :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)).trans h
  have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ c * s := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    calc ((n : ℝ) + 1) * ((n : ℝ) + 1) = c * (((n : ℝ) + 1) * (((n : ℝ) + 1) / c)) := by
          field_simp
      _ ≤ c * s := this
  nlinarith

private theorem eventually_six_lt_scale {ι : ℕ → Type*} {sc : ∀ n, ι n → ℝ} {Q : ℕ → ℝ}
    (h : ∀ n (j : ι n), ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤ sc n j) :
    ∀ᶠ n in atTop, ∀ j : ι n, 6 < sc n j := by
  filter_upwards [eventually_ge_atTop 2] with n hn j
  exact six_lt_of_nominal_scale hn (h n j)

namespace ObservedHistory

theorem activeStage_le_castSucc (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    (t : Icc (0 : ℝ) H.horizon) (ht : (t : ℝ) < H.time i.succ) :
    H.activeStage t ≤ i.castSucc := by
  by_contra hlt
  have hsk : i.succ ≤ H.activeStage t := Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hlt)
  exact absurd (lt_of_lt_of_le ht ((H.time_strictMono.monotone hsk).trans
    (H.activeStage_time_le t))) (lt_irrefl _)

theorem seed_scalar_succ_le (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT 1)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - 1 ^ (2 : ℕ))
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) (hσ : (σ : ℝ) = H.time i.succ)
    (h1 : H.activeStage aSeed ≤ i.succ) (h2 : i.succ ≤ H.activeStage Tn) :
    metricScalarAt (H.event i).outputMetric (seedTrace.point i.succ h1 h2) ≤ 3 := by
  have h := H.seed_scalar_le_of_smallParabolic haT hsmall hclock seedTrace σ has hsT i.succ
    (H.activeStage_eq_succ_of_time i σ hσ) h1 h2
  rw [hσ, H.stageMetric_succ_time i] at h
  norm_num at h
  exact h

end ObservedHistory

theorem exists_seed_not_mem_innerWindow :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {H : ObservedHistory.{u}} {i : Fin H.eventCount} {pp : CutoffParameters}
        (Rc : GeometricCutoffRecord H i pp), (∀ b, (Rc.static b).hasCanonicalWindow) →
        pp.modelAccuracy ≤ ε₀ → 2 ≤ pp.modelOrder →
        StandardCap.transitionEnd + 10 < pp.modelRadius →
        (∀ b, 6 < (Rc.static b).neck.scale) →
        ∀ {z : (H.stage i.succ).Carrier}, metricScalarAt (H.event i).outputMetric z ≤ 3 →
        ∀ b : (H.event i).RetainedBoundaryIndex, z ∉ (Rc.static b).window ''
          {x : standardCapWindow pp.modelRadius | ‖x.val‖ ≤ StandardCap.transitionEnd + 10} := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_capWindow_scalar_lower.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  rintro H i pp Rc hcan hacc hm hD hscale z hz b ⟨x, hx, rfl⟩
  have hx' : ‖x.val‖ < pp.modelRadius := lt_of_le_of_lt hx hD
  have hlow := h (H.event i) hacc hm (Rc.static b) (hcan b) x hx'
  linarith [hscale b]

namespace ObservedHistory

theorem bad_not_mem_innerWindow (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    {pp : CutoffParameters} (Rc : GeometricCutoffRecord H i pp) {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hcol : ∀ (b : (H.event i).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
      ‖x.val‖ ≤ StandardCap.transitionEnd + 10 →
      ∃ W : Geometry.Neck.SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 ((Rc.static b).window x),
        W.capTubeHasNeckChart ε)
    {σ : Icc (0 : ℝ) H.horizon} (hσ : (σ : ℝ) = H.time i.succ) {y : (H.stageAt σ).Carrier}
    (hsel : ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y)
    {q : (H.stage i.succ).Carrier} (hyq : HEq y q) :
    ∀ b : (H.event i).RetainedBoundaryIndex, q ∉ (Rc.static b).window ''
      {x : standardCapWindow pp.modelRadius | ‖x.val‖ ≤ StandardCap.transitionEnd + 10} := by
  rintro b ⟨x, hx, hxq⟩
  obtain ⟨W, hW⟩ := hcol b x hx
  have hσs : H.activeStage σ = i.succ := H.activeStage_eq_succ_of_time i σ hσ
  have hP : H.stageAt σ = H.stage i.succ := congrArg H.stage hσs
  have hb : H.time (H.activeStage σ) = (σ : ℝ) := by rw [hσs, hσ]
  refine hsel ((hasSpatialCanonicalTimeControl_iff_of_boundary (Or.inl hb)).mpr
    ((spatial_iff_heq hP (H.stageMetric_heq_output i σ hσ) hyq).mpr ?_))
  rw [← hxq]
  exact ⟨W, hW⟩

end ObservedHistory

namespace ObservedHistory

theorem hcenE_history (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    {pp : CutoffParameters} (Rc : GeometricCutoffRecord H i pp)
    {ε C1 C2 C1f C2f m : ℝ} {kk : ℕ} {Ctime : ℝ≥0}
    (hcan : ∀ b, (Rc.static b).hasCanonicalWindow) (hacc : pp.modelAccuracy ≤ 1 / 2)
    (hD : StandardCap.transitionEnd + 10 < pp.modelRadius)
    (hcol : ∀ (b : (H.event i).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
      ‖x.val‖ ≤ StandardCap.transitionEnd + 10 →
      ∃ W : Geometry.Neck.SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 ((Rc.static b).window x),
        W.capTubeHasNeckChart ε)
    {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier}
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) (hσ : (σ : ℝ) = H.time i.succ) (haσ : aSeed < σ)
    (hseed : ∀ (b : (H.event i).RetainedBoundaryIndex) (h1 : H.activeStage aSeed ≤ i.succ)
      (h2 : i.succ ≤ H.activeStage Tn), seedTrace.point i.succ h1 h2 ∉ (Rc.static b).window ''
        {x : standardCapWindow pp.modelRadius | ‖x.val‖ ≤ StandardCap.transitionEnd + 10})
    (y : (H.stageAt σ).Carrier) (hsel : ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier), HEq y q →
      (H.event i).RegularCrossing p' q →
      ∀ D : (H.event i).BufferedFootprintData p' q ε C1f C2f m kk,
      ∀ᶠ n in atTop, ∀ (t : Icc (0 : ℝ) H.horizon) (z : (H.stageAt t).Carrier),
        (t : ℝ) = D.v n → HEq z p' → ∀ (hav : aSeed ≤ t) (hvt : t ≤ Tn),
        riemannianEDistOf (H.stageMetric (H.activeStage t) t)
            (seedTrace.point (H.activeStage t) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y + ENNReal.ofReal δ := by
  intro p' q hyq hcp D
  have haσ' : (aSeed : ℝ) < H.time i.succ := by rw [← hσ]; exact Subtype.coe_lt_coe.mpr haσ
  have hf : H.activeStage aSeed ≤ i.castSucc := H.activeStage_le_castSucc i aSeed haσ'
  have hl : i.succ ≤ H.activeStage Tn :=
    H.le_activeStage Tn i.succ (by rw [← hσ]; exact Subtype.coe_le_coe.mpr hsT)
  have hcs : i.castSucc ≤ i.succ := Fin.castSucc_lt_succ.le
  have hco := seedTrace.crossing i hf hl
  have hσs : H.activeStage σ = i.succ := H.activeStage_eq_succ_of_time i σ hσ
  have hσheq : HEq (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
      (H.activeStage_mono hsT)) (seedTrace.point i.succ (hf.trans hcs) hl) :=
    seedTrace.point_heq hσs _ _ _ _
  have hnos := H.surgery_no_shortcut i (fun b => Rc.static b) Rc.old_eq_retained hcan hacc
    hD hco hcp (hseed · (hf.trans hcs) hl) (H.bad_not_mem_innerWindow i Rc hcol hσ hsel hyq)
    hδ
  have hev := (Filter.tendsto_nhdsLT_of_mem_Ioo D.v_mem D.v_tendsto).eventually hnos
  have hRHS : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
      (seedTrace.point (H.activeStage σ) (H.activeStage_mono has) (H.activeStage_mono hsT)) y =
      riemannianEDistOf (H.stageMetric i.succ (H.time i.succ))
        (seedTrace.point i.succ (hf.trans hcs) hl) q := by
    rw [H.stageMetric_succ_time i]
    exact edist_heq (congrArg H.stage hσs) (H.stageMetric_heq_output i σ hσ) hσheq hyq
  filter_upwards [hev] with n hn t z ht hz hav hvt
  have ht0 : H.time i.castSucc ≤ t := by
    rw [ht]
    exact (D.v_mem n).1.le
  have ht1 : (t : ℝ) < H.time i.succ := by
    rw [ht]
    exact (D.v_mem n).2
  have hmet : HEq (H.stageMetric (H.activeStage t) t)
      ((H.event i).incoming.flow.base.metric (D.v n)) := by
    have h2 : (H.event i).incoming.flow.base.metric (t : ℝ) =
        (H.event i).incoming.flow.base.metric (D.v n) := by rw [ht]
    exact (stageMetric_slab_heq i ht0 ht1).trans (heq_of_eq h2)
  have hot : HEq (seedTrace.point (H.activeStage t) (H.activeStage_mono hav)
      (H.activeStage_mono hvt)) (seedTrace.point i.castSucc hf (hcs.trans hl)) :=
    seedTrace.point_heq (H.activeStage_eq_castSucc_of_mem_slab i t ht0 ht1) _ _ _ _
  rw [edist_heq (congrArg H.stage (H.activeStage_eq_castSucc_of_mem_slab i t ht0 ht1)) hmet hot hz,
    hRHS]
  rw [stageMetric_castSucc_apply] at hn
  exact hn

end ObservedHistory

theorem hcenE_of_noShortcut {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {C1f C2f m : ℝ} {kk : ℕ}
    (hε : 0 < ε) (hε' : ε < 1 / 11)
    (hCs1 : DifferentialGeometry.RicciFlow.LongTime.capCollarCs.{u} ε ≤ C1)
    (hCs2 : DifferentialGeometry.RicciFlow.LongTime.capCollarCs.{u} ε ≤ C2)
    (hrec : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : CutoffParameters) (Rc : GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale) :
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
  have hlate : Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_)
      ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_div_const
        two_pos)
    have hck := hc k
    have has' : (aSeed k : ℝ) ≤ σ k := Subtype.coe_le_coe.mpr (has k)
    have hcl := hclock k
    have h1k := h1 k
    have hT := hTc k
    rw [← hi k]
    nlinarith [mul_le_mul_of_nonneg_left has' hck.le,
      mul_nonneg hck.le (by nlinarith : (0 : ℝ) ≤ (Tn k : ℝ) - 2)]
  obtain ⟨ε₀, hε₀, hseedprot⟩ := exists_seed_not_mem_innerWindow.{u}
  obtain ⟨Rcap, mcap, εcap, -, hεcap, hRcap, hcolev⟩ :=
    DifferentialGeometry.RicciFlow.LongTime.capCollar_of_record.{u} hε hε'
  have hrecEv := hrec ind c hc i hlate (min (min (1 / 2) ε₀) εcap) Rcap (max mcap 2)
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
  have hD : StandardCap.transitionEnd + 10 < pp.modelRadius := hRcap.trans_le hrad
  have hcol := hcolev Rc hcan hacc3 hrad hord1 C1 C2 hCs1 hCs2
  have hseedk : ∀ (b : ((Kh k).event (i k)).RetainedBoundaryIndex)
      (h1' : (Kh k).activeStage (aSeed k) ≤ (i k).succ)
      (h2' : (i k).succ ≤ (Kh k).activeStage (Tn k)),
      (seedTrace k).point (i k).succ h1' h2' ∉ (Rc.static b).window ''
        {x : standardCapWindow pp.modelRadius | ‖x.val‖ ≤ StandardCap.transitionEnd + 10} :=
    fun b h1' h2' => hseedprot Rc hcan hacc2 hord2 hD hscale
      ((Kh k).seed_scalar_succ_le (i k) (haT k) (hsm k) (hclock k) (seedTrace k) (hsT k)
        (has k) (hi k) h1' h2') b
  have hδ : 0 < L k / (4 * Real.sqrt (R k)) := by
    have := Real.sqrt_pos.mpr (hRpos k)
    positivity
  exact (Kh k).hcenE_history (i k) Rc hcan hacc1 hD hcol (haT k) (seedTrace k) (hsT k)
    (has k) (hi k) haσk hseedk (y k) (hsel k) hδ

theorem hrec_of_hrec6 {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hrec6 : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : CutoffParameters) (Rc : GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : CutoffParameters) (Rc : GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder := by
  intro ind c hc Kh i hlate εcap Rcap mcap hεcap
  filter_upwards [hrec6 ind c hc i hlate εcap Rcap mcap hεcap] with k hk
  obtain ⟨pp, Rc, h1, h2, h3, h4, -⟩ := hk
  exact ⟨pp, Rc, h1, h2, h3, h4⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.Surgery

def firstCollarAdditionalCeiling (Γ : ClosedBirthConstants) : ℝ :=
  max (firstStandardAdditionalCeiling.{u} Γ) (capCollarCs.{u} Γ.epsilon)

def secondCollarAdditionalCeiling (Γ : ClosedBirthConstants) : ℝ :=
  max (secondStandardAdditionalCeiling.{u} Γ) (capCollarCs.{u} Γ.epsilon)

theorem capCollarCs_le_max (ε : ℝ) :
    capCollarCs.{u} ε ≤ max (p6CapCs.{u} ε) (capCollarCs.{u} ε) :=
  le_max_right _ _

theorem firstStandardAdditionalCeiling_le_collar (Γ : ClosedBirthConstants) :
    firstStandardAdditionalCeiling.{u} Γ ≤ firstCollarAdditionalCeiling.{u} Γ :=
  le_max_left _ _

theorem secondStandardAdditionalCeiling_le_collar (Γ : ClosedBirthConstants) :
    secondStandardAdditionalCeiling.{u} Γ ≤ secondCollarAdditionalCeiling.{u} Γ :=
  le_max_left _ _

theorem capCollarCs_le (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} firstCollarAdditionalCeiling.{u} Γ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem capCollarCs_le_second_ceiling_at_collar (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondCollarAdditionalCeiling.{u} Γ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem firstClosedTermCeiling_standard_le_collar (Γ : ClosedBirthConstants) :
    firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ≤ firstClosedTermCeiling.{u} firstCollarAdditionalCeiling.{u} Γ :=
  max_le_max le_rfl (firstStandardAdditionalCeiling_le_collar Γ)

theorem secondClosedTermCeiling_standard_le_collar (Γ : ClosedBirthConstants) :
    secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ ≤ secondClosedTermCeiling.{u} secondCollarAdditionalCeiling.{u} Γ :=
  max_le_max le_rfl (secondStandardAdditionalCeiling_le_collar Γ)

end DifferentialGeometry.RicciFlow.LongTime

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FootprintExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedNormalization

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


theorem tendsto_delta_of_accuracyDecay (q : Surgery.Topology.CutoffParameters)
    (h : DifferentialGeometry.RicciFlow.LongTime.AccuracyDecaySupply q.delta) : Tendsto q.delta atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨B, hB⟩ := h.2 ε hε
  refine ⟨max B 0 + 1, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith [le_max_right B 0]
  have hBt : B < t := by linarith [le_max_left B 0]
  rw [Real.dist_eq, sub_zero, abs_of_pos (q.delta_pos t ht0)]
  exact hB t hBt

namespace GeometricCutoffRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {pp : Surgery.Topology.CutoffParameters}

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.record_scaleSep (Rc : Surgery.Topology.GeometricCutoffRecord H i pp) {QA R : ℝ} (hQA : 0 < QA)
    (hceil : R ≤ (pp.neckRadius (H.time i.succ) ^ 2)⁻¹)
    (hδ : pp.delta (H.time i.succ) ≤ 1 / (8646 * (QA + 1))) :
    (∀ j, Rc.delta j ≤ 1 / 2) ∧ ∀ j, QA * R < (1 - 4323 * Rc.delta j) * (Rc.neck j).scale := by
  have ht : 0 ≤ H.time i.succ := H.time_nonneg i.succ
  have hd0 : 0 < pp.delta (H.time i.succ) := pp.delta_pos _ ht
  have hρ0 : 0 < pp.neckRadius (H.time i.succ) := pp.neckRadius_pos _ ht
  have hq0 : 0 < 8646 * (QA + 1) := by positivity
  have hdq : pp.delta (H.time i.succ) * (8646 * (QA + 1)) ≤ 1 := (le_div_iff₀ hq0).mp hδ
  have hd1 : pp.delta (H.time i.succ) ≤ 1 / 8646 := by
    nlinarith [mul_pos hd0 hQA]
  have hd4 : pp.delta (H.time i.succ) ^ 4 ≤ pp.delta (H.time i.succ) :=
    pow_le_of_le_one hd0.le (by linarith) (by norm_num)
  have hQd : QA * pp.delta (H.time i.succ) ^ 4 ≤ 1 / 8646 := by
    nlinarith [mul_le_mul_of_nonneg_left hd4 hQA.le, mul_pos hd0 hQA]
  refine ⟨fun j => (Rc.delta_le j).trans (hd1.trans (by norm_num)), fun j => ?_⟩
  have hδj : Rc.delta j ≤ pp.delta (H.time i.succ) := Rc.delta_le j
  have hn := Rc.nominal_small ⟨j⟩
  have hnpos := Rc.nominal_pos ⟨j⟩
  have hsc := Rc.scale_eq j
  have hρ2 : 0 < pp.neckRadius (H.time i.succ) ^ 2 := pow_pos hρ0 2
  have hd4pos : 0 < pp.delta (H.time i.succ) ^ 4 := pow_pos hd0 4
  have hr2 : Rc.nominalRadius ⟨j⟩ ^ 2 <
      pp.delta (H.time i.succ) ^ 4 * pp.neckRadius (H.time i.succ) ^ 2 :=
    calc Rc.nominalRadius ⟨j⟩ ^ 2
        < (pp.delta (H.time i.succ) ^ 2 * pp.neckRadius (H.time i.succ)) ^ 2 :=
          pow_lt_pow_left₀ hn hnpos.le two_ne_zero
      _ = pp.delta (H.time i.succ) ^ 4 * pp.neckRadius (H.time i.succ) ^ 2 := by ring
  have hS1 : (pp.delta (H.time i.succ) ^ 4 * pp.neckRadius (H.time i.succ) ^ 2)⁻¹ <
      (Rc.neck j).scale := by
    rw [hsc]
    exact inv_strictAnti₀ (pow_pos hnpos 2) hr2
  have hS0 : 0 < (Rc.neck j).scale :=
    lt_trans (inv_pos.mpr (mul_pos hd4pos hρ2)) hS1
  have hRS : R < pp.delta (H.time i.succ) ^ 4 * (Rc.neck j).scale :=
    calc R ≤ (pp.neckRadius (H.time i.succ) ^ 2)⁻¹ := hceil
      _ = pp.delta (H.time i.succ) ^ 4 *
          (pp.delta (H.time i.succ) ^ 4 * pp.neckRadius (H.time i.succ) ^ 2)⁻¹ := by
        rw [mul_inv, mul_inv_cancel_left₀ hd4pos.ne']
      _ < pp.delta (H.time i.succ) ^ 4 * (Rc.neck j).scale :=
        mul_lt_mul_of_pos_left hS1 hd4pos
  have hδ' : Rc.delta j ≤ 1 / 8646 := hδj.trans hd1
  calc QA * R < QA * (pp.delta (H.time i.succ) ^ 4 * (Rc.neck j).scale) :=
        mul_lt_mul_of_pos_left hRS hQA
    _ = (QA * pp.delta (H.time i.succ) ^ 4) * (Rc.neck j).scale := by ring
    _ ≤ (1 / 8646) * (Rc.neck j).scale := mul_le_mul_of_nonneg_right hQd hS0.le
    _ ≤ (1 - 4323 * Rc.delta j) * (Rc.neck j).scale :=
        mul_le_mul_of_nonneg_right (by linarith) hS0.le

end GeometricCutoffRecord

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.ceiling_of_not_good (H : EventData.ObservedHistory.{u}) {nr : ℝ → ℝ} {ε C1 C2 : ℝ}
    {Ctime : ℝ≥0}
    (hcan : ∀ (v : Icc (0 : ℝ) H.horizon) (z : (H.stageAt v).Carrier),
      (nr v ^ 2)⁻¹ < metricScalarAt (H.stageMetric (H.activeStage v) v) z →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ε C1 C2 z,
        W.capTubeHasNeckChart ε)
    (hder : ∀ (v : Icc (0 : ℝ) H.horizon) (z : (H.stageAt v).Carrier),
      H.time (H.activeStage v) < (v : ℝ) → (v : ℝ) < H.horizon →
      (nr v ^ 2)⁻¹ < metricScalarAt (H.stageMetric (H.activeStage v) v) z →
      |derivWithin (fun t => metricScalarAt (H.stageMetric (H.activeStage v) t) z)
        (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt (H.stageMetric (H.activeStage v) v) z ^ 2)
    {σ : Icc (0 : ℝ) H.horizon} {y : (H.stageAt σ).Carrier}
    (hsel : ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y) :
    metricScalarAt (H.stageMetric (H.activeStage σ) σ) y ≤ (nr σ ^ 2)⁻¹ := by
  by_contra hlt
  exact hsel ⟨hcan σ y (lt_of_not_ge hlt), fun h1 h2 => hder σ y h1 h2 (lt_of_not_ge hlt)⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.late_records_of_supply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (h : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q) :
    ∃ T : ℝ, ∀ n : ℕ, ∃ p : Surgery.Topology.CutoffParameters,
      p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧
      Nonempty (∀ i : Fin (F.tower.history n).eventCount,
        T ≤ (F.tower.history n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p) := by
  obtain ⟨T, hT⟩ := h 0 1 0 one_pos
  refine ⟨T, fun n => ?_⟩
  obtain ⟨p, hd, hn, -, -, -, -, -, records, -⟩ := hT n
  exact ⟨p, hd, hn, ⟨records⟩⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hrec_of_lateRecords {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (hrecO : ∃ T : ℝ, ∀ n : ℕ, ∃ p : Surgery.Topology.CutoffParameters,
      p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧
      Nonempty (∀ i : Fin (F.tower.history n).eventCount,
        T ≤ (F.tower.history n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p)) :
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, 1 ≤ (Kh k).time (i k).succ) →
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, ∃ pp : Surgery.Topology.CutoffParameters,
          pp.delta = (q.rescale (c k) (hc k)).delta ∧
          pp.neckRadius = (q.rescale (c k) (hc k)).neckRadius ∧
          Nonempty (Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp) := by
  obtain ⟨T, hT⟩ := hrecO
  intro ind c hc Kh i hone hlate
  filter_upwards [hlate.eventually_ge_atTop T] with k hk
  obtain ⟨p, hpd, hpn, ⟨records⟩⟩ := hT (ind k)
  refine ⟨p.rescale (c k) (hc k), ?_, ?_, ⟨?_⟩⟩
  · funext t
    change p.delta (c k * t) = q.delta (c k * t)
    rw [hpd]
  · funext t
    change p.neckRadius (c k * t) / Real.sqrt (c k) = q.neckRadius (c k * t) / Real.sqrt (c k)
    rw [hpn]
  · refine (F.tower.history (ind k)).recordsKRescale (hc k) records (i k)
      (max_le (hone k) ?_)
    rw [div_le_iff₀ (hc k), mul_comm]
    exact hk

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hscaleSep_of_ceiling {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {q : Surgery.Topology.CutoffParameters}
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hrec : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, 1 ≤ (Kh k).time (i k).succ) →
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, ∃ pp : Surgery.Topology.CutoffParameters,
          pp.delta = (q.rescale (c k) (hc k)).delta ∧
          pp.neckRadius = (q.rescale (c k) (hc k)).neckRadius ∧
          Nonempty (Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp))
    (hceil :
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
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
        ∀ k, R k ≤ (((q.rescale (c k) (hc k)).neckRadius (σ k)) ^ 2)⁻¹) :
      ∀ QA : ℝ, 0 < QA →
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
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
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ j, Rc.delta j ≤ 1 / 2) ∧
          ∀ j, QA * R k < (1 - 4323 * Rc.delta j) * (Rc.neck j).scale := by
  intro QA hQA ind c hc Kh Tn pT hTc aSeed haT hclock h1 hsm seedTrace σ y R hsT has L hRdef hRpos
    hRr hL hsel hgood hwin hwin' hroom hradii i hi
  have hcs : ∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ := fun k => by
    rw [← hi k]
    have hclk := hclock k
    have hTck := hTc k
    have hask : (aSeed k : ℝ) ≤ σ k := Subtype.coe_le_coe.mpr (has k)
    have h1k := h1 k
    have hck := hc k
    have hT2 : (Tn k : ℝ) ≤ 2 * (σ k : ℝ) := by
      rw [one_pow] at hclk
      linarith
    have := mul_le_mul_of_nonneg_left hT2 hck.le
    linarith
  have hT : Tendsto (fun k : ℕ => c k * (Kh k).time (i k).succ) atTop atTop :=
    tendsto_atTop_mono hcs
      ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
  have hδpos : (0 : ℝ) < 1 / (8646 * (QA + 1)) := by positivity
  have hδev : ∀ᶠ k in atTop, q.delta (c k * (Kh k).time (i k).succ) ≤ 1 / (8646 * (QA + 1)) :=
    hT.eventually (hδq.eventually (ge_mem_nhds hδpos))
  have hone : ∀ k, 1 ≤ (Kh k).time (i k).succ := fun k => by
    rw [← hi k]
    exact (h1 k).trans (Subtype.coe_le_coe.mpr (has k))
  filter_upwards [hrec ind c hc i hone hT, hδev] with k hk hδk
  obtain ⟨pp, hpd, hpn, ⟨Rc⟩⟩ := hk
  refine ⟨pp, Rc, ?_⟩
  have hRk : R k ≤ (pp.neckRadius ((Kh k).time (i k).succ) ^ 2)⁻¹ := by
    rw [hpn, ← hi k]
    exact hceil ind c hc Tn pT hTc aSeed haT hclock h1 hsm seedTrace σ y R hsT has L hRdef hRpos
      hRr hL hsel hgood hwin hwin' hroom hradii i hi k
  have hδk' : pp.delta ((Kh k).time (i k).succ) ≤ 1 / (8646 * (QA + 1)) := by
    rw [hpd]
    exact hδk
  exact Rc.record_scaleSep hQA hRk hδk'

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hscaleSep_of_records {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {q : Surgery.Topology.CutoffParameters}
    (hcan : DifferentialGeometry.RicciFlow.LongTime.HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hrec : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, 1 ≤ (Kh k).time (i k).succ) →
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, ∃ pp : Surgery.Topology.CutoffParameters,
          pp.delta = (q.rescale (c k) (hc k)).delta ∧
          pp.neckRadius = (q.rescale (c k) (hc k)).neckRadius ∧
          Nonempty (Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp)) :
      ∀ QA : ℝ, 0 < QA →
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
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
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ j, Rc.delta j ≤ 1 / 2) ∧
          ∀ j, QA * R k < (1 - 4323 * Rc.delta j) * (Rc.neck j).scale :=
  EventData.ObservedHistory.hscaleSep_of_ceiling hδq hrec (by
    intro ind c hc Kh Tn pT hTc aSeed haT hclock h1 hsm seedTrace σ y R hsT has L hRdef hRpos
      hRr hL hsel hgood hwin hwin' hroom hradii i hi k
    have h := (Kh k).ceiling_of_not_good
      (nr := (q.rescale (c k) (hc k)).neckRadius)
      ((F.tower.history (ind k)).canonical_rescale (hc k) (hcan (ind k)))
      ((F.tower.history (ind k)).derivative_rescale (hc k)
        (fun v z hlo hhi hR =>
          DifferentialGeometry.RicciFlow.LongTime.stageDerivative_of_timeDerivativeSupply hder (ind k) v z hlo hhi hR))
      (hsel k)
    rw [hRdef k]
    exact h)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventually_exists_cutoffRecord_with_neck_scale_separation_of_local_records {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {C1f C2f m : ℝ} {kk : ℕ}
    {q : Surgery.Topology.CutoffParameters}
    (hε0 : 0 < ε) (hε : ε < 1 / 11) (hC1f : 1 ≤ C1f) (hC2f : 1 ≤ C2f) (hm0 : 0 < m)
    (hm1 : m ≤ 1 / 2) (hkk : max 2 ⌈ε⁻¹⌉₊ ≤ kk)
    (hlocBCD :
      ∀ A : ℝ, 0 < A → ∃ QA : ℝ, 0 < QA ∧
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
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
          ∀ hcross : ((Kh k).event (i k)).RegularCrossing p' q,
          ∀ z ∈ riemannianBallOf ((Kh k).event (i k)).terminal.metric
              ⟨p', hcross.mem_terminalRegularRegion ((Kh k).event (i k))⟩ (A / Real.sqrt (R k)),
            metricScalarAt ((Kh k).event (i k)).terminal.metric z ≤ QA * R k)
    (hcan : DifferentialGeometry.RicciFlow.LongTime.HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hS1 : DifferentialGeometry.RicciFlow.LongTime.AccuracyDecaySupply q.delta)
    (hS14 : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q) :
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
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
          Nonempty (((Kh k).event (i k)).BufferedFootprintData p' q ε C1f C2f m kk) :=
  EventData.ObservedHistory.eventually_nonempty_bufferedFootprintData_of_terminal_scalar_bound hε0 hε hC1f hC2f hm0 hm1 hkk
    (EventData.ObservedHistory.terminal_scalar_bound_of_local_scalar_bound_and_scale_separation hlocBCD (EventData.ObservedHistory.hscaleSep_of_records hcan hder
      (tendsto_delta_of_accuracyDecay q hS1)
      (EventData.ObservedHistory.hrec_of_lateRecords (EventData.ObservedHistory.late_records_of_supply hS14))))

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime

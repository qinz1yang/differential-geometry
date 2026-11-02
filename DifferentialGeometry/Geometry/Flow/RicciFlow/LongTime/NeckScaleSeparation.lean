import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutTubeObstruction
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParameterCompatibilitySeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling firstStandardAdditionalCeiling secondStandardAdditionalCeiling p6Ctime)

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {pp : CutoffParameters}

theorem neck_scale_pos (Rc : GeometricCutoffRecord H i pp)
    (j : (H.event i).transition.trace.tubes.Index) : 0 < (Rc.neck j).scale := by
  rw [Rc.scale_eq]
  exact inv_pos.mpr (pow_pos (Rc.nominal_pos _) 2)

theorem static_scale_le_tube (Rc : GeometricCutoffRecord H i pp)
    (hrec : pp.recenterConstant * pp.delta (H.time i.succ) ≤ 1 / 2)
    (b : (H.event i).RetainedBoundaryIndex) :
    (Rc.static b).neck.scale ≤ 3 / 2 * (Rc.neck b.1.1).scale := by
  have hC : 0 ≤ pp.recenterConstant := by linarith [pp.recenterConstant_ge_four]
  have hpos := Rc.neck_scale_pos b.1.1
  have h1 : pp.recenterConstant * Rc.delta b.1.1 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Rc.delta_le b.1.1) hC).trans hrec
  have h2 := (abs_le.mp ((Rc.recenter_scale_comparison b).trans h1)).2
  have h3 : (Rc.static b).neck.scale / (Rc.neck b.1.1).scale ≤ 3 / 2 := by linarith
  rw [div_le_iff₀ hpos] at h3
  exact h3

theorem tube_scaleSep_of_static (Rc : GeometricCutoffRecord H i pp) {QA R : ℝ}
    (hrec : pp.recenterConstant * pp.delta (H.time i.succ) ≤ 1 / 2)
    (hsmall : 4323 * pp.delta (H.time i.succ) ≤ 1 / 2)
    (hsep : ∀ b, 3 * QA * R < (Rc.static b).neck.scale) :
    (∀ j, Rc.delta j ≤ 1 / 2) ∧ ∀ j, QA * R < (1 - 4323 * Rc.delta j) * (Rc.neck j).scale := by
  have hd0 : 0 < pp.delta (H.time i.succ) := pp.delta_pos _ (H.time_nonneg i.succ)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := Rc.delta_le j
    linarith
  · obtain ⟨s, hs⟩ := Rc.exists_retainedSide j
    have hle : (Rc.static ⟨(j, s), hs⟩).neck.scale ≤ 3 / 2 * (Rc.neck j).scale :=
      Rc.static_scale_le_tube hrec ⟨(j, s), hs⟩
    have hsp := hsep ⟨(j, s), hs⟩
    have hpos := Rc.neck_scale_pos j
    have hdj := Rc.delta_le j
    have hfac : 1 / 2 ≤ 1 - 4323 * Rc.delta j := by linarith
    have hm : 1 / 2 * (Rc.neck j).scale ≤ (1 - 4323 * Rc.delta j) * (Rc.neck j).scale :=
      mul_le_mul_of_nonneg_right hfac hpos.le
    linarith

end GeometricCutoffRecord

theorem small_of_sq_le {d : ℝ} (hd0 : 0 ≤ d) (h : 8 * (8646 ^ 2 / 8) * d ^ 2 ≤ 1) :
    4323 * d ≤ 1 / 2 := by
  nlinarith

theorem small_of_le_eta {C Qb d : ℝ} (hC : 0 ≤ C) (hQb : 0 ≤ Qb) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hd : d ≤ 1 / (2 * (C + 8 * Qb + 1))) : C * d ≤ 1 / 2 ∧ 8 * Qb * d ^ 2 ≤ 1 := by
  have hpos : 0 < 2 * (C + 8 * Qb + 1) := by positivity
  have h := (le_div_iff₀ hpos).mp hd
  have hd2 : d ^ 2 ≤ d := by nlinarith
  have hq : Qb * d ^ 2 ≤ Qb * d := mul_le_mul_of_nonneg_left hd2 hQb
  have hqd : 0 ≤ Qb * d := mul_nonneg hQb hd0
  constructor <;> nlinarith

theorem hscaleSep_of_hsepX {Hs : ℕ → ObservedHistory.{u}} {pX : ℕ → CutoffParameters}
    {T₀X a R : ℕ → ℝ}
    (recordsX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      GeometricCutoffRecord (Hs n) e (pX n))
    (hsepX : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ (e : Fin (Hs n).eventCount)
      (he : T₀X n ≤ (Hs n).time e.succ) b, a n < (Hs n).time e.succ →
        M * R n < ((recordsX n e he).static b).neck.scale)
    (hδ : ∀ Qb : ℝ, 0 ≤ Qb → ∀ᶠ n in atTop, ∀ e : Fin (Hs n).eventCount,
      T₀X n ≤ (Hs n).time e.succ → a n < (Hs n).time e.succ →
      (pX n).recenterConstant * (pX n).delta ((Hs n).time e.succ) ≤ 1 / 2 ∧
        8 * Qb * (pX n).delta ((Hs n).time e.succ) ^ 2 ≤ 1)
    (i : ∀ n, Fin (Hs n).eventCount)
    (hT₀ : ∀ᶠ n in atTop, T₀X n ≤ (Hs n).time (i n).succ)
    (hwin : ∀ᶠ n in atTop, a n < (Hs n).time (i n).succ) :
    ∀ QA : ℝ, 0 < QA → ∀ᶠ n in atTop, ∃ (pp : CutoffParameters)
      (Rc : GeometricCutoffRecord (Hs n) (i n) pp),
      (∀ j, Rc.delta j ≤ 1 / 2) ∧ ∀ j, QA * R n < (1 - 4323 * Rc.delta j) * (Rc.neck j).scale := by
  intro QA _
  filter_upwards [hsepX (3 * QA), hδ (8646 ^ 2 / 8) (by positivity), hT₀, hwin] with n hs hd hT hw
  refine ⟨pX n, recordsX n (i n) hT, ?_⟩
  have hdn := hd (i n) hT hw
  have hd0 : 0 ≤ (pX n).delta ((Hs n).time (i n).succ) :=
    ((pX n).delta_pos _ ((Hs n).time_nonneg (i n).succ)).le
  exact (recordsX n (i n) hT).tube_scaleSep_of_static hdn.1 (small_of_sq_le hd0 hdn.2)
    (fun b => hs (i n) hT b hw)

theorem hscaleSep_ev_of_paramCompat_witness {Hs : ℕ → ObservedHistory.{u}}
    {p q : ℕ → CutoffParameters} {θ : ℝ} (hθ : 0 ≤ θ) {T₀X a Tn R : ℕ → ℝ}
    (recordsX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      GeometricCutoffRecord (Hs n) e (p n))
    (hpq : ∀ n, (p n).delta = (q n).delta ∧ (p n).neckRadius = (q n).neckRadius)
    (hpc : ∀ n, SurgeryParamCompat (q n) θ) (hTn0 : ∀ n, 0 ≤ Tn n)
    (hwin : ∀ n, Tn n ≤ θ * a n) (hTn : ∀ n, R n ≤ ((p n).neckRadius (Tn n) ^ 2)⁻¹)
    (hδ : ∀ Qb : ℝ, 0 ≤ Qb → ∀ᶠ n in atTop, ∀ e : Fin (Hs n).eventCount,
      T₀X n ≤ (Hs n).time e.succ → a n < (Hs n).time e.succ →
      (p n).recenterConstant * (p n).delta ((Hs n).time e.succ) ≤ 1 / 2 ∧
        8 * Qb * (p n).delta ((Hs n).time e.succ) ^ 2 ≤ 1)
    (hRlim : Tendsto R atTop atTop) (i : ∀ n, Fin (Hs n).eventCount)
    (hT₀ : ∀ᶠ n in atTop, T₀X n ≤ (Hs n).time (i n).succ)
    (hwinI : ∀ᶠ n in atTop, a n < (Hs n).time (i n).succ) :
    ∀ QA : ℝ, 0 < QA → ∀ᶠ n in atTop, ∃ (pp : CutoffParameters)
      (Rc : GeometricCutoffRecord (Hs n) (i n) pp),
      (∀ j, Rc.delta j ≤ 1 / 2) ∧ ∀ j, QA * R n < (1 - 4323 * Rc.delta j) * (Rc.neck j).scale :=
  hscaleSep_of_hsepX recordsX
    (hsepX_of_paramCompat_witness hθ recordsX hpq hpc hTn0 hwin hTn hδ hRlim) hδ i hT₀ hwinI

theorem tnRow_of_sigmaCeil {q : CutoffParameters} {θ : ℝ} (hpc : SurgeryParamCompat q θ)
    {σ Tn R : ℝ} (hσ0 : 0 ≤ σ) (hsT : σ ≤ Tn) (hceil : R ≤ (q.neckRadius σ ^ 2)⁻¹) :
    R ≤ (q.neckRadius Tn ^ 2)⁻¹ := by
  have hT0 : 0 ≤ Tn := hσ0.trans hsT
  have hle : q.neckRadius Tn ≤ q.neckRadius σ := hpc.1 (mem_Ici.mpr hσ0) (mem_Ici.mpr hT0) hsT
  have hpos := q.neckRadius_pos Tn hT0
  exact hceil.trans (inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hle 2))

theorem hscaleSep_body_of_paramCompat {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {q : CutoffParameters}
    (hS14 : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hpc : SurgeryParamCompat q 2)
    (hTn :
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
        ∀ k, R k ≤ (((q.rescale (c k) (hc k)).neckRadius (Tn k)) ^ 2)⁻¹) :
      ∀ QA : ℝ, 0 < QA →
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
        ∀ᶠ k in atTop, ∃ (pp : CutoffParameters) (Rc : GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ j, Rc.delta j ≤ 1 / 2) ∧
          ∀ j, QA * R k < (1 - 4323 * Rc.delta j) * (Rc.neck j).scale := by
  intro QA hQA ind c hc Kh Tn pT hTc aSeed haT hclock h1 hsm seedTrace σ y R hsT has L hRdef hRpos
    hRr hL hsel hgood hwin hwin' hroom hradii i hi
  have hTnK := hTn ind c hc Tn pT hTc aSeed haT hclock h1 hsm seedTrace σ y R hsT has L hRdef hRpos
    hRr hL hsel hgood hwin hwin' hroom hradii i hi
  obtain ⟨T, hT⟩ := hS14 0 1 0 one_pos
  choose p hpd hpn hpf hpr hD hζ hm records hlink using hT
  have hpq : ∀ k,
      ((p (ind k)).rescale (c k) (hc k)).delta = (q.rescale (c k) (hc k)).delta ∧
      ((p (ind k)).rescale (c k) (hc k)).neckRadius =
        (q.rescale (c k) (hc k)).neckRadius := fun k => by
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · change (p (ind k)).delta (c k * t) = q.delta (c k * t)
      rw [hpd]
    · change (p (ind k)).neckRadius (c k * t) / Real.sqrt (c k) =
        q.neckRadius (c k * t) / Real.sqrt (c k)
      rw [hpn]
  have hwinK : ∀ k, (Tn k : ℝ) ≤ 2 * (aSeed k : ℝ) := fun k =>
    window_le_two_mul (hclock k) (h1 k) le_rfl
  have hca : ∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (aSeed k : ℝ) := fun k => by
    have hm2 := mul_le_mul_of_nonneg_left (hwinK k) (hc k).le
    have hTck := hTc k
    linarith
  have hcaT : Tendsto (fun k => c k * (aSeed k : ℝ)) atTop atTop :=
    tendsto_atTop_mono hca
      ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
  have hδK : ∀ Qb : ℝ, 0 ≤ Qb → ∀ᶠ k in atTop, ∀ e : Fin (Kh k).eventCount,
      max 1 (T / c k) ≤ (Kh k).time e.succ → (aSeed k : ℝ) < (Kh k).time e.succ →
      ((p (ind k)).rescale (c k) (hc k)).recenterConstant *
          ((p (ind k)).rescale (c k) (hc k)).delta ((Kh k).time e.succ) ≤ 1 / 2 ∧
        8 * Qb * ((p (ind k)).rescale (c k) (hc k)).delta ((Kh k).time e.succ) ^ 2 ≤ 1 := by
    intro Qb hQb
    have hC : 0 ≤ q.recenterConstant := by linarith [q.recenterConstant_ge_four]
    have hη : (0 : ℝ) < 1 / (2 * (q.recenterConstant + 8 * Qb + 1)) := by positivity
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hδq.eventually (ge_mem_nhds hη))
    filter_upwards [hcaT.eventually_ge_atTop B] with k hk e _ hae
    have hτ0 : 0 ≤ (Kh k).time e.succ := (Kh k).time_nonneg e.succ
    have hcτ : B ≤ c k * (Kh k).time e.succ :=
      hk.trans (mul_le_mul_of_nonneg_left hae.le (hc k).le)
    have hct0 : 0 ≤ c k * (Kh k).time e.succ := mul_nonneg (hc k).le hτ0
    change (p (ind k)).recenterConstant * (p (ind k)).delta (c k * (Kh k).time e.succ) ≤ 1 / 2 ∧
      8 * Qb * (p (ind k)).delta (c k * (Kh k).time e.succ) ^ 2 ≤ 1
    rw [hpr, hpd]
    exact small_of_le_eta hC hQb (q.delta_pos _ hct0).le (q.delta_lt_one _ hct0).le
      (hB _ hcτ)
  have hcs : Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) hcaT
    rw [← hi k]
    exact mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr (has k)) (hc k).le
  have hT₀ : ∀ᶠ k in atTop, max 1 (T / c k) ≤ (Kh k).time (i k).succ := by
    filter_upwards [hcs.eventually_ge_atTop T] with k hk
    refine max_le ?_ ?_
    · rw [← hi k]
      exact (h1 k).trans (Subtype.coe_le_coe.mpr (has k))
    · rw [div_le_iff₀ (hc k), mul_comm]
      exact hk
  have hwinI : ∀ᶠ k in atTop, (aSeed k : ℝ) < (Kh k).time (i k).succ := by
    filter_upwards [hwin 1 one_pos] with k hk
    rw [← hi k]
    have : 0 < 1 / R k := one_div_pos.mpr (hRpos k)
    linarith
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_mono hRr (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hTnK' : ∀ k, R k ≤ (((p (ind k)).rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹ :=
    fun k => by
      rw [(hpq k).2]
      exact hTnK k
  exact hscaleSep_ev_of_paramCompat_witness (Hs := Kh)
    (q := fun k => q.rescale (c k) (hc k)) (θ := 2) (by norm_num)
    (T₀X := fun k => max 1 (T / c k)) (a := fun k => (aSeed k : ℝ)) (Tn := fun k => (Tn k : ℝ))
    (fun k e he => (F.tower.history (ind k)).recordsKRescale (hc k) (records (ind k)) e he)
    hpq (fun k => paramCompat_rescale hpc (c k) (hc k)) (fun k => (Tn k).2.1) hwinK hTnK'
    hδK hRlim i hT₀ hwinI QA hQA

theorem hscaleSep_slot_of_paramCompat {P : OrientedThreeStage.{u}} {g : P.Metric}
    (εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ)
    (hS14 :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q)
    (hδq :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      Tendsto q.delta atTop (𝓝 0))
    (hpc :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      SurgeryParamCompat q 2)
    (hTn :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {ε C1 C2 : ℝ} {Ctime : ℝ≥0}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.firstStandardAdditionalCeiling.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.secondStandardAdditionalCeiling.{u} Γ →
      Ctime = LongTime.p6Ctime.{u} Γ →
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
        ∀ k, R k ≤ (((q.rescale (c k) (hc k)).neckRadius (Tn k)) ^ 2)⁻¹) :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {ε C1 C2 : ℝ} {Ctime : ℝ≥0}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.firstStandardAdditionalCeiling.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.secondStandardAdditionalCeiling.{u} Γ →
      Ctime = LongTime.p6Ctime.{u} Γ →
      ∀ QA : ℝ, 0 < QA →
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
        ∀ᶠ k in atTop, ∃ (pp : CutoffParameters) (Rc : GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ j, Rc.delta j ≤ 1 / 2) ∧
          ∀ j, QA * R k < (1 - 4323 * Rc.delta j) * (Rc.neck j).scale := by
  intro pB Γ Γf hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord ε C1 C2 Ctime
    hε hC1 hC2 hCt
  exact hscaleSep_body_of_paramCompat
    (hS14 hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hδq hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hpc hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hTn hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord hε hC1 hC2 hCt)

end DifferentialGeometry.RicciFlow.Surgery.Topology

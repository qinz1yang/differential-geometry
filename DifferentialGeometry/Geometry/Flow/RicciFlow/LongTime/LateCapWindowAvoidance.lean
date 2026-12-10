module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BadTransitionPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstExitStayEstimate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScaleSeparationFromRecords
public import DifferentialGeometry.Analysis.Asymptotics.CoerciveProducts
public import DifferentialGeometry.Analysis.Estimates.ScaleArithmetic

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling firstStandardAdditionalCeiling secondStandardAdditionalCeiling p6Ctime p6BadC htransMBad)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_eps {A B a ρ : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hρ : 0 < ρ) :
    ∃ x : ℝ, 0 < x ∧ 2 * x ^ 2 ≤ A ∧ 4 * x ^ 2 ≤ B ∧ 2 * x ^ 2 * ρ ^ 2 ≤ a := by
  set e := min (A / 2) (min (B / 4) (a / (2 * ρ ^ 2))) with he
  have hepos : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hx1 := min_le_left 1 e
  have hx2 := min_le_right 1 e
  have hxpos : 0 < min 1 e := lt_min one_pos hepos
  have hsq : min 1 e ^ 2 ≤ e := by nlinarith
  have h1 : e ≤ A / 2 := min_le_left _ _
  have h2 : e ≤ B / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : e ≤ a / (2 * ρ ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min 1 e, hxpos, by linarith, by linarith, ?_⟩
  have h4 : min 1 e ^ 2 ≤ a / (2 * ρ ^ 2) := hsq.trans h3
  rw [le_div_iff₀ (by positivity)] at h4
  linarith

theorem tendsto_late {c Tn aS σ : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hTc : ∀ k : ℕ, (k : ℝ) + 1 ≤ c k * Tn k) (hclock : ∀ k, aS k = Tn k - 1 ^ (2 : ℕ))
    (h1 : ∀ k, 1 ≤ aS k) (has : ∀ k, aS k ≤ σ k) :
    Tendsto (fun k => c k * σ k) atTop atTop := by
  refine DifferentialGeometry.Analysis.tendsto_mul_atTop_of_nat_succ_le_mul hc ?_ hTc ?_
  · intro k
    have h := hclock k
    norm_num at h
    linarith [h1 k]
  · intro k
    have h := hclock k
    norm_num at h
    linarith [has k]

theorem thr_le {c σ T₁ BR : ℝ} (hc : 0 < c) (hσ1 : 1 ≤ σ) (hk2 : 2 * T₁ ≤ c * σ)
    (hkB : BR ≤ 1 / 2) : T₁ / c ≤ σ - BR := by
  rw [div_le_iff₀ hc]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ σ / 2 - BR by linarith) hc.le]

theorem age_le {c S nom t τ : ℝ} (hc : 0 < c) (hS : 0 < S) (hn : 0 < nom)
    (hw : t - τ / c ≤ 1 / 2 * (c * S)⁻¹) (hSlo : (2 * nom ^ 2)⁻¹ ≤ S) : c * t - τ ≤ nom ^ 2 := by
  have hB1 : 1 ≤ 2 * nom ^ 2 * S := by
    have h := mul_le_mul_of_nonneg_left hSlo (by positivity : (0 : ℝ) ≤ 2 * nom ^ 2)
    rwa [mul_inv_cancel₀ (by positivity)] at h
  have h := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ 2 * (c * S))
  have e1 : 2 * (c * S) * (t - τ / c) = (c * t - τ) * (2 * S) := by
    field_simp
  have e2 : 2 * (c * S) * (1 / 2 * (c * S)⁻¹) = 1 := by
    field_simp
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 * S)
  nlinarith

private theorem false_of_le_mul_lt_two_mul_le {cc c S X R Q ε : ℝ} (hc : 0 < c) (hS : 0 < S) (hcws : cc * (c * S) ≤ X)
    (hX : X < 2 * R) (hR : R ≤ c * Q) (hQS : Q ≤ 2 * ε ^ 2 * S) (hεcc : 4 * ε ^ 2 ≤ cc) :
    False := by
  have h1 := mul_le_mul_of_nonneg_right hεcc hS.le
  have h2 : 2 * Q ≤ cc * S := by linarith only [h1, hQS]
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  linarith only [h3, hcws, hX, hR]

theorem birthA {Q ρ ρ₀ ε S a : ℝ} (hQ : 0 < Q) (hρ : 0 < ρ) (hS : 0 < S)
    (hQρ : Q * ρ ^ 2 = 1) (hρρ : ρ ≤ ρ₀) (hQS : Q ≤ 2 * ε ^ 2 * S) (hεa : 2 * ε ^ 2 * ρ₀ ^ 2 ≤ a) :
    1 ≤ a * S := by
  have h3 := mul_le_mul_of_nonneg_right hεa hS.le
  have h4 : ρ ^ 2 ≤ ρ₀ ^ 2 := pow_le_pow_left₀ hρ.le hρρ 2
  have h5 := mul_le_mul_of_nonneg_left h4 hQ.le
  have h6 := mul_le_mul_of_nonneg_right hQS (sq_nonneg ρ₀)
  linarith only [h3, h5, h6, hQρ]

theorem false_of_not_cap_window_point {H₀ : Surgery.Topology.RetainedCoreHistory.{u}} {c : ℝ} (hc : 0 < c)
    {C : ℝ≥0} {cc Cbirth Dd Rw ζw δw a₀ εr : ℝ} {m₀ : ℕ}
    (hLL3 : ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) {p : Surgery.Topology.CutoffParameters} {T₀ : ℝ}
      (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
        Surgery.Topology.GeometricCutoffRecord H.toHistory i p),
      (∀ i hi b, ((records i hi).static b).hasCanonicalWindow) →
      Rw ≤ p.modelRadius → m₀ ≤ p.modelOrder → p.modelAccuracy ≤ ζw →
    ∀ {pF : Surgery.Topology.CutoffParameters}, (∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i pF) →
    ∀ δbound : ℝ, (∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
        pF.delta (H.time i.succ) ≤ δbound) →
      δbound ≤ δw →
    ∀ (qcan a₀ θcap : ℝ), 0 < qcan → θcap ≤ 1 / 2 →
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hj : T₀ ≤ H.time j.succ) (hl : j.succ ≤ k)
      (y : (H.stage k).Carrier)
      (A : Surgery.Topology.BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j hj).static b).window x →
      t - H.time j.succ ≤ θcap * (((records j hj).static b).neck.scale)⁻¹ →
      ‖x.val‖ < Dd + 1 →
      qcan ≤ Cbirth * ((records j hj).static b).neck.scale →
      1 ≤ a₀ * ((records j hj).static b).neck.scale →
    cc * ((records j hj).static b).neck.scale ≤
      (1 - ((records j hj).static b).neck.scale * (t - H.time j.succ)) * Gk.flow.scalar t y)
    (hcc : 0 < cc) (hεCb : 2 * εr ^ 2 ≤ Cbirth) (hεcc : 4 * εr ^ 2 ≤ cc)
    {q₀ p : Surgery.Topology.CutoffParameters} {Tthr T₁ : ℝ}
    (hεa : 2 * εr ^ 2 * q₀.neckRadius 0 ^ 2 ≤ a₀)
    (records : ∀ i : Fin H₀.eventCount, Tthr ≤ H₀.time i.succ →
      Surgery.Topology.GeometricCutoffRecord H₀.toHistory i p)
    (records₀ : ∀ i : Fin H₀.eventCount, Surgery.Topology.GeometricCutoffRecord H₀.toHistory i q₀)
    (hpδ : p.delta = q₀.delta) (hpρ : p.neckRadius = q₀.neckRadius)
    (hprc : p.recenterConstant = q₀.recenterConstant)
    (hlink : ∀ i hi b, DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow ((records i hi).static b))
    (hnomid : ∀ i hi, (records i hi).nominalRadius = (records₀ i).nominalRadius)
    (hRw : Rw ≤ p.modelRadius) (hm₀ : m₀ ≤ p.modelOrder) (hζw : p.modelAccuracy ≤ ζw)
    (hT₁a : Tthr ≤ T₁)
    (hTδ : ∀ s, T₁ ≤ s → q₀.delta s ≤ min δw (1 / (2 * q₀.recenterConstant)))
    (hρanti : AntitoneOn q₀.neckRadius (Ici 0))
    (hTD1 : ∀ (j : Fin H₀.eventCount) (y : (H₀.stage j.castSucc).Carrier) (t : ℝ),
      t ∈ Ioo (H₀.time j.castSucc) (H₀.time j.succ) →
      (q₀.neckRadius t ^ 2)⁻¹ < (H₀.toHistory.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => (H₀.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * (H₀.toHistory.event j).incoming.flow.scalar t y ^ 2)
    (hHI : ∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H₀.initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt (H₀.initialMetric 0) x)
    {j₀ : Fin H₀.eventCount} {σ R : ℝ}
    (hσ : σ = (H₀.rescale c hc).time j₀.succ)
    (hk4 : 4 * q₀.neckRadius 0 ^ 2 ≤ c * σ)
    (hrc : ∀ i : Fin H₀.eventCount, H₀.time i.succ ∈ Icc (c * σ / 2) (c * σ) →
      ∀ h, (records₀ i).nominalRadius h ≤ εr * q₀.neckRadius (c * σ))
    (hR2 : R ≤ c * (q₀.neckRadius (c * σ) ^ 2)⁻¹)
    {p' : (H₀.stage j₀.castSucc).Carrier} {t : ℝ}
    (ht2 : ((H₀.rescale c hc).toHistory.event j₀).incoming.flow.scalar t p' < 2 * R)
    (htI : t ∈ Ioo (max ((H₀.rescale c hc).time j₀.castSucc) (3 / 4 * σ))
      ((H₀.rescale c hc).time j₀.succ))
    (i' : Fin H₀.eventCount) (hT : T₁ / c ≤ (H₀.rescale c hc).time i'.succ)
    (hl : i'.succ ≤ j₀.castSucc)
    (Btr : Surgery.Topology.BackwardPointTrace (H₀.rescale c hc).toHistory i'.succ j₀.castSucc hl p')
    (b : ((H₀.rescale c hc).toHistory.event i').RetainedBoundaryIndex)
    (w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius)
    (hw1 : Btr.point i'.succ le_rfl hl =
      (((records i' (hT₁a.trans ((div_le_div_iff_of_pos_right hc).mp hT))).rescale c
        hc).static b).window w)
    (hxD : ‖w.val‖ < Dd + 1)
    (hw3 : t - (H₀.rescale c hc).time i'.succ ≤ 1 / 2 *
      ((((records i' (hT₁a.trans ((div_le_div_iff_of_pos_right hc).mp hT))).rescale c
        hc).static b).neck.scale)⁻¹) :
    False := by
  have hT1 : T₁ ≤ H₀.time i'.succ := (div_le_div_iff_of_pos_right hc).mp hT
  have hTt : Tthr ≤ H₀.time i'.succ := hT₁a.trans hT1
  obtain ⟨tio, htio⟩ : ∃ x, H₀.time i'.succ = x := ⟨_, rfl⟩
  have htio0 : 0 ≤ tio := by
    rw [← htio]
    exact H₀.toHistory.time_nonneg i'.succ
  obtain ⟨So, hSodef⟩ : ∃ s, ((records i' hTt).static b).neck.scale = s := ⟨_, rfl⟩
  have hSo : 0 < So := by
    rw [← hSodef]
    exact ((records i' hTt).static b).neck.scale_pos
  have hSS : (((records i' hTt).rescale c hc).static b).neck.scale = c * So := by
    rw [← hSodef]
    exact ((records i' hTt).static b).rescale_scale c hc
  have hw3' : t - tio / c ≤ 1 / 2 * (c * So)⁻¹ := by
    rw [← htio, ← hSS]
    exact hw3
  obtain ⟨nom, hnomdef⟩ : ∃ r, (records i' hTt).nominalRadius ⟨b.1.1⟩ = r := ⟨_, rfl⟩
  have hnpos : 0 < nom := by
    rw [← hnomdef]
    exact (records i' hTt).nominal_pos _
  have hΛpos : 0 < q₀.recenterConstant := by linarith [q₀.recenterConstant_ge_four]
  have hδq : q₀.delta tio ≤ min δw (1 / (2 * q₀.recenterConstant)) := hTδ tio (htio ▸ hT1)
  have hδc : p.recenterConstant * p.delta (H₀.time i'.succ) ≤ 1 / 2 := by
    rw [hprc, hpδ, htio]
    have h2 : q₀.delta tio ≤ 1 / (2 * q₀.recenterConstant) := hδq.trans (min_le_right _ _)
    calc q₀.recenterConstant * q₀.delta tio
        ≤ q₀.recenterConstant * (1 / (2 * q₀.recenterConstant)) :=
          mul_le_mul_of_nonneg_left h2 hΛpos.le
      _ = 1 / 2 := by field_simp
  have hSlo : (2 * nom ^ 2)⁻¹ ≤ So := by
    rw [← hSodef, ← hnomdef]
    exact LongTime.static_scale_ge_of_recenter (records i' hTt) hδc b
  have hB1 : 1 ≤ 2 * nom ^ 2 * So := by
    have h := mul_le_mul_of_nonneg_left hSlo (by positivity : (0 : ℝ) ≤ 2 * nom ^ 2)
    rwa [mul_inv_cancel₀ (by positivity)] at h
  have hρ0 : 0 < q₀.neckRadius 0 := q₀.neckRadius_pos 0 le_rfl
  have hnρ0 : nom < q₀.neckRadius 0 := by
    have hs : nom < q₀.delta tio ^ 2 * q₀.neckRadius tio := by
      rw [← hnomdef, ← htio, ← hpδ, ← hpρ]
      exact (records i' hTt).nominal_small ⟨b.1.1⟩
    have hd0 : 0 < q₀.delta tio := q₀.delta_pos tio htio0
    have hd1 : q₀.delta tio < 1 := q₀.delta_lt_one tio htio0
    have hr : 0 < q₀.neckRadius tio := q₀.neckRadius_pos tio htio0
    have hra : q₀.neckRadius tio ≤ q₀.neckRadius 0 :=
      hρanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr htio0) htio0
    have hdd : q₀.delta tio ^ 2 < 1 := by nlinarith
    have hle : q₀.delta tio ^ 2 * q₀.neckRadius tio ≤ q₀.neckRadius tio := by nlinarith
    linarith
  have hage_o : c * t - tio ≤ nom ^ 2 := age_le hc hSo hnpos hw3' hSlo
  have ht34 : 3 / 4 * σ < t := (le_max_right _ _).trans_lt htI.1
  have hnn : nom ^ 2 ≤ q₀.neckRadius 0 ^ 2 := pow_le_pow_left₀ hnpos.le hnρ0.le 2
  have hcast : (H₀.rescale c hc).time i'.succ ≤ (H₀.rescale c hc).time j₀.castSucc :=
    (H₀.rescale c hc).time_strictMono.monotone hl
  have hcs : (H₀.rescale c hc).time j₀.castSucc < σ := by
    rw [hσ]
    exact (H₀.rescale c hc).time_strictMono (Fin.castSucc_lt_succ (i := j₀))
  have hτσ : tio / c ≤ σ := by
    rw [← htio]
    exact hcast.trans hcs.le
  obtain ⟨hlo', hhi'⟩ := Analysis.half_mul_le_of_le_sub_of_sq_le hc hage_o hnn hk4 ht34 hτσ
  have hσo0 : 0 ≤ c * σ := by linarith only [hk4, sq_nonneg (q₀.neckRadius 0)]
  obtain ⟨ρo, hρodef⟩ : ∃ r, q₀.neckRadius (c * σ) = r := ⟨_, rfl⟩
  have hρo : 0 < ρo := by
    rw [← hρodef]
    exact q₀.neckRadius_pos _ hσo0
  have hnomε : nom ≤ εr * ρo := by
    have h := hrc i' (by rw [htio]; exact ⟨hlo', hhi'⟩) ⟨b.1.1⟩
    rw [← hnomdef, ← hρodef, congrFun (hnomid i' hTt) ⟨b.1.1⟩]
    exact h
  obtain ⟨Q, hQdef⟩ : ∃ x, (ρo ^ 2)⁻¹ = x := ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    rw [← hQdef]
    positivity
  have hQS : Q ≤ 2 * εr ^ 2 * So := by
    rw [← hQdef]
    have h2 : nom ^ 2 ≤ (εr * ρo) ^ 2 := pow_le_pow_left₀ hnpos.le hnomε 2
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * So)
    have hC : 1 ≤ (2 * εr ^ 2 * So) * ρo ^ 2 := by nlinarith only [hB1, h3]
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    linarith only [hC]
  have hρoρ0 : ρo ≤ q₀.neckRadius 0 := by
    rw [← hρodef]
    exact hρanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hσo0) hσo0
  have hR2' : R ≤ c * Q := by
    rw [← hQdef, ← hρodef]
    exact hR2
  have hsucc : H₀.time j₀.succ = c * σ := by
    rw [hσ]
    exact (mul_div_cancel₀ _ hc.ne').symm
  have hEo : H₀.EventSlabsDerivative C Q j₀.succ := by
    intro j hj y' t' ht' hR'
    refine hTD1 j y' t' ht' (lt_of_le_of_lt ?_ hR')
    have hjs : j.succ ≤ j₀.succ := Fin.castSucc_lt_iff_succ_le.mp hj
    have ht'σ : t' ≤ c * σ := by
      rw [← hsucc]
      exact ht'.2.le.trans (H₀.time_strictMono.monotone hjs)
    have ht'0 : 0 ≤ t' := (H₀.toHistory.time_nonneg j.castSucc).trans ht'.1.le
    have hρle : ρo ≤ q₀.neckRadius t' := by
      rw [← hρodef]
      exact hρanti (mem_Ici.mpr ht'0) (mem_Ici.mpr hσo0) ht'σ
    rw [← hQdef]
    exact inv_anti₀ (pow_pos hρo 2) (pow_le_pow_left₀ hρo.le hρle 2)
  have hEr := Surgery.Topology.RetainedCoreHistory.eventSlabsDerivative_rescale H₀ hc hEo
  have hHIr := Surgery.Topology.RetainedCoreHistory.inFixedHamiltonIveyRegion_rescale H₀ hc hHI
  have htk : (H₀.rescale c hc).time j₀.castSucc < t := (le_max_left _ _).trans_lt htI.1
  have hts : t < (H₀.rescale c hc).time j₀.succ := htI.2
  have hbirth : c * Q ≤ Cbirth * (((records i' hTt).rescale c hc).static b).neck.scale := by
    rw [hSS]
    have h3 := mul_le_mul_of_nonneg_right hεCb hSo.le
    have h4 := mul_le_mul_of_nonneg_left (hQS.trans h3) hc.le
    linarith only [h4]
  have haq : 1 ≤ a₀ / c * (((records i' hTt).rescale c hc).static b).neck.scale := by
    rw [hSS, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
    have hQρ : Q * ρo ^ 2 = 1 := by
      rw [← hQdef]
      exact inv_mul_cancel₀ (by positivity)
    exact birthA hQpos hρo hSo hQρ hρoρ0 hQS hεa
  have hmain := hLL3 (H₀.rescale c hc)
    (fun i'' hT'' =>
      (records i'' (hT₁a.trans ((div_le_div_iff_of_pos_right hc).mp hT''))).rescale c hc)
    (fun i'' hT'' b'' =>
      ((records i'' (hT₁a.trans ((div_le_div_iff_of_pos_right hc).mp hT''))).static
        b'').hasCanonicalWindow_rescale
        (DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow _
          (hlink i'' _ b'')) c hc)
    hRw hm₀ hζw (fun j => (records₀ j).rescale c hc) δw
    (fun j hj => by
      have hTj : T₁ ≤ H₀.time j.succ := (div_le_div_iff_of_pos_right hc).mp hj
      calc (q₀.rescale c hc).delta (H₀.time j.succ / c) = q₀.delta (H₀.time j.succ) :=
            (q₀.rescale_eval c hc _).1
        _ ≤ δw := (hTδ _ hTj).trans (min_le_left _ _))
    le_rfl (c * Q) (a₀ / c) (1 / 2) (by positivity) le_rfl
    (fun x => (hHIr x).1) (fun x => (hHIr x).2)
    j₀.castSucc ((H₀.rescale c hc).time j₀.succ)
    (((H₀.rescale c hc).toHistory.event j₀).incoming)
    ((H₀.rescale c hc).event_initial j₀)
    (fun j hj => hEr j (hj.trans (Fin.castSucc_lt_succ (i := j₀)))) t htk hts
    ((((H₀.rescale c hc).toHistory.event j₀).incoming).derivativeBoundBefore_mono hts.le
      (hEr j₀ (Fin.castSucc_lt_succ (i := j₀))))
    i' hT hl p' Btr b w hw1 hw3 hxD hbirth haq
  have hS0 : 0 < c * So := by positivity
  have hage0 : 0 ≤ t - (H₀.rescale c hc).time i'.succ := by linarith only [hcast, htk]
  have hage1 : c * So * (t - (H₀.rescale c hc).time i'.succ) < 1 := by
    have h'' := mul_le_mul_of_nonneg_left hw3' hS0.le
    have e2 : (c * So) * (1 / 2 * (c * So)⁻¹) = 1 / 2 := by field_simp
    have e3 : (H₀.rescale c hc).time i'.succ = tio / c := by
      rw [← htio]
      rfl
    rw [e3]
    linarith only [h'', e2]
  have hcws : cc * (c * So) ≤
      (((H₀.rescale c hc).toHistory.event j₀).incoming).flow.scalar t p' :=
    LongTime.scalar_ge_of_age_factor hcc hS0 hage0 hage1 (by rw [← hSS]; exact hmain)
  exact false_of_le_mul_lt_two_mul_le hc hSo hcws ht2 hR2' hQS hεcc

theorem hrecords_slot (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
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
      ∀ {ε C1 C2 : ℝ} {Ctime : ℝ≥0}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.firstStandardAdditionalCeiling.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.secondStandardAdditionalCeiling.{u} Γ →
      Ctime = LongTime.p6Ctime.{u} Γ →
      ∀ (Rrad ζ₀ B Dcap : ℝ), 0 < ζ₀ →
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
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (T₀ : ℝ)
          (records : ∀ i' : Fin (Kh k).eventCount, T₀ ≤ (Kh k).time i'.succ →
            Surgery.Topology.GeometricCutoffRecord (Kh k) i' pp),
          (∀ i' hT b, ((records i' hT).static b).hasCanonicalWindow) ∧
          Rrad ≤ pp.modelRadius ∧ 2 ≤ pp.modelOrder ∧ pp.modelAccuracy ≤ ζ₀ ∧
          T₀ ≤ (σ k : ℝ) - B / R k ∧
          ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
            (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
            ((Kh k).event (i k)).RegularCrossing p' q →
            ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ, ¬ ∃ (i' : Fin (Kh k).eventCount)
              (hT : T₀ ≤ (Kh k).time i'.succ) (hl : i'.succ ≤ (i k).castSucc)
              (Btr : Surgery.Topology.BackwardPointTrace (Kh k) i'.succ (i k).castSucc hl p')
              (b : ((Kh k).event i').RetainedBoundaryIndex)
              (w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
              Btr.point i'.succ le_rfl hl = ((records i' hT).static b).window w ∧
                ‖w.val‖ < Dcap + 1 ∧
                t - (Kh k).time i'.succ ≤ 1 / 2 * (((records i' hT).static b).neck.scale)⁻¹ := by
  intro pB Γ Γf hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord ε C1 C2 Ctime
    hε hC1 hC2 hCt Rrad ζ₀ B Dcap hζ₀ ind c hc Kh Tn pT hTc aSeed haT hclock h1 hsm seedTrace σ y
    R hsT has L hRdef hRpos hRr hL hsel hgood hwin hwin' hroom hradii i hi
  subst hε hC1 hC2 hCt
  obtain ⟨F₀, q₀, -, records₀, ⟨hF₀, hq₀, -⟩, -, -, ⟨-, hρanti, hδlim⟩, ⟨-, hrecent, -, -⟩,
    -, -, -, -, hNOM⟩ := id hS
  have hFF : F = F₀ := DifferentialGeometry.RicciFlow.LongTime.rawSurgery_ext (hF.trans hF₀.symm)
  subst F₀
  obtain ⟨-, hcanS, -, hTD⟩ := DifferentialGeometry.RicciFlow.LongTime.outerSupply_twoLevel hS hfine F q₀ hF hq₀
    (DifferentialGeometry.RicciFlow.LongTime.first_ceiling_le_first_closed_term_ceiling LongTime.firstStandardAdditionalCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.second_ceiling_le_second_closed_term_ceiling LongTime.secondStandardAdditionalCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.timeConstant_le_twoLevelTimeBound.{u} Γ)
  have hceil : ∀ k, R k ≤ c k * (q₀.neckRadius (c k * σ k) ^ 2)⁻¹ := fun k => by
    have h := (Kh k).ceiling_of_not_good (nr := (q₀.rescale (c k) (hc k)).neckRadius)
      ((F.tower.history (ind k)).canonical_rescale (hc k) (hcanS (ind k)))
      ((F.tower.history (ind k)).derivative_rescale (hc k)
        (fun v z hlo hhi hR =>
          DifferentialGeometry.RicciFlow.LongTime.stageDerivative_of_timeDerivativeSupply hTD (ind k) v z hlo hhi hR))
      (hsel k)
    rw [Surgery.Topology.RetainedCoreHistory.neckRadius_rescale_inv_sq (hc k) q₀] at h
    rw [hRdef k]
    exact h
  obtain ⟨cc, hcc, hLL⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_scalar_lower_bound_of_cap_window_trace_late.{u}
  obtain ⟨Cbirth, hCb, hLL2⟩ := hLL (1 / 2) (by norm_num) (by norm_num) (LongTime.p6Ctime.{u} Γ)
  obtain ⟨Rw, -, m₀, -, ζw, δw, hζw, -, hδw, hLL3⟩ := hLL2 (|Dcap| + 1) (by positivity)
  obtain ⟨a₀, ha₀, hHI⟩ := LongTime.exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
  obtain ⟨εr, hεr, hεCb, hεcc, hεa⟩ := exists_eps hCb hcc ha₀
    (q₀.neckRadius_pos 0 le_rfl)
  obtain ⟨Tδ, hTδ⟩ := Filter.eventually_atTop.mp (hδlim.eventually (ge_mem_nhds
    (lt_min hδw (div_pos one_pos (by linarith [q₀.recenterConstant_ge_four] :
      (0 : ℝ) < 2 * q₀.recenterConstant)))))
  obtain ⟨Trc, -, hrc⟩ := hrecent εr hεr
  obtain ⟨Tthr, hTthr⟩ := hNOM (max Rrad Rw) (min ζ₀ ζw) (max 2 m₀) (lt_min hζ₀ hζw)
  choose p hpδ hpρ _hpf hprc hD hacc' hord' hrec using hTthr
  choose records hlink hid using hrec
  obtain ⟨T₁, hT₁a, hT₁b⟩ : ∃ x : ℝ, Tthr ≤ x ∧ Tδ ≤ x := ⟨max Tthr Tδ, le_max_left _ _,
    le_max_right _ _⟩
  have hlate : Tendsto (fun k => c k * (σ k : ℝ)) atTop atTop :=
    tendsto_late hc hTc hclock h1 (fun k => Subtype.coe_le_coe.mpr (has k))
  have hBR : ∀ᶠ k in atTop, B / R k ≤ 1 / 2 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * |B|)] with k hk
    rw [div_le_iff₀ (hRpos k)]
    have hR1 := hRr k
    linarith only [le_abs_self B, hR1, hk]
  filter_upwards [hlate.eventually_ge_atTop
    (max (2 * T₁) (max Trc (4 * q₀.neckRadius 0 ^ 2))), hBR] with k hk hkB
  have hσ1 : (1 : ℝ) ≤ σ k := (h1 k).trans (Subtype.coe_le_coe.mpr (has k))
  have hck := hc k
  have hk2 : 2 * T₁ ≤ c k * σ k := (le_max_left _ _).trans hk
  have hkrc : Trc ≤ c k * σ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk4 : 4 * q₀.neckRadius 0 ^ 2 ≤ c k * σ k :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have conv : ∀ i' : Fin (Kh k).eventCount, T₁ / c k ≤ (Kh k).time i'.succ →
      Tthr ≤ (F.tower.history (ind k)).time i'.succ := fun i' hT =>
    hT₁a.trans ((div_le_div_iff_of_pos_right hck).mp hT)
  refine ⟨(p (ind k)).rescale (c k) (hc k), T₁ / c k,
    fun i' hT => (records (ind k) i' (conv i' hT)).rescale (c k) (hc k),
    fun i' hT b => ?_, (le_max_left _ _).trans (hD (ind k)),
    (le_max_left _ _).trans (hord' (ind k)), (hacc' (ind k)).trans (min_le_left _ _),
    thr_le hck hσ1 hk2 hkB, ?_⟩
  · exact ((records (ind k) i' (conv i' hT)).static b).hasCanonicalWindow_rescale
      (DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow _
        (hlink (ind k) i' (conv i' hT) b)) (c k) (hc k)
  intro p' q' hq' hcr
  have hσi : (σ k : ℝ) = (Kh k).time (i k).succ := hi k
  have hσact : (Kh k).activeStage (σ k) = (i k).succ := by
    refine le_antisymm ?_ ((Kh k).le_activeStage (σ k) (i k).succ (le_of_eq hσi.symm))
    by_contra hlt
    have h1' := (Kh k).time_strictMono (not_le.mp hlt)
    have h2' := (Kh k).activeStage_time_le (σ k)
    have h3' : ((σ k : Icc (0 : ℝ) (Kh k).horizon) : ℝ) = (σ k).1 := rfl
    linarith only [h1', h2', h3', hσi]
  have hiT : (Kh k).time (i k).succ ≤ (Tn k : ℝ) := by
    rw [← hσi]
    exact hsT k
  have h2i : (i k).succ ≤ (Kh k).activeStage (Tn k) := (Kh k).le_activeStage (Tn k) (i k).succ hiT
  have h1s : (Kh k).activeStage (aSeed k) ≤ (i k).succ := hσact ▸ (Kh k).activeStage_mono (has k)
  obtain ⟨-, hRσ, -⟩ := (Kh k).transport_at_stage (haT k) (seedTrace k) (has k) (hsT k)
    hσact hσi (y k) q' hq' h1s h2i
  have hqR : metricScalarAt ((Kh k).event (i k)).outputMetric q' = R k := by
    rw [hRdef k, hRσ, (Kh k).stageMetric_succ_time (i k)]
  have hp : p' ∈ ((Kh k).event (i k)).incoming.terminalRegularOpen :=
    MetricCutCapEvent.RegularCrossing.mem_terminalRegularRegion _ hcr
  have hlim := ((Kh k).event (i k)).terminal.tendsto_metricScalarAt ⟨p', hp⟩
  rw [MetricCutCapEvent.RegularCrossing.scalar_eq _ (p := ⟨p', hp⟩) hcr, hqR] at hlim
  have hRk := hRpos k
  have hev1 : ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ,
      ((Kh k).event (i k)).incoming.flow.scalar t p' < 2 * R k :=
    hlim.eventually (gt_mem_nhds (by linarith only [hRk]))
  have hlo : max ((Kh k).time (i k).castSucc) (3 / 4 * (σ k : ℝ)) < (Kh k).time (i k).succ := by
    refine max_lt ((Kh k).time_strictMono (Fin.castSucc_lt_succ (i := i k))) ?_
    rw [← hσi]
    linarith only [hσ1]
  filter_upwards [hev1, Ioo_mem_nhdsLT hlo] with t ht2 htI
  rintro ⟨i', hT, hl, Btr, b, w, hw1, hw2, hw3⟩
  exact false_of_not_cap_window_point (hc k) hLL3 hcc hεCb hεcc hεa (records (ind k)) (records₀ (ind k))
    (hpδ (ind k)) (hpρ (ind k)) (hprc (ind k)) (hlink (ind k))
    (fun i'' hi'' => (hid (ind k) i'' hi'').1)
    ((le_max_right _ _).trans (hD (ind k))) ((le_max_right _ _).trans (hord' (ind k)))
    ((hacc' (ind k)).trans (min_le_right _ _)) hT₁a (fun s hs => hTδ s (hT₁b.trans hs)) hρanti
    (hTD.1 (ind k)) (hHI (ind k)) hσi hk4
    (fun i'' hi'' h => hrc (c k * σ k) hkrc (ind k) i'' hi'' h) (hceil k) ht2 htI i' hT hl Btr b
    w hw1 (by linarith only [le_abs_self Dcap, hw2]) hw3



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

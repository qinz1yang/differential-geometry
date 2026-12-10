module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BootstrapBallGridTransport

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.metricScalar_le_on_ball_of_isTracedRegion (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    (p' : (H.stage i.castSucc).Carrier) {ρ τ K R t : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (ht1 : H.time i.castSucc < t) (ht2 : t < H.time i.succ) (hth : t ≤ H.horizon)
    (hTR : ∀ (tt : Icc (0 : ℝ) H.horizon), (tt : ℝ) = t →
      ∀ y' : (H.stageAt tt).Carrier, HEq y' p' → H.isTracedRegion tt y' ρ τ (K * R)) :
    ∀ z ∈ riemannianBallOf ((H.event i).incoming.flow.metric t) p' ρ,
      metricScalarAt ((H.event i).incoming.flow.metric t) z ≤ 9 * K * R := by
  intro z hz
  let tt : Icc (0 : ℝ) H.horizon := ⟨t, (H.time_nonneg _).trans ht1.le, hth⟩
  have htt : (tt : ℝ) = t := rfl
  have he : H.activeStage tt = i.castSucc := H.activeStage_eq_castSucc i tt ht1.le ht2
  obtain ⟨y', hy'⟩ := H.exists_heq_stageAt he p'
  obtain ⟨z', hz'⟩ := H.exists_heq_stageAt he z
  have hzy : z' ∈ riemannianBallOf (H.stageMetric (H.activeStage tt) tt) y' ρ := by
    rw [EventData.ObservedHistory.ball_transport he htt z' y' z p' hz' hy',
      EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hz
  obtain ⟨-, -, a₁, ha₁σ, ha₁eq, hreg⟩ := hTR tt htt y' hy'
  obtain ⟨A₁, -⟩ := hreg z' hzy
  have hb := H.hgrid_of_isTracedRegion hR hK (hTR tt htt y' hy') hzy ha₁σ
    (le_of_eq ha₁eq.symm) A₁ tt ha₁σ le_rfl
  have hpt : A₁.point (H.activeStage tt) (H.activeStage_mono ha₁σ)
      (H.activeStage_mono (le_refl tt)) = z' := A₁.endpoint_eq
  rw [hpt, EventData.ObservedHistory.scalar_transport he htt z' z hz',
    EventData.ObservedHistory.stageMetric_castSucc_apply] at hb
  exact hb

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.gridAt_of_isTracedRegion (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    (p' : (H.stage i.castSucc).Carrier) {aSeed σ : Icc (0 : ℝ) H.horizon} {ρ T K R t β : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (ht1 : H.time i.castSucc < t) (ht2 : t < H.time i.succ)
    (hTR : ∀ (tt : Icc (0 : ℝ) H.horizon), (tt : ℝ) = t →
      ∀ y' : (H.stageAt tt).Carrier, HEq y' p' → H.isTracedRegion tt y' ρ (T / R) (K * R)) :
    ∀ (tt : Icc (0 : ℝ) H.horizon), (tt : ℝ) = t → tt ≤ σ →
      ∀ (a : Icc (0 : ℝ) H.horizon), aSeed ≤ a → ∀ (hat : a ≤ tt), t - T / R ≤ (a : ℝ) →
      ∀ z' : (H.stageAt tt).Carrier,
        (∀ z : (H.stage i.castSucc).Carrier, HEq z' z →
          z ∈ riemannianBallOf ((H.event i).incoming.flow.metric t) p' ρ) →
      ∀ (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage tt) (H.activeStage_mono hat) z')
        (j : ℕ), 1 ≤ j → ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ tt),
        (w : ℝ) = t - j * β / R →
        metricScalarAt (H.stageMetric (H.activeStage w) w)
          (A.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hwt)) ≤
          9 * K * R := by
  intro tt htt _ a _ hat hlo z' hP A _ _ w haw hwt _
  have he : H.activeStage tt = i.castSucc :=
    H.activeStage_eq_castSucc i tt (by rw [htt]; exact ht1.le) (by rw [htt]; exact ht2)
  obtain ⟨y', hy'⟩ := H.exists_heq_stageAt he p'
  obtain ⟨zc, hzc⟩ := H.exists_heq_stage he z'
  have hzy : z' ∈ riemannianBallOf (H.stageMetric (H.activeStage tt) tt) y' ρ := by
    rw [EventData.ObservedHistory.ball_transport he htt z' y' zc p' hzc hy',
      EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hP zc hzc
  have hτa : (tt : ℝ) - T / R ≤ a := by
    rw [htt]
    exact hlo
  exact H.hgrid_of_isTracedRegion hR hK (hTR tt htt y' hy') hzy hat hτa A w haw hwt

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hstopE_body_deep_pc :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg Cball Qb T K ℓ ρb β : ℝ} (_ : 0 ≤ C2')
    (KH : Surgery.Topology.RetainedCoreHistory.{u}) (H : EventData.ObservedHistory.{u}) (_ : KH.toHistory = H)
    {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    {pT : (H.stageAt Tn).Carrier} {r : ℝ}
    (_ : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (_ : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (_ : 0 ≤ a₀)
    (_ : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (H.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (_ : 0 < R)
    (_ : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (_ : max (max Cball Cg) 1 ≤ Qb) (_ : 0 < β) (_ : 2 * Ctime' * Qb * β ≤ 1)
    (_ : 0 < T)
    (_ : T ≤ (L / 2) ^ 2) (_ : 0 ≤ L) (_ : 1 ≤ R * aSeed) (_ : (aSeed : ℝ) < σ)
    (_ : R = metricScalarAt (H.stageMetric (H.activeStage σ) σ) y)
    (_ : 0 < ℓ) (_ : K * ℓ ^ 2 ≤ 1) (_ : ℓ ≤ r / 50) (_ : 1 / r ^ 2 ≤ K)
    (_ : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (_ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (_ : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / 2 / Real.sqrt R)
    (_ : ρb / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / 2 / Real.sqrt R)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ} (_ : T₀ ≤ (aSeed : ℝ))
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q)
    (_ : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (_ : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (_ : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (_ : q.modelAccuracy ≤ ε₀) (_ : 2 ≤ q.modelOrder)
    (_ : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b, (aSeed : ℝ) < H.time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R)) < ((records e he).static b).neck.scale)
    (_ : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
        (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
          (H.activeStage_mono hsT)) y ≠ ⊤)
    (i : Fin H.eventCount) (_ : (σ : ℝ) = H.time i.succ)
    (p' : (H.stage i.castSucc).Carrier) (q' : (H.stage i.succ).Carrier) (_ : HEq y q')
    (_ : (H.event i).RegularCrossing p' q'),
    ∀ᶠ t in 𝓝[<] H.time i.succ,
      (∀ z ∈ riemannianBallOf ((H.event i).incoming.flow.metric t) p' (ρb / Real.sqrt R),
        metricScalarAt ((H.event i).incoming.flow.metric t) z ≤ Cball * R) →
      (∀ (tt : Icc (0 : ℝ) H.horizon), (tt : ℝ) = t → tt ≤ σ →
      ∀ (a : Icc (0 : ℝ) H.horizon), aSeed ≤ a → ∀ (hat : a ≤ tt), t - T / R ≤ (a : ℝ) →
      ∀ z' : (H.stageAt tt).Carrier,
        (∀ z : (H.stage i.castSucc).Carrier, HEq z' z →
          z ∈ riemannianBallOf ((H.event i).incoming.flow.metric t) p'
            (ρb / Real.sqrt R)) →
      ∀ (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage tt) (H.activeStage_mono hat) z')
        (j : ℕ), 1 ≤ j → ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ tt),
        (w : ℝ) = t - j * β / R →
        metricScalarAt (H.stageMetric (H.activeStage w) w)
          (A.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hwt)) ≤
          Qb * R) →
      ∀ (tt : Icc (0 : ℝ) H.horizon), (tt : ℝ) = t → ∀ (htσ : tt ≤ σ)
        (a : Icc (0 : ℝ) H.horizon) (haS' : aSeed ≤ a) (hat : a ≤ tt), t - T / R ≤ (a : ℝ) →
      ∀ z' : (H.stageAt tt).Carrier,
        (∀ z : (H.stage i.castSucc).Carrier, HEq z' z →
          z ∈ riemannianBallOf ((H.event i).incoming.flow.metric t) p'
            (ρb / Real.sqrt R)) →
      ∀ (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage tt) (H.activeStage_mono hat) z')
        (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ tt),
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS'.trans hav))
              (H.activeStage_mono ((hvt.trans htσ).trans hsT)))
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) := by
  obtain ⟨ε₀, hε₀, hnc0⟩ := LongTime.Dist.exists_not_ageZeroCapPoint_of_scalar_lt.{u}
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), ?_⟩
  intro eps C1' C2' Ctime' Cg Cball Qb T K ℓ ρb β hC2 KH H hKH Tn aSeed σ haT pT r hsmall hclock
    seedTrace
    a₀ ha₀ hpin hsT has y R L hR hgood hQb hβ hβs hT hTL hL hRa haσ hRy hℓ hKℓ hℓr hKr hKC hℓρ hρL
    hnum q T₀ hT₀ records hOld hcan hDm hacc hm hscale hfin i hσi p' q' hyq hcross
  have hnc : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) (w : (H.stage e.succ).Carrier),
      (∀ b, metricScalarAt (H.event e).outputMetric w < ((records e he).static b).neck.scale / 2) →
      ¬ ∃ (b : (H.event e).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius),
        w = ((records e he).static b).window x ∧ ‖x.val‖ < q.modelRadius := by
    intro e he w hw
    have h := hnc0 (records e he) (hacc.trans (min_le_left _ _)) hm (hcan e he)
      (Dcap := q.modelRadius - 1) (by linarith only [hDm]) w hw
    simpa only [sub_add_cancel] using h
  have hprot : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) (w : (H.stage e.succ).Carrier),
      (∀ b, metricScalarAt (H.event e).outputMetric w < ((records e he).static b).neck.scale / 2) →
      ∀ b, w ∉ ((records e he).static b).window ''
        {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
    intro e he w hw b hmem
    obtain ⟨x, hx, hzx⟩ := hmem
    have hx' : ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 := hx
    exact hnc e he w hw ⟨b, x, hzx.symm, hx'.trans_lt hDm⟩
  have hσact : H.activeStage σ = i.succ := by
    refine le_antisymm ?_ (H.le_activeStage σ i.succ (le_of_eq hσi.symm))
    by_contra hlt
    have h1 := H.time_strictMono (not_le.mp hlt)
    have h2 := H.activeStage_time_le σ
    have h3 : (σ : ℝ) = σ.1 := rfl
    linarith only [h1, h2, hσi]
  have hiT : H.time i.succ ≤ (Tn : ℝ) := by
    rw [← hσi]
    exact hsT
  have h2i : i.succ ≤ H.activeStage Tn := H.le_activeStage Tn i.succ hiT
  have h1i : H.activeStage aSeed ≤ i.castSucc := by
    rw [Fin.le_castSucc_iff]
    by_contra hle
    have h1 := H.time_strictMono.monotone (not_lt.mp hle)
    have h2 := H.activeStage_time_le aSeed
    have h3 : (aSeed : ℝ) = aSeed.1 := rfl
    linarith only [h1, h2, haσ, hσi]
  have h1s : H.activeStage aSeed ≤ i.succ := h1i.trans i.castSucc_lt_succ.le
  have h2c : i.castSucc ≤ H.activeStage Tn := i.castSucc_lt_succ.le.trans h2i
  have hiT₀ : T₀ ≤ H.time i.succ := hT₀.trans (haσ.le.trans (le_of_eq hσi))
  have hQ1 : 1 ≤ Qb := (le_max_right _ _).trans hQb
  have hscI := fun b => hscale i hiT₀ b (haσ.trans_eq hσi)
  have hseedS := H.seed_scalar_le_of_smallParabolic haT hsmall hclock seedTrace σ has hsT
    i.succ hσact h1s h2i
  have hseedO : metricScalarAt (H.event i).outputMetric (seedTrace.point i.succ h1s h2i) ≤
      3 / r ^ 2 := by
    rw [← H.stageMetric_succ_time i, ← hσi]
    exact hseedS
  obtain ⟨hdσ_eq, hRσ_eq, -⟩ := H.transport_at_stage haT seedTrace has hsT hσact hσi y q'
    hyq h1s h2i
  have hqS : metricScalarAt (H.event i).outputMetric q' = R := by
    rw [← H.stageMetric_succ_time i, ← hRσ_eq, hRy]
  have hpprot := hprot i hiT₀ (seedTrace.point i.succ h1s h2i) (fun b => by
    have hsc := hscI b
    have hm1 : 3 / r ^ 2 ≤ max (3 / r ^ 2) (2 * (Qb * R)) := le_max_left _ _
    linarith only [hsc, hm1, hseedO])
  have hqprot := hprot i hiT₀ q' (fun b => by
    rw [hqS]
    have hsc := hscI b
    have hm2 : 2 * (Qb * R) ≤ max (3 / r ^ 2) (2 * (Qb * R)) := le_max_right _ _
    have hQR : R ≤ Qb * R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ1 hR.le
    linarith only [hsc, hm2, hQR, hR])
  have hLpos : 0 < L := by nlinarith only [hT, hTL, hL]
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hδ : 0 < L / 2 / Real.sqrt R := div_pos (div_pos hLpos two_pos) hsR
  have hhalf : ENNReal.ofReal (L / 2 / Real.sqrt R) + ENNReal.ofReal (L / 2 / Real.sqrt R) =
      ENNReal.ofReal (L / Real.sqrt R) := by
    rw [← ENNReal.ofReal_add hδ.le hδ.le]
    congr 1
    ring
  have hsum : ∀ X : ℝ≥0∞, X + ENNReal.ofReal (L / 2 / Real.sqrt R) +
      ENNReal.ofReal (L / 2 / Real.sqrt R) = X + ENNReal.ofReal (L / Real.sqrt R) := fun X => by
    rw [add_assoc, hhalf]
  have hshift := H.surgery_no_shortcut i (records i hiT₀).static (hOld i hiT₀) (hcan i hiT₀)
    (hacc.trans (min_le_right _ _)) hDm (seedTrace.crossing i h1i h2i) hcross hpprot hqprot hδ
  have hcs : H.time i.castSucc < H.time i.succ := H.time_strictMono Fin.castSucc_lt_succ
  have hLR : 0 < L ^ 2 / R := div_pos (pow_pos hLpos 2) hR
  have hq4 : (L / 2) ^ 2 / R = 1 / 4 * (L ^ 2 / R) := by ring
  filter_upwards [hshift, Ioo_mem_nhdsLT (show max (H.time i.castSucc)
      ((σ : ℝ) - 3 / 4 * (L ^ 2 / R)) < H.time i.succ from max_lt hcs (by linarith only [hσi, hLR]))]
    with t hsh hti hbt hgt
  intro tt htt htσ a haS' hat hlo z' hP A v hav hvt
  have ht1 : H.time i.castSucc < t := lt_of_le_of_lt (le_max_left _ _) hti.1
  have ht2 : (σ : ℝ) - 3 / 4 * (L ^ 2 / R) < t := lt_of_le_of_lt (le_max_right _ _) hti.1
  have he : H.activeStage tt = i.castSucc :=
    H.activeStage_eq_castSucc i tt (by rw [htt]; exact ht1.le) (by rw [htt]; exact hti.2)
  have haStt : aSeed ≤ tt := haS'.trans hat
  have httT : tt ≤ Tn := htσ.trans hsT
  obtain ⟨y', hy'⟩ := H.exists_heq_stageAt he p'
  obtain ⟨hdtt, -, hballT⟩ := H.transport_at_stage haT seedTrace haStt httT he htt y' p' hy'
    h1i h2c
  have hdy : riemannianEDistOf (H.stageMetric (H.activeStage tt) tt)
        (seedTrace.point (H.activeStage tt) (H.activeStage_mono haStt) (H.activeStage_mono httT))
        y' ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has) (H.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / 2 / Real.sqrt R) := by
    rw [hdtt, hdσ_eq]
    exact hsh
  have htt' : (tt : ℝ) = t := htt
  have hgood' : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ tt),
      (tt : ℝ) - (L / 2) ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans httT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage tt) tt)
              (seedTrace.point (H.activeStage tt) (H.activeStage_mono haStt)
                (H.activeStage_mono httT)) y' +
            ENNReal.ofReal (L / 2 / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
    intro w haw hwt hwL z hz hRz
    refine hgood w haw (hwt.trans htσ) (by linarith only [ht2, hwL, hq4, htt])
      z (hz.trans ?_) hRz
    exact (add_le_add hdy le_rfl).trans (le_of_eq (hsum _))
  have hTR : T / R ≤ (L / 2) ^ 2 / R := (div_le_div_iff_of_pos_right hR).2 hTL
  have haL : (tt : ℝ) - (L / 2) ^ 2 / R ≤ a := by linarith only [htt, hlo, hTR]
  have hdepth : (tt : ℝ) - a ≤ T / R := by linarith only [htt, hlo]
  have haS'' : (aSeed : ℝ) ≤ a := haS'
  have hRa' : 1 ≤ R * a := hRa.trans (mul_le_mul_of_nonneg_left haS'' hR.le)
  obtain ⟨zc, hzc⟩ := H.exists_heq_stage he z'
  have hzball := hP zc hzc
  obtain ⟨-, hRzeq, hballeq⟩ := H.transport_at_stage haT seedTrace haStt httT he htt z' zc
    hzc h1i h2c
  have hzy : z' ∈ riemannianBallOf (H.stageMetric (H.activeStage tt) tt) y'
      (ρb / Real.sqrt R) := by
    rw [hballeq y' p' hy' (ρb / Real.sqrt R), EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hzball
  have hz' : metricScalarAt (H.stageMetric (H.activeStage tt) tt) z' ≤ Cball * R := by
    rw [hRzeq, EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hbt zc hzball
  have hdfin : riemannianEDistOf (H.stageMetric (H.activeStage tt) tt)
      (seedTrace.point (H.activeStage tt) (H.activeStage_mono haStt) (H.activeStage_mono httT))
      y' ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hdy
  have httH : (tt : ℝ) < H.horizon := by
    have h1 : (tt : ℝ) < H.time i.succ := by rw [htt]; exact hti.2
    have h2 : (σ : ℝ) ≤ H.horizon := σ.2.2
    linarith only [h1, h2, hσi]
  subst hKH
  have hgrid0 : ∀ (j : ℕ) (w : Icc (0 : ℝ) KH.toHistory.horizon) (haw : a ≤ w) (hwt : w ≤ tt),
      (w : ℝ) = tt - j * β / R →
      metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage w) w)
        (A.point (KH.toHistory.activeStage w) (KH.toHistory.activeStage_mono haw)
          (KH.toHistory.activeStage_mono hwt)) ≤ Qb * R := by
    intro j w haw hwt hw
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have hwtt : w = tt := Subtype.ext (by simpa using hw)
      subst hwtt
      have hpt : A.point (KH.toHistory.activeStage w) (KH.toHistory.activeStage_mono haw)
          (KH.toHistory.activeStage_mono hwt) = z' := A.endpoint_eq
      rw [hpt]
      have hCQ : Cball ≤ Qb := (le_max_left _ _).trans ((le_max_left _ _).trans hQb)
      exact hz'.trans (mul_le_mul_of_nonneg_right hCQ hR.le)
    · exact hgt tt htt htσ a haS' hat hlo z' hP A j hj w haw hwt (by rw [hw, htt'])
  have hQb' : max Cg 1 ≤ Qb := (max_le_max (le_max_right _ _) le_rfl).trans hQb
  have hQQ : max (max Qb Cg) 1 ≤ Qb :=
    max_le (max_le le_rfl ((le_max_right _ _).trans ((le_max_left _ _).trans hQb)))
      ((le_max_right _ _).trans hQb)
  have hscalC := EventData.ObservedHistory.hballT_grid_of_depthInduction KH.toHistory haT seedTrace httT haStt y'
    (L / 2) hR (div_nonneg hL two_pos.le) hgood' hβ hβs hQQ haS' hat haL A hgrid0
  have hprotC := EventData.ObservedHistory.hprotC_scalC KH haT hsmall hclock seedTrace httT haStt y' (L / 2) haS' hat A
    hscalC records hDm hnc (fun e he' b hlt => hscale e he' b (lt_of_le_of_lt haS'' hlt))
  have hres := EventData.ObservedHistory.hgoodV_scalC hC2 KH haT hsmall hclock seedTrace ha₀ hpin httT haStt y' (L / 2)
    hR hgood' hQb' haS' hat (fun h => absurd h (ne_of_lt httH)) haL hdepth hRa' A hscalC hℓ hKℓ hℓr
    hKr hKC hℓρ hρL (hT₀.trans haS'') records hOld hcan (hacc.trans (min_le_right _ _)) hDm hprotC
    hzy hdfin hnum v hav hvt
  have hq : L / 2 / 2 / Real.sqrt R ≤ L / 2 / Real.sqrt R :=
    div_le_div_of_nonneg_right (by linarith only [hL]) hsR.le
  exact hres.le.trans ((add_le_add hdy (ENNReal.ofReal_le_ofReal hq)).trans (le_of_eq (hsum _)))

end ObservedHistory

theorem hstopE_deep_tower_pc :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {Cball : ℝ → ℝ} {qp : Surgery.Topology.CutoffParameters}
      {Cgrid β Ktr : ℝ → ℝ → ℝ},
    0 ≤ C2 → DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < qp.modelRadius → qp.modelAccuracy ≤ ε₀ →
    2 ≤ qp.modelOrder → Tendsto qp.delta atTop (𝓝 0) →
    (∀ r T, 0 < β r T) →
    (∀ r T, 2 * (Ctime : ℝ) * max (max (max (Cball r) (Cgrid r T)) 4) 1 * β r T ≤ 1) →
    (∀ r T, 0 ≤ Ktr r T) → (∀ r T, 9 * Ktr r T ≤ Cgrid r T) →
    (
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
        ∃ (a₀ T₀ : ℕ → ℝ) (records : ∀ k (e : Fin (Kh k).eventCount),
            T₀ k ≤ (Kh k).time e.succ →
              Surgery.Topology.GeometricCutoffRecord (Kh k) e (qp.rescale (c k) (hc k))),
          (∀ k, 0 ≤ a₀ k) ∧
          (∀ k (τ : Icc (0 : ℝ) (Kh k).horizon) (x : ((Kh k).stageAt τ).Carrier),
            Surgery.Topology.InFixedHamiltonIveyRegion ((Kh k).stageMetric ((Kh k).activeStage τ) τ)
              (a₀ k + τ) x) ∧
          (∀ k, T₀ k ≤ (aSeed k : ℝ)) ∧
          (∀ k (e : Fin (Kh k).eventCount), T₀ k ≤ (Kh k).time e.succ →
            ((Kh k).event e).old = ((Kh k).event e).transition.trace.retainedCore) ∧
          (∀ k (e : Fin (Kh k).eventCount) (he : T₀ k ≤ (Kh k).time e.succ) b,
            ((records k e he).static b).hasCanonicalWindow) ∧
          (∀ k, riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
            ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
              ((Kh k).activeStage_mono (hsT k))) (y k) ≠ ⊤) ∧
          ∀ᶠ k in atTop, WindowNeckScaleBudget (Kh k) (qp.rescale (c k) (hc k))
            (T₀ k) (aSeed k : ℝ) (R k)
    ) →
      ∀ (T r : ℝ), 0 < T → 0 < r →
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
          ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ,
            (∀ (tt : Icc (0 : ℝ) (Kh k).horizon), (tt : ℝ) = t →
              ∀ y' : ((Kh k).stageAt tt).Carrier, HEq y' p' →
                (Kh k).isTracedRegion tt y' (r / Real.sqrt (R k)) (T / R k) (Ktr r T * R k)) →
            ∀ (tt : Icc (0 : ℝ) (Kh k).horizon), (tt : ℝ) = t → ∀ (htσ : tt ≤ σ k)
              (a : Icc (0 : ℝ) (Kh k).horizon) (haS' : aSeed k ≤ a) (hat : a ≤ tt),
              t - T / R k ≤ (a : ℝ) →
            ∀ z' : ((Kh k).stageAt tt).Carrier,
              (∀ z : ((Kh k).stage (i k).castSucc).Carrier, HEq z' z →
                z ∈ riemannianBallOf (((Kh k).event (i k)).incoming.flow.metric t) p'
                  (r / Real.sqrt (R k))) →
            ∀ (A : Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage a) ((Kh k).activeStage tt)
                ((Kh k).activeStage_mono hat) z')
              (v : Icc (0 : ℝ) (Kh k).horizon) (hav : a ≤ v) (hvt : v ≤ tt),
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v)
                    ((Kh k).activeStage_mono (haS'.trans hav))
                    ((Kh k).activeStage_mono ((hvt.trans htσ).trans (hsT k))))
                  (A.point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono hvt)) ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) := by
  obtain ⟨ε₀, hε₀, hG4⟩ := EventData.ObservedHistory.hstopE_body_deep_pc.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F ε C1 C2 Ctime Cball qp Cgrid β Ktr hC2 hDm hacc hm hδlim hβ hβs hK hKg hfamT T r
    hT hr
    ind c hc Kh Tn pT hTc aSeed haT hclock hone hsm seedTrace σ y R hsT has L hRdef hRpos hRr hL
    hsel hgood haS hTnS hroom hradii i hi
  obtain ⟨a₀, T₀, records, ha₀, hpin, hT₀, hOld, hcan, hfin, hW⟩ := hfamT ind c hc Tn pT hTc
    aSeed haT hclock hone hsm seedTrace σ y R hsT has L hRdef hRpos hRr hL hsel hgood haS hTnS
    hroom hradii
  have hQ1 : (1 : ℝ) ≤ max (max (max (Cball r) (Cgrid r T)) 4) 1 := le_max_right _ _
  have hQB : max (max (Cgrid r T) 4) 1 ≤ max (max (max (Cball r) (Cgrid r T)) 4) 1 :=
    max_le_max (max_le_max (le_max_right _ _) le_rfl) le_rfl
  have hCG : Cgrid r T ≤ max (max (max (Cball r) (Cgrid r T)) 4) 1 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_mono hRr (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hca : Tendsto (fun k => c k * (aSeed k : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_)
      ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_div_const
        (two_pos : (0 : ℝ) < 2))
    have h1 := hTc k
    have h2 := hclock k
    have h3 := hone k
    have h4 := hc k
    norm_num at h2
    have h5 : (Tn k : ℝ) ≤ 2 * (aSeed k : ℝ) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 h4.le
    rw [div_le_iff₀ two_pos]
    nlinarith
  have hsc := hscale_eventually_rescale Kh hc (a := fun k => (aSeed k : ℝ))
    (Qb := max (max (max (Cball r) (Cgrid r T)) 4) 1) hQ1 records hδlim hca hRlim hW
  obtain ⟨cn, hcn, hnumF⟩ := crossSlab_numerics (C2' := C2) hC2 hQ1 one_pos
  filter_upwards [hsc, haS T hT, hL.eventually_ge_atTop (4 * (r + 8 * T / cn) + 1),
    hL.eventually_ge_atTop
      (8 * (localPropagationRadius C2 / Real.sqrt (2 * max (max (max (Cball r) (Cgrid r T)) 4) 1))),
    hL.eventually_ge_atTop (2 * T + 2)] with k hsck haSk hL1 hL2 hL3
  intro p' q hq hcross
  have hRk := hRpos k
  have hR1 : (1 : ℝ) ≤ R k := by
    have h := hRr k
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  obtain ⟨ℓ, K, hℓ, hKℓ, hℓr, hKr, hKC, hℓρ, hρL, hnum⟩ :=
    hnumF (R := R k) (L := L k / 2) (D := r) (T := T) hR1 (by linarith) (by linarith)
  have hh : T + 1 ≤ L k / 2 := by linarith
  have hTL : T ≤ (L k / 2) ^ 2 := by nlinarith [mul_le_mul hh hh (by linarith) (by linarith)]
  have hL0 : 0 ≤ L k := by linarith
  have haσ : (aSeed k : ℝ) < σ k := by
    have h := div_pos hT hRk
    linarith
  have hRa : 1 ≤ R k * aSeed k := by nlinarith [hone k]
  have hcs : (Kh k).time (i k).castSucc < (Kh k).time (i k).succ :=
    (Kh k).time_strictMono Fin.castSucc_lt_succ
  have h9 : 9 * Ktr r T * R k ≤ Cgrid r T * R k := mul_le_mul_of_nonneg_right (hKg r T) hRk.le
  filter_upwards [hG4 (Cg := 4) (Cball := Cgrid r T)
    (Qb := max (max (max (Cball r) (Cgrid r T)) 4) 1)
    (ρb := r) hC2
    ((F.tower.history (ind k)).rescale (c k) (hc k)) (Kh k) rfl
    (haT k) (hsm k) (hclock k) (seedTrace k) (ha₀ k) (hpin k) (hsT k) (has k) (y k) (L k) hRk
    (hgood k) hQB (hβ r T) (hβs r T) hT hTL hL0 hRa haσ (hRdef k) hℓ hKℓ hℓr hKr hKC hℓρ hρL hnum
    (hT₀ k) (records k) (hOld k) (hcan k) hDm hacc hm hsck (hfin k) (i k) (hi k) p' q hq hcross,
    Ioo_mem_nhdsLT hcs] with t hst hti
  intro hTRt
  have hth : t ≤ (Kh k).horizon := hti.2.le.trans ((hi k) ▸ (σ k).2.2)
  refine hst (fun z hz => ((Kh k).metricScalar_le_on_ball_of_isTracedRegion (i k) p' hRk (hK r T) hti.1 hti.2 hth
    hTRt z hz).trans h9) ?_
  intro tt h1 h2 a h3 hat h4 z' hP A j hj w haw hwt hw
  exact ((Kh k).gridAt_of_isTracedRegion (i k) p' hRk (hK r T) hti.1 hti.2 hTRt tt h1 h2 a h3 hat h4
    z' hP A j hj w haw hwt hw).trans (h9.trans (mul_le_mul_of_nonneg_right hCG hRk.le))

end DifferentialGeometry.RicciFlow.LongTime

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CrossSlabProtection

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_heq_stageAt (H : ObservedHistory.{u}) {τ : Icc (0 : ℝ) H.horizon}
    {k : Fin (H.eventCount + 1)} (hk : H.activeStage τ = k) (w : (H.stage k).Carrier) :
    ∃ w' : (H.stageAt τ).Carrier, HEq w' w := by
  subst hk
  exact ⟨w, HEq.rfl⟩

theorem exists_heq_stage (H : ObservedHistory.{u}) {τ : Icc (0 : ℝ) H.horizon}
    {k : Fin (H.eventCount + 1)} (hk : H.activeStage τ = k) (w : (H.stageAt τ).Carrier) :
    ∃ w' : (H.stage k).Carrier, HEq w w' := by
  subst hk
  exact ⟨w, HEq.rfl⟩

theorem transport_at_stage (H : ObservedHistory.{u}) {Tn aSeed : Icc (0 : ℝ) H.horizon}
    (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {τ : Icc (0 : ℝ) H.horizon} (haτ : aSeed ≤ τ) (hτT : τ ≤ Tn) {k : Fin (H.eventCount + 1)}
    (hk : H.activeStage τ = k) {s : ℝ} (hs : (τ : ℝ) = s) (w : (H.stageAt τ).Carrier)
    (w' : (H.stage k).Carrier) (hw : HEq w w') (h1 : H.activeStage aSeed ≤ k)
    (h2 : k ≤ H.activeStage Tn) :
    riemannianEDistOf (H.stageMetric (H.activeStage τ) τ)
        (seedTrace.point (H.activeStage τ) (H.activeStage_mono haτ) (H.activeStage_mono hτT)) w =
      riemannianEDistOf (H.stageMetric k s) (seedTrace.point k h1 h2) w' ∧
    metricScalarAt (H.stageMetric (H.activeStage τ) τ) w =
      metricScalarAt (H.stageMetric k s) w' ∧
    ∀ (c : (H.stageAt τ).Carrier) (c' : (H.stage k).Carrier), HEq c c' → ∀ ρ : ℝ,
      (w ∈ riemannianBallOf (H.stageMetric (H.activeStage τ) τ) c ρ ↔
        w' ∈ riemannianBallOf (H.stageMetric k s) c' ρ) := by
  subst hk
  subst hs
  obtain rfl := eq_of_heq hw
  refine ⟨rfl, rfl, fun c c' hc ρ => ?_⟩
  obtain rfl := eq_of_heq hc
  exact Iff.rfl

theorem hstopE_body_of_firstExit :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg Cball Qb T K ℓ ρb : ℝ} (_ : 0 ≤ C2')
    (H : ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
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
    (_ : max (max Cball Cg) 1 ≤ Qb) (_ : 2 * Ctime' * Qb * T ≤ 1) (_ : 0 < T)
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
    (_ : (H.event i).RegularCrossing p' q')
    (_ : ∀ᶠ t in 𝓝[<] H.time i.succ,
      ∀ z ∈ riemannianBallOf ((H.event i).incoming.flow.metric t) p' (ρb / Real.sqrt R),
        metricScalarAt ((H.event i).incoming.flow.metric t) z ≤ Cball * R),
    ∀ᶠ t in 𝓝[<] H.time i.succ,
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
  intro eps C1' C2' Ctime' Cg Cball Qb T K ℓ ρb hC2 H Tn aSeed σ haT pT r hsmall hclock seedTrace
    a₀ ha₀ hpin hsT has y R L hR hgood hQb hstep hT hTL hL hRa haσ hRy hℓ hKℓ hℓr hKr hKC hℓρ hρL
    hnum q T₀ hT₀ records hOld hcan hDm hacc hm hscale hfin i hσi p' q' hyq hcross hball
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
    exact le_antisymm
      (H.time_strictMono.le_iff_le.mp ((H.activeStage_time_le σ).trans_eq hσi))
      (H.le_activeStage σ i.succ (le_of_eq hσi.symm))
  have hiT : H.time i.succ ≤ (Tn : ℝ) := by
    rw [← hσi]
    exact hsT
  have h2i : i.succ ≤ H.activeStage Tn := H.le_activeStage Tn i.succ hiT
  have h1i : H.activeStage aSeed ≤ i.castSucc := by
    rw [Fin.le_castSucc_iff]
    exact H.time_strictMono.lt_iff_lt.mp
      ((H.activeStage_time_le aSeed).trans_lt (haσ.trans_eq hσi))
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
    exact hseedO.trans_lt ((le_max_left _ _).trans_lt
      ((lt_div_iff₀ two_pos).2 (by simpa only [mul_comm] using hscI b))))
  have hqprot := hprot i hiT₀ q' (fun b => by
    rw [hqS]
    have hQR : R ≤ Qb * R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ1 hR.le
    have hQR0 : 0 ≤ Qb * R := hR.le.trans hQR
    exact hQR.trans_lt ((le_mul_of_one_le_left hQR0 one_le_two).trans_lt
      ((le_max_right _ _).trans_lt
        ((lt_div_iff₀ two_pos).2 (by simpa only [mul_comm] using hscI b)))))
  have hLpos : 0 < L := by
    by_contra hn
    have hL0 : L = 0 := (not_lt.mp hn).antisymm hL
    have hTL0 : T ≤ 0 := by
      simpa only [hL0, zero_div, zero_pow two_ne_zero] using hTL
    exact (not_le_of_gt hT) hTL0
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
  filter_upwards [hshift, hball, Ioo_mem_nhdsLT (show max (H.time i.castSucc)
      ((σ : ℝ) - 3 / 4 * (L ^ 2 / R)) < H.time i.succ from max_lt hcs
        ((sub_lt_self _ (mul_pos (by norm_num) hLR)).trans_eq hσi))]
    with t hsh hbt hti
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
  have hstart : (σ : ℝ) - L ^ 2 / R ≤ (tt : ℝ) - (L / 2) ^ 2 / R := by
    rw [htt', hq4]
    calc
      (σ : ℝ) - L ^ 2 / R =
          ((σ : ℝ) - 3 / 4 * (L ^ 2 / R)) - 1 / 4 * (L ^ 2 / R) := by ring
      _ ≤ t - 1 / 4 * (L ^ 2 / R) := sub_le_sub_right ht2.le _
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
    refine hgood w haw (hwt.trans htσ) (hstart.trans hwL) z (hz.trans ?_) hRz
    exact (add_le_add hdy le_rfl).trans (le_of_eq (hsum _))
  have hσl : H.activeStage tt < Fin.last H.eventCount := he ▸ Fin.castSucc_lt_last i
  have hTR : T / R ≤ (L / 2) ^ 2 / R := (div_le_div_iff_of_pos_right hR).2 hTL
  have haL : (tt : ℝ) - (L / 2) ^ 2 / R ≤ a := by
    rw [htt']
    exact (sub_le_sub_left hTR t).trans hlo
  have hdepth : (tt : ℝ) - a ≤ T / R := by
    rw [htt']
    exact sub_le_comm.mp hlo
  have haS'' : (aSeed : ℝ) ≤ a := haS'
  have hRa' : 1 ≤ R * a := hRa.trans (mul_le_mul_of_nonneg_left haS'' hR.le)
  obtain ⟨zc, hzc⟩ := H.exists_heq_stage he z'
  have hzball := hP zc hzc
  obtain ⟨-, hRzeq, hballeq⟩ := H.transport_at_stage haT seedTrace haStt httT he htt z' zc
    hzc h1i h2c
  have hzy : z' ∈ riemannianBallOf (H.stageMetric (H.activeStage tt) tt) y'
      (ρb / Real.sqrt R) := by
    rw [hballeq y' p' hy' (ρb / Real.sqrt R), stageMetric_castSucc_apply]
    exact hzball
  have hz' : metricScalarAt (H.stageMetric (H.activeStage tt) tt) z' ≤ Cball * R := by
    rw [hRzeq, stageMetric_castSucc_apply]
    exact hbt zc hzball
  have hdfin : riemannianEDistOf (H.stageMetric (H.activeStage tt) tt)
      (seedTrace.point (H.activeStage tt) (H.activeStage_mono haStt) (H.activeStage_mono httT))
      y' ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hdy
  have hprotC := hprotC_of_ceiling H haT hsmall hclock seedTrace httT haStt y' (L / 2) hR
    (div_pos hLpos two_pos).le hgood' hQb hstep haS' hat hσl haL hdepth hz' A records hDm hnc
    (fun e he' b hlt => hscale e he' b (lt_of_le_of_lt haS'' hlt))
  have hres := hstop_of_firstExit hC2 H haT hsmall hclock seedTrace ha₀ hpin httT haStt y'
    (L / 2) hR hgood' hQb hstep haS' hat hσl haL hdepth hRa' hz' A hℓ hKℓ hℓr hKr hKC hℓρ hρL
    (hT₀.trans haS'') records hOld hcan (hacc.trans (min_le_right _ _)) hDm hprotC hzy hdfin hnum
    v hav hvt
  exact hres.trans ((add_le_add hdy le_rfl).trans (le_of_eq (hsum _)))

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

module

public import DifferentialGeometry.Analysis.Estimates.ENNReal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FrameSlotSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TailShift

public section
section x_descaf_design_110_17


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem birth_of_Nf {Nf Cb Q s : ℝ} (hCb : 0 < Cb) (hNf : 1 / Cb ≤ Nf) (hQ : 0 < Q)
    (h : Nf * Q ≤ s) : Q ≤ Cb * s := by
  have h1 : 1 ≤ Cb * Nf := by
    have := mul_le_mul_of_nonneg_left hNf hCb.le
    rwa [mul_one_div_cancel hCb.ne'] at this
  have h2 := mul_le_mul_of_nonneg_left h hCb.le
  nlinarith [mul_le_mul_of_nonneg_right h1 hQ.le]

theorem scalarMismatch {c Nf Q s S : ℝ} (hc : 0 < c) (hNf : 2 / c ≤ Nf) (hQ : 0 < Q)
    (hb : Nf * Q ≤ s) (hlow : c * s ≤ S) (hS : S < 2 * Q) : False := by
  have h2 : 2 ≤ c * Nf := by
    have := mul_le_mul_of_nonneg_left hNf hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have h3 := mul_le_mul_of_nonneg_left hb hc.le
  nlinarith [mul_le_mul_of_nonneg_right h2 hQ.le]

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.r4HnotC_core (Ctime : ℝ≥0) :
    ∃ (Nf ζ Rn δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ), (∀ n, 0 < Nf n) ∧ (∀ n, 0 < ζ n) ∧ (∀ n, 0 < δ₀ n) ∧
    ∀ {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} (t : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
      (y' : ∀ n, ((K n).toHistory.stageAt (t n)).Carrier) {Q Tn : ℕ → ℝ},
      (∀ n, 0 < Q n) → (∀ n, (t n : ℝ) ≤ Tn n) →
      (∀ n, metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (t n))
        (t n)) (y' n) < 2 * Q n) →
      (∀ n (i : Fin (K n).eventCount),
        ((K n).toHistory.event i).incoming.DerivativeBoundBefore Ctime (Q n)
          (min ((K n).time i.succ) (Tn n))) →
    ∀ {qK : ℕ → Surgery.Topology.CutoffParameters} {T₀K : ℕ → ℝ}
      {recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n)}
      {pF : ℕ → Surgery.Topology.CutoffParameters} {a₀K : ℕ → ℝ},
      (∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (pF n)) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n, (qK n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (qK n).modelRadius) →
      (∀ n, m₀ n ≤ (qK n).modelOrder) →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀K n) x ∧
        -3 / a₀K n ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ (n : ℕ) i hi b, Nf n * Q n ≤ ((recordsK n i hi).static b).neck.scale) →
      (∀ (n : ℕ) i hi b, 1 ≤ a₀K n * ((recordsK n i hi).static b).neck.scale) →
      pointwiseCapWindowAvoidanceResidual K t y' qK T₀K recordsK := by
  have h1 := fun n : ℕ => Surgery.Topology.RetainedCoreHistory.capWindow_trace_localDt_theta.{u} (1 - 1 / ((n : ℝ) + 2))
    (by linarith [Surgery.Topology.RetainedCoreHistory.half_le_thetaCap n]) (Surgery.Topology.RetainedCoreHistory.thetaCap_lt_one n)
  choose c C' hc hC' hall using h1
  choose Cb hCb hD using fun n => hall n Ctime
  choose Rw hRw m₀ hm₀ ζ δ₀ hζ hζ2 hδ h4 using fun n : ℕ => hD n ((n : ℝ) + 1) (by positivity)
  refine ⟨fun n => max 1 (max (1 / Cb n) (2 / c n)), ζ, Rw, δ₀, m₀,
    fun n => lt_of_lt_of_le one_pos (le_max_left _ _), hζ, hδ, ?_⟩
  intro K t y' Q Tn hQ htT hscal hslab qK T₀K recordsK pF a₀K recordsF hcanK hacc hrad hord hHI
    hδF hbirth hbirthA n jn hjt htj yG hyG
  refine (K n).not_capWindowPoint_prefix_of_late jn.castSucc (recordsK n) yG ?_
  rintro ⟨i, hi, hl, A, b, x, hx, hxn, hage⟩
  have hq : 0 < ((recordsK n i hi).static b).neck.scale :=
    ((recordsK n i hi).static b).neck.scale_pos
  have hNf1 : 1 / Cb n ≤ max 1 (max (1 / Cb n) (2 / c n)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hNf2 : 2 / c n ≤ max 1 (max (1 / Cb n) (2 / c n)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hbirth' : Q n ≤ Cb n * ((recordsK n i hi).static b).neck.scale :=
    birth_of_Nf (hCb n) hNf1 (hQ n) (hbirth n i hi b)
  have hEv : (K n).EventSlabsDerivative Ctime (Q n) jn.castSucc := by
    intro j' hj'
    have hle : (K n).time j'.succ ≤ (K n).time jn.castSucc :=
      (K n).time_strictMono.monotone (Fin.castSucc_lt_iff_succ_le.mp hj')
    have hmin : (K n).time j'.succ ≤ Tn n := (hle.trans hjt.le).trans (htT n)
    have := hslab n j'
    rwa [min_eq_left hmin] at this
  have hcur : ((K n).toHistory.event jn).incoming.DerivativeBoundBefore Ctime (Q n) (t n) :=
    ((K n).toHistory.event jn).incoming.derivativeBoundBefore_mono (le_min htj.le (htT n))
      (hslab n jn)
  have hlow := (h4 n (K n) (recordsK n) (hcanK n) (hrad n) (hord n) (hacc n) (recordsF n) (δ₀ n)
    (hδF n) le_rfl (Q n) (a₀K n) (1 - 1 / ((n : ℝ) + 2)) (hQ n) le_rfl (fun x => (hHI n x).1)
    (fun x => (hHI n x).2) jn.castSucc ((K n).time jn.succ) ((K n).toHistory.event jn).incoming
    ((K n).event_initial jn) hEv (t n) hjt htj hcur i hi hl yG A b x hx hage hxn hbirth'
    (hbirthA n i hi b)).1
  have hact : (K n).toHistory.activeStage (t n) = jn.castSucc :=
    (K n).activeStage_eq_of_mem_slab jn (t n) hjt.le htj
  have hsc := (K n).scalar_of_incoming jn hact.symm (t n : ℝ) yG (y' n) hyG
  refine scalarMismatch (hc n) hNf2 (hQ n) (hbirth n i hi b) hlow ?_
  rw [← hsc]
  exact hscal n

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_17


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem r4Slot_of_engine {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε C1 C2 : ℝ} {Ctime : ℝ≥0} (hC2 : 0 ≤ C2)
    (q : Surgery.Topology.CutoffParameters) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (recQ : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrecent : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply recQ)
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((recQ n i).static b).neck.scale)
    (hTD : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (hpinK : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ)
      (i' : Fin ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.eventCount),
      Perelman.PhiAlmostNonnegative
        (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.event i').incoming.flow
        (Ico (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.time i'.castSucc)
          (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.time i'.succ) ∩
          Ici (1 / 2)) phi)
    :
    ∃ Θ' : ℕ → ℝ, R4Slot F q ε C1 C2 Ctime Θ' := by
  obtain ⟨Nf, ζ, Rn, δ₀, m₀, hNf, hζ, hδ₀, hcore⟩ := Surgery.Topology.RetainedCoreHistory.r4HnotC_core.{u} Ctime
  obtain ⟨a₀, ha₀, hHI⟩ := exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
  obtain ⟨Θ, hΘ⟩ := exists_cutoff_records_of_seed_threshold recQ hrecent hanti hδq hfine ha₀ hHI
    Nf (fun n => min (ζ n) (1 / ((n : ℝ) + 1))) (fun n => max (Rn n) ((n : ℝ) + 1))
    (fun n => min (δ₀ n) (1 / ((n : ℝ) + 1))) (fun n => max (m₀ n) (n + 2))
    (fun n => lt_min (hζ n) (by positivity)) (fun n => lt_min (hδ₀ n) (by positivity))
  refine ⟨fun k => 2 * Θ k, ?_⟩
  intro Aseed ind c hc Kh Tn pT hTc aSeed haT hclock hone hsm hTn2 seedTrace σ y R hsT has L hRdef
    hRpos hRr hL hsel hgood haS hTnS hroom hradii hgateP hceil i hi pm t y' hat hts hy' hcross
    hslab hclose hcompR hcmp hcmpL hgood' hΘ'
  have hTnc : ∀ n, 0 ≤ c n * (Tn n : ℝ) := fun n => mul_nonneg (hc n).le (Tn n).2.1
  have h2c : ∀ n, 2 * c n < c n * (Tn n : ℝ) := fun n => by
    have := hTn2 n
    nlinarith [hc n]
  have hΘc : ∀ n, Θ n ≤ c n * (aSeed n : ℝ) := fun n => by
    have h1 := hΘ' n
    have h2 := hTn2 n
    have h3 := hclock n
    nlinarith [hc n, mul_pos (hc n) (sub_pos.2 h2)]
  have hRρ : ∀ n, R n ≤ c n * (q.neckRadius (c n * (Tn n : ℝ)) ^ 2)⁻¹ := fun n => by
    have := hceil n
    rwa [Surgery.Topology.RetainedCoreHistory.neckRadius_rescale_inv_sq (hc n) q (Tn n)] at this
  have hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      (aSeed n : ℝ) ≤ ((Tn n : ℝ) - 1 ^ 2 / 2 + L n ^ 2 / R n) - T / R n := by
    intro T hT
    filter_upwards [hL.eventually_ge_atTop (max T 1)] with n hn
    have hLT : T ≤ L n := (le_max_left _ _).trans hn
    have hL1 : 1 ≤ L n := (le_max_right _ _).trans hn
    have hLL : T ≤ L n ^ 2 := by nlinarith
    have hnn : 0 ≤ (L n ^ 2 - T) / R n := div_nonneg (by linarith) (hRpos n).le
    have : L n ^ 2 / R n - T / R n = (L n ^ 2 - T) / R n := by ring
    have h3 := hclock n
    linarith
  obtain ⟨p, recKHo, hacc, hrad, hord, hcan, hδ, hbirth, hbirthA, hHIk, -, -⟩ :=
    hΘ (fun n => c n * (aSeed n : ℝ)) hΘc ind c (fun n => (Tn n : ℝ) - 1 ^ 2 / 2 + L n ^ 2 / R n)
      L R (fun n => (Tn n : ℝ)) (fun n => c n * (Tn n : ℝ)) (fun n => (aSeed n : ℝ)) hc
      (fun n => rfl) hTnc h2c hclock hone (fun n => le_rfl) (fun n => le_of_eq (by ring)) hRr hRρ
      hwin
  have hT0eq : ∀ n, max 1 (c n * (aSeed n : ℝ) / c n) = (aSeed n : ℝ) := fun n =>
    DifferentialGeometry.Analysis.Estimates.max_one_mul_div_cancel (hc n) (hone n)
  have hcanK : ∀ n i hi b, (((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n)
      i hi).static b).hasCanonicalWindow := fun n =>
    (F.tower.history (ind n)).hcanK_rescale (hc n) (recKHo n) (hcan n)
  have hQpos : ∀ n, 0 < ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ := fun n =>
    lt_of_lt_of_le (hRpos n) (hceil n)
  have hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) *
      max ((n : ℝ) + 1) (((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹) ≤
      (((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi).static b
        ).neck.scale := fun n i hi b =>
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_trans (by positivity) (le_max_left _ _))) (hbirth n i hi b)
  have hNfQ : ∀ (n : ℕ) i hi b, Nf n *
      ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ ≤
      (((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi).static b
        ).neck.scale := fun n i hi b =>
    le_trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (hQpos n).le
      (le_trans (by positivity) (le_max_left _ _))) (hbirth n i hi b)
  have hslabT : ∀ n (i : Fin ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount),
      ((((F.tower.history (ind n)).rescale (c n) (hc n)).toHistory.event i).incoming
        ).DerivativeBoundBefore Ctime
        (((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹)
        (min (((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ) (Tn n : ℝ)) :=
    fun n i => hslabK_of_tds hanti hTD ind c hc (fun n => (Tn n : ℝ)) n i
  have haccN : ∀ n : ℕ, ((p n).rescale (c n) (hc n)).modelAccuracy ≤ 1 / ((n : ℝ) + 1) :=
    fun n => (hacc n).trans (min_le_right _ _)
  have hradN : ∀ n : ℕ, (n : ℝ) + 1 ≤ ((p n).rescale (c n) (hc n)).modelRadius :=
    fun n => (le_max_right _ _).trans (hrad n)
  have hordN : ∀ n : ℕ, n + 2 ≤ ((p n).rescale (c n) (hc n)).modelOrder :=
    fun n => (le_max_right _ _).trans (hord n)
  have hQ2 : ∀ n, metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (t n)) (t n)) (y' n) <
      2 * ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ := fun n =>
    lt_of_lt_of_le (hcmp n) (mul_le_mul_of_nonneg_left (hceil n) zero_le_two)
  have h3 := hcore (K := fun n => (F.tower.history (ind n)).rescale (c n) (hc n)) t y'
    (Q := fun n => ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹)
    (Tn := fun n => (Tn n : ℝ)) hQpos (fun n => Subtype.coe_le_coe.mpr ((hts n).trans (hsT n)))
    hQ2 hslabT
    (qK := fun n => (p n).rescale (c n) (hc n))
    (T₀K := fun n => max 1 (c n * (aSeed n : ℝ) / c n))
    (recordsK := fun n i hi =>
      (F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi)
    (pF := fun n => q.rescale (c n) (hc n)) (a₀K := fun n => a₀ / c n)
    (fun n i => (recQ (ind n) i).rescale (c n) (hc n)) hcanK
    (fun n => (hacc n).trans (min_le_left _ _)) (fun n => (le_max_left _ _).trans (hrad n))
    (fun n => (le_max_left _ _).trans (hord n))
    hHIk (fun n i hi => (hδ n i hi).trans (min_le_left _ _)) hNfQ hbirthA
  have hfinK : ∀ n, riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (t n)) (t n))
      ((seedTrace n).point ((Kh n).activeStage (t n)) ((Kh n).activeStage_mono (hat n))
        ((Kh n).activeStage_mono ((hts n).trans (hsT n)))) (y' n) ≠ ⊤ := fun n =>
    DifferentialGeometry.Analysis.Estimates.ne_top_of_le_add_of_add_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hcompR n) (hgateP n)
  have hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (j : Fin ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount)
        (hj : max 1 (c n * (aSeed n : ℝ) / c n) ≤
          ((F.tower.history (ind n)).rescale (c n) (hc n)).time j.succ) b,
        (σ n : ℝ) - T / R n < ((F.tower.history (ind n)).rescale (c n) (hc n)).time j.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) <
          (((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) j hj).static b
            ).neck.scale := by
    intro T _ C _
    obtain ⟨N, hN⟩ := sepBound hRr C
    filter_upwards [eventually_ge_atTop N] with n hn j hj b _
    refine hN n hn _ ?_
    have h1 := hscaleK n j hj b
    have h2 : R n ≤ max ((n : ℝ) + 1) (((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹) :=
      (hceil n).trans (le_max_right _ _)
    exact le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
  have hT₀K : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      max 1 (c n * (aSeed n : ℝ) / c n) ≤ (σ n : ℝ) - T / R n := by
    intro T hT
    filter_upwards [haS T hT] with n hn
    rw [hT0eq n]
    exact hn
  have hT₀X : ∀ᶠ n in atTop,
      max 1 (c n * (aSeed n : ℝ) / c n) ≤ (t n : ℝ) - (1 / 100 : ℝ) ^ 2 := by
    filter_upwards [hTnS 1 one_pos] with n hn
    rw [hT0eq n]
    have h1 := hclose n
    have h2 := hclock n
    have h3 : (1 : ℝ) / R n = 1 / R n := rfl
    nlinarith [h1, h2, hn]
  exact traced_region_and_depth_extendable_of_center_scalar (K := fun n => (F.tower.history (ind n)).rescale (c n) (hc n))
    (Ctime := Ctime) (ε := ε) (C1 := C1) (C2 := C2) hC2
    (qK := fun n => (p n).rescale (c n) (hc n))
    (T₀K := fun n => max 1 (c n * (aSeed n : ℝ) / c n))
    (recordsK := fun n i hi =>
      (F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi)
    hcanK haccN hradN hordN (pF := fun n => q.rescale (c n) (hc n))
    (fun n i => (recQ (ind n) i).rescale (c n) (hc n))
    (fun n i hi => (hδ n i hi).trans (min_le_right _ _)) hphi
    (Q := fun n => ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹)
    (a₀K := fun n => a₀ / c n) hHIk hscaleK (Filter.Eventually.of_forall hbirthA)
    (fun n i t ht x => hpinK ind c hc n i t ⟨ht.1, (by norm_num : (1 / 2 : ℝ) ≤ 1).trans
      ((le_max_left _ _).trans ht.2)⟩ x)
    Tn aSeed haT pT seedTrace hslabT hclock hone hsm σ t y' hsT hat hts hRpos hRr hL i hslab hclose
    hcmp hcmpL hTnS hgood' hfinK hsep hT₀K (fun n => div_pos ha₀ (hc n)) hT₀X h3

end DifferentialGeometry.RicciFlow.LongTime

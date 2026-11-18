module

public import DifferentialGeometry.Analysis.Estimates.ENNReal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FrameSlotSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarMismatchExclusion

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem r4Slot_of_engine {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε C1 C2 : ℝ} {Ctime : ℝ≥0} (hC2 : 0 ≤ C2)
    (q : CutoffParameters) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (recQ : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrecent : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply recQ)
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          GeometricCutoffRecord (F.tower.history n).toHistory i p,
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
  obtain ⟨Nf, ζ, Rn, δ₀, m₀, hNf, hζ, hδ₀, hcore⟩ := RetainedCoreHistory.r4HnotC_core.{u} Ctime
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
    rwa [RetainedCoreHistory.neckRadius_rescale_inv_sq (hc n) q (Tn n)] at this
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
    intro T _ C hC
    obtain ⟨N, hN⟩ := sepBound hRr C hC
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

end DifferentialGeometry.RicciFlow.Surgery.Topology

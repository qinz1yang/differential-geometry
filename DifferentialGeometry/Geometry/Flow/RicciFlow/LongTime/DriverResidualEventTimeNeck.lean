module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeDerivativeRetainedEventWindowDriverResidualUniformRates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualEventTimeNeckDefinitions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThresholdSeedDriverResidualSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExtendedDriverResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowEventSlabConstants
public import DifferentialGeometry.Analysis.Calculus.LinearGrowth

@[expose] public section


noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (DepthExtendable)
def thetaJ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : Surgery.Topology.CutoffParameters} (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (hδq : Tendsto q.delta atTop (𝓝 0))
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) (Ctd : ℝ≥0) : ℕ → ℝ :=
  Classical.choose (exists_cutoff_records_of_seed_threshold records hrcs hanti hδq hfine ha₀ hHI
    (hnotNf.{u} hε hε' Ctd) (hnotζ.{u} hε hε' Ctd) (hnotRn.{u} hε hε' Ctd)
    (hnotδ.{u} hε hε' Ctd) (hnotm.{u} hε hε' Ctd)
    (hnotPack_spec.{u} hε hε' Ctd).2.1 (hnotPack_spec.{u} hε hε' Ctd).2.2.2.2.2.1)

theorem timeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation_of_timeDerivativeDriverResidualEstimate {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} {a₀ : ℝ} (h : DrvResE4 F q records ε C1 C2 Ctime T₀ Qt a₀) :
    extendedTimeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation F q records ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, θ₀, hθ₀, hθ⟩ :=
    h A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt
  exact ⟨θ₀, hθ₀, hθ⟩

theorem timeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndEventTimeNeckSeparation_of_timeDerivativeDriverResidualEstimateWithCurvatureLowerBound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q} {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (h : truncatedDriverResidualWithScalarLowerBoundAndRescaledHighScalarCapWindow F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀) :
    extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndEventTimeNeckSeparation F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, θ₀, hθ₀, hθ⟩ :=
    h A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt
  exact ⟨θ₀, hθ₀, hθ⟩

theorem timeDerivativeDriverResidualEstimateWithCurvatureLowerBound_of_eventTimeNeckSeparation {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q} {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hε : 0 < εb) (hε' : εb < 1 / 11)
    (hC1 : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} εb ≤ C1b)
    (hC2' : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} εb ≤ C2b)
    (hCt : DifferentialGeometry.RicciFlow.LongTime.ctSeq.{u} εb ≤ Ctimeb) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (ha₀ : 0 < a₀)
    (hHI0 : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hT : ∀ n, thetaJ.{u} records hrcs hanti hδq hfine ha₀ hHI0 hε hε' Ctime n ≤ T₀ n)
    (h : extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndEventTimeNeckSeparation F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    truncatedDriverResidualWithScalarLowerBoundAndRescaledHighScalarCapWindow F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀ := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨θ₀, hθ₀, hθ⟩ := h A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  have hTno : ∀ k, (Tno k : ℝ) = c k * (Tn k : ℝ) := fun k => by
    have : (Tn k : ℝ) = (Tno k : ℝ) / c k := rfl
    rw [this]; field_simp [(hc k).ne']
  have hTno0 : ∀ k, 0 ≤ (Tno k : ℝ) := fun k => (Tno k).2.1
  have h2c : ∀ k, 2 * c k < (Tno k : ℝ) := fun k => h2r k
  have hρK : ∀ k, ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹ =
      c k * (q.neckRadius (Tno k : ℝ) ^ 2)⁻¹ := fun k => by
    rw [hTno k]; exact Surgery.Topology.RetainedCoreHistory.neckRadius_rescale_inv_sq (hc k) q (Tn k : ℝ)
  have hRρ' : ∀ k, R k ≤ c k * (q.neckRadius (Tno k : ℝ) ^ 2)⁻¹ := fun k => by
    rw [← hρK k]; exact hRρ k
  have hspec := hnotPack_spec.{u} hε hε' Ctime
  have hspec5 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (hnotPackEx.{u} hε hε' Ctime)))))
  obtain ⟨-, -, -, -, -, -, -, -, hprod⟩ := hspec5
  have hsup := Classical.choose_spec (exists_cutoff_records_of_seed_threshold records hrcs hanti hδq hfine
    ha₀ hHI0 (hnotNf.{u} hε hε' Ctime) (hnotζ.{u} hε hε' Ctime)
    (hnotRn.{u} hε hε' Ctime) (hnotδ.{u} hε hε' Ctime) (hnotm.{u} hε hε' Ctime)
    hspec.2.1 hspec.2.2.2.2.2.1) T₀ hT ind c (fun k => (σ k : ℝ)) L R (fun k => (Tn k : ℝ))
    (fun k => (Tno k : ℝ)) (fun k => (aSeed k : ℝ)) hc hTno hTno0 h2c hclock h1 hlate hroom hRr
    hRρ' hwin
  obtain ⟨p, recKHo, haccK, hradK, hordK, hcanH, hδK, hbirthK, hbirthAK, hHIK, hT0X, htail⟩ := hsup
  let qK : ℕ → Surgery.Topology.CutoffParameters := fun n => (p n).rescale (c n) (hc n)
  let T₀K : ℕ → ℝ := fun n => max 1 (c n * (aSeed n : ℝ) / c n)
  let recK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n) :=
    fun n i hi => (F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi
  have hcanK : ∀ n i hi b, ((recK n i hi).static b).hasCanonicalWindow :=
    fun n i hi b => (F.tower.history (ind n)).hcanK_rescale (hc n) (recKHo n) (hcanH n)
      i hi b
  have ha₀K : ∀ n, 0 < a₀ / c n := fun n => div_pos ha₀ (hc n)
  have hslabK := hslabK_of_tds hanti hder ind c hc (fun n => (Tn n : ℝ))
  have hQp : ∀ n : ℕ,
      0 < ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ := fun n =>
    inv_pos.mpr (pow_pos ((q.rescale (c n) (hc n)).neckRadius_pos _ (Tn n).2.1) 2)
  have hn1 : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) + 1 := fun n => by positivity
  have hscale : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1)
      ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ ≤
      ((recK n i hi).static b).neck.scale := fun n i hi b =>
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ((hn1 n).trans (le_max_left _ _))).trans (hbirthK n i hi b)
  have hbirthA : ∀ᶠ n in atTop, ∀ i hi b,
      1 ≤ a₀ / c n * ((recK n i hi).static b).neck.scale :=
    Filter.Eventually.of_forall fun n i hi b => hbirthAK n i hi b
  have hJ2 : capWindowAvoidanceResidual K σ y qK T₀K recK (fun n => a₀ / c n) := by
    refine ⟨ha₀K, fun n => ?_, hT0X, ?_⟩
    · have := (hspec.2.2.2.2.1 n).trans (hradK n)
      change DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (p n).modelRadius
      linarith
    · intro j hjt htj yG hyG
      have hD1 : ∀ n, (K n).EventSlabsDerivative Ctime
          ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ (j n).castSucc :=
        fun n i hi => by
        have hle : i.succ ≤ (j n).castSucc := Fin.castSucc_lt_iff_succ_le.mp hi
        have ht : (K n).time i.succ ≤ (Tn n : ℝ) :=
          (((K n).toHistory.time_strictMono.monotone hle).trans (hjt n).le).trans
            (Subtype.coe_le_coe.mpr (hsT n))
        exact ((K n).toHistory.event i).incoming.derivativeBoundBefore_mono (le_min le_rfl ht)
          (hslabK n i)
      have hD2 : ∀ n, (((K n).toHistory.event (j n)).incoming).DerivativeBoundBefore Ctime
          ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ (σ n) := fun n =>
        ((K n).toHistory.event (j n)).incoming.derivativeBoundBefore_mono
          (le_min (htj n).le (Subtype.coe_le_coe.mpr (hsT n))) (hslabK n (j n))
      refine Surgery.Topology.RetainedCoreHistory.hnot_prefix_of_hnotK (t := fun n => (σ n : ℝ))
        (θ := fun n => 1 - 1 / ((n : ℝ) + 2)) (D := fun n => (n : ℝ) + 1) j recK yG
        (fun _ => le_rfl) (fun _ => le_rfl) ?_
      exact hprod hC1 hC2' hCt σ hjt htj
        (Q := fun n => ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹) (T₀ := T₀K)
        (p := qK) (pF := fun n => q.rescale (c n) (hc n)) (recordsK := recK)
        (fun n i => (records (ind n) i).rescale (c n) (hc n)) (a₀ := fun n => a₀ / c n)
        hHIK hcanK hδK haccK hradK hordK hQp hD1 hD2
        (fun n i hi b _ _ =>
          (mul_le_mul (le_max_right _ _) (le_max_right _ _) (hQp n).le
            ((hn1 n).trans (le_max_left _ _))).trans (hbirthK n i hi b))
        (fun n i hi b _ _ => hbirthAK n i hi b) y hyG hsel
  obtain ⟨Phi, hPhi, hP⟩ := hpinch_of_initial.{u} (A := (1 : ℝ)) one_pos
  have hrecF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (q.rescale (c n) (hc n)) :=
    fun n i => (records (ind n) i).rescale (c n) (hc n)
  have hpinchK := (hP K (fun n => q.rescale (c n) (hc n)) hrecF (fun n => a₀ / c n) T₀K ha₀K
    (fun n => by
      have := le_max_left 1 (c n * (aSeed n : ℝ) / c n)
      have := ha₀K n
      change (1 : ℝ) ≤ a₀ / c n + max 1 (c n * (aSeed n : ℝ) / c n)
      linarith) hHIK).1
  have hfinK : ∀ n, riemannianEDistOf ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (σ n)) (σ n))
      ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
        ((K n).toHistory.activeStage_mono (has n)) ((K n).toHistory.activeStage_mono (hsT n)))
      (y n) ≠ ⊤ := fun n => ne_top_of_lt (hball n)
  have hhalf := EventData.ObservedHistory.hhalf_of_room_one σ Tn R L hRpos hroom
  have hacc : ∀ n : ℕ, (qK n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) := fun n =>
    (haccK n).trans (hspec.2.2.1 n)
  have hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (qK n).modelRadius := fun n =>
    (hspec.2.2.2.1 n).trans (hradK n)
  have hord : ∀ n : ℕ, n + 2 ≤ (qK n).modelOrder := fun n =>
    (hspec.2.2.2.2.2.2.2 n).trans (hordK n)
  have hJ : rescaledHighScalarCapWindowResidual K σ y R qK T₀K :=
    rescaled_high_scalar_cap_window_residual_of_cap_window_avoidance (Cg := Cg) (ε := ε) (C1 := C1) (C2 := C2) hC2 hcanK hacc hrad hord htail
      (fun n i => (records (ind n) i).rescale (c n) (hc n))
      (fun n i hi => (hδK n i hi).trans (hspec.2.2.2.2.2.2.1 n)) hPhi hHIK hscale hbirthA
      hpinchK Tn aSeed haT hsT has pT seedTrace (fun n i => hslabK n i) hclock h1 hsm hhalf hL
      hgood hRdef hRpos hRr hfinK hJ2
  have hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) < ((recK n i hi).static b).neck.scale := by
    intro T _ C hC
    filter_upwards [DifferentialGeometry.Analysis.Calculus.eventually_two_mul_max_lt_succ_mul
      (A := 3 / ((1 : ℝ) / 100) ^ 2) (by norm_num) hC hRr] with n hn i hi b _
    refine hn.trans_le (le_trans ?_ (hbirthK n i hi b))
    exact mul_le_mul (le_max_left _ _) ((hRρ n).trans (le_max_right _ _)) (hRpos n).le
      ((hn1 n).trans (le_max_left _ _))
  exact ⟨qK, T₀K, recK, hsep, htail, hcanK, hacc, hrad, hord, hJ, hscale, hbirthA, θ₀, hθ₀, hθ⟩

theorem extendedDriverResidualEstimate_of_eventTimeNeckSeparation {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 11)
    (hC1 : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} ε ≤ C1) (hC2' : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} ε ≤ C2)
    (hCt : DifferentialGeometry.RicciFlow.LongTime.ctSeq.{u} ε ≤ Ctime) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (ha₀ : 0 < a₀)
    (hHI0 : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hT : ∀ n, thetaJ.{u} records hrcs hanti hδq hfine ha₀ hHI0 hε hε' Ctime n ≤ T₀ n)
    (h : extendedTimeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation F q records ε C1 C2 Ctime T₀ Qt) :
    DrvResE4 F q records ε C1 C2 Ctime T₀ Qt a₀ := by
  exact timeDerivativeDriverResidualEstimateWithCurvatureLowerBound_of_eventTimeNeckSeparation
    (Cg := 4) (ε := ε) (C1 := C1) (C2 := C2) (Ctime := Ctime)
    (εb := ε) (C1b := C1) (C2b := C2) (Ctimeb := Ctime)
    hε hε' hC1 hC2' hCt hC2 hanti hder hrcs hδq hfine ha₀ hHI0 hT h

end DifferentialGeometry.RicciFlow.LongTime

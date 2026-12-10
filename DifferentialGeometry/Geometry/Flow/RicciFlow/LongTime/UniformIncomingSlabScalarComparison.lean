module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RadiusSeparatedIncomingSlabScalarComparison

public section
section x_descaf_design_110_03


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.incomingSlab_scalar_ball_bound_of_two_scale_comparison
    {ε C1' C2' : ℝ} {Ctime' : ℝ≥0} (hεcone : ε ≤ Surgery.Topology.coneAccuracy) (hC20 : 0 ≤ C2')
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n)}
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad2 : ∀ n : ℕ, ((n : ℝ) + 1) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (Kh : ℕ → EventData.ObservedHistory.{u}) (hKh : Kh = fun n => (K n).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (hσ : ∀ n, (σ n : ℝ) = t n)
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (hyG : ∀ n, HEq (y n) (yG n))
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRlt : ∀ n : ℕ, (n : ℝ) + 1 < R n)
    (Rt : ℕ → ℝ) (hRtpos : ∀ n, 0 < Rt n) (hcmpL : ∀ n, Rt n / 2 < R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / Rt n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (Lt : ℕ → ℝ) (hL : Tendsto Lt atTop atTop) (L : ℕ → ℝ)
    (hLdef : ∀ n, L n = (Lt n - 2) / 2) {Cg : ℝ} (hCg : 8 ≤ Cg)
    (hgood' : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - (Lt n - 2) ^ 2 / Rt n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal ((Lt n - 2) / Real.sqrt (Rt n)) →
        4 * Rt n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / Rt n)
    {r : ℝ} (hr : 0 < r)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (a₀ : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a₀ n)
    (hpin : ∀ n (s : Icc (0 : ℝ) (Kh n).horizon)
      (x : ((Kh n).stageAt s).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage s) s)
        (a₀ n + s) x)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (T₀X : ℕ → ℝ) (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (hOldX : ∀ n (e : Fin (Kh n).eventCount), T₀X n ≤ (Kh n).time e.succ →
      ((Kh n).event e).old = ((Kh n).event e).transition.trace.retainedCore)
    (hdσ : ∀ n, riemannianEDistOf ((Kh n).stageMetric
        ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) (y n) ≠ ⊤)
    {nr : ℝ → ℝ} {Aκ κ Tκ : ℝ} (hκ : 0 < κ)
    (hWK : ∀ n, PickedBallKappaSeed.KappaSeedWindowFwd nr Aκ κ Tκ (Kh n))
    (hTκ : ∀ n, Tκ ≤ (Tn n : ℝ)) (htimeS : ∀ n, 2 * r ^ 2 < (Tn n : ℝ))
    (hvolS : ∀ n, ENNReal.ofReal (Aκ⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
      ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (pT n) r)
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r ^ 2 / 2 ≤ (σ n : ℝ) - T / Rt n)
    (hgate : ∀ᶠ n in atTop,
      riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
          ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
            ((Kh n).activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r))
    (hsepT : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
      (b : ((K n).toHistory.event i).RetainedBoundaryIndex), i.succ ≤ (j n).castSucc →
      t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹ →
      θ₀ * R n ≤ 1 / (2 * max (Ctime' : ℝ) 1) / max (max 1 Cg) 1 *
        ((recordsK n i hi).static b).neck.scale)
    (hsep4 : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
      (b : ((K n).toHistory.event i).RetainedBoundaryIndex), i.succ ≤ (j n).castSucc →
      t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹ →
      2 * (2 * (max (max 1 Cg) 1 * R n)) < ((recordsK n i hi).static b).neck.scale)
    (ρs : ℕ → ℝ → ℝ)
    (hsepρ : ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex),
        i.succ ≤ (j n).castSucc →
        (t n - B / R n ≤ (K n).time i.succ ∨
          t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹) →
        ((n : ℝ) + 1) * max ((n : ℝ) + 1) (ρs n (t n) ^ 2)⁻¹ ≤
          ((recordsK n i hi).static b).neck.scale)
    (hpre1 : ∀ n, (K n).EventSlabsDerivative Ctime' (max ((n : ℝ) + 1) (ρs n (t n) ^ 2)⁻¹)
      (j n).castSucc)
    (hpre2 : ∀ n, ((K n).toHistory.event (j n)).incoming.DerivativeBoundBefore Ctime'
      (max ((n : ℝ) + 1) (ρs n (t n) ^ 2)⁻¹) (t n)) :
    ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
          (yG n)
          (A / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
        ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) z ≤
          Q * ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) := by
  have hRR : ∀ n (X : ℝ), 0 ≤ X → X / R n ≤ 2 * X / Rt n := fun n X hX => by
    rw [div_le_div_iff₀ (hRpos n) (hRtpos n)]
    nlinarith [hcmpL n]
  have hT₀' : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n := by
    intro B
    filter_upwards [hT₀ (2 * |B|)] with n hn
    have h1 : B / R n ≤ |B| / R n := div_le_div_of_nonneg_right (le_abs_self B) (hRpos n).le
    have h2 := hRR n |B| (abs_nonneg B)
    linarith
  have hwin' : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n := by
    intro T hT
    filter_upwards [hwin (2 * T) (by linarith)] with n hn
    have := hRR n T hT.le
    linarith
  have hwinF' : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      (Tn n : ℝ) - r ^ 2 / 2 ≤ (σ n : ℝ) - T / R n := by
    intro T hT
    filter_upwards [hwinF (2 * T) (by linarith)] with n hn
    have := hRR n T hT.le
    linarith
  have hL' : Tendsto L atTop atTop := by
    have h1 : Tendsto (fun n => Lt n + (-2)) atTop atTop := tendsto_atTop_add_const_right _ _ hL
    refine (h1.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr fun n => ?_
    rw [hLdef n]
    ring
  have hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' v z := by
    intro n v hav hvs hv z hd hz
    refine hgood' n v hav hvs ?_ z ?_ ?_
    · have h4 : ((Lt n - 2) / 2) ^ 2 / R n ≤ (Lt n - 2) ^ 2 / Rt n := by
        have h := hRR n ((Lt n - 2) ^ 2 / 4) (by positivity)
        calc ((Lt n - 2) / 2) ^ 2 / R n = ((Lt n - 2) ^ 2 / 4) / R n := by ring
          _ ≤ 2 * ((Lt n - 2) ^ 2 / 4) / Rt n := h
          _ ≤ (Lt n - 2) ^ 2 / Rt n :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Lt n - 2)]) (hRtpos n).le
      rw [hLdef n] at hv
      linarith
    · refine hd.trans (add_le_add le_rfl ?_)
      rw [hLdef n]
      rcases le_or_gt (Lt n - 2) 0 with hneg | hposL
      · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (Real.sqrt_nonneg _))]
        exact bot_le
      · apply ENNReal.ofReal_le_ofReal
        have hsR := Real.sqrt_pos.mpr (hRpos n)
        have hsRt := Real.sqrt_pos.mpr (hRtpos n)
        have hsq : Real.sqrt (Rt n) ≤ 2 * Real.sqrt (R n) := by
          have h4 : Real.sqrt (4 * R n) = 2 * Real.sqrt (R n) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          rw [← h4]
          exact Real.sqrt_le_sqrt (by linarith [hcmpL n, hRpos n])
        rw [div_div, div_le_div_iff₀ (by positivity) hsRt]
        nlinarith
    · have h8 := mul_le_mul_of_nonneg_right hCg (hRpos n).le
      linarith [hcmpL n]
  exact EventData.ObservedHistory.incomingSlab_scalar_ball_bound_of_separation
    (hεcone := hεcone) (hC20 := hC20) (hphi := hphi) (hθ₀ := hθ₀) (hjt := hjt) (htj := htj)
    (hcanK := hcanK) (hacc := hacc) (hrad2 := hrad2) (hord := hord) (hpinchK0 := hpinchK0)
    (hKh := hKh) (σ := σ) (hσ := hσ) (y := y) (hyG := hyG) (R := R) (hRpos := hRpos) (hRn := hRn)
    (hRlt := hRlt) (hT₀ := hT₀') (Tn := Tn) (aSeed := aSeed) (haT := haT) (hsT := hsT)
    (has := has) (pT := pT) (seedTrace := seedTrace) (L := L) (hL := hL') (hCg := (by linarith))
    (hgood := hgood) (hwin := hwin') (hr := hr) (hsmall := hsmall) (hclock := hclock) (a₀ := a₀)
    (ha₀ := ha₀) (hpin := hpin) (hRa := hRa) (T₀X := T₀X) (hT₀X := hT₀X) (hOldX := hOldX)
    (hdσ := hdσ) (hκ := hκ) (hWK := hWK) (hTκ := hTκ) (htimeS := htimeS) (hvolS := hvolS)
    (hnrS := hnrS) (hwinF := hwinF') (hgate := hgate) (hsepT := hsepT) (hsep4 := hsep4) (ρs := ρs)
    (hsepρ := hsepρ) (hpre1 := hpre1) (hpre2 := hpre2) (Kh := Kh)

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_03


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem hfineK_of_tower {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {pF : Surgery.Topology.CutoffParameters}
    (records : ∀ n (e : Fin (F.tower.history n).eventCount),
      Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory e pF)
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (T₀ : ℕ → ℝ)
    (hT₀ : Tendsto (fun n => c n * T₀ n) atTop atTop) :
    ∀ l : ℕ, ∀ᶠ n in atTop, ∃ p : Surgery.Topology.CutoffParameters,
      ((l : ℝ) + 1) + 1 ≤ p.modelRadius ∧ p.modelAccuracy ≤ 1 / ((l : ℝ) + 1) ∧
      l + 2 ≤ p.modelOrder ∧
      ∃ rec : ∀ i : Fin ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount,
          T₀ n ≤ ((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ →
          Surgery.Topology.GeometricCutoffRecord ((F.tower.history (ind n)).rescale (c n) (hc n)).toHistory
            i p,
        (∀ i hi b, ((rec i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((rec i hi).static b).neck.scale =
          (((records (ind n) i).rescale (c n) (hc n)).static b).neck.scale := by
  intro l
  obtain ⟨T₁, hT₁⟩ := hfine (((l : ℝ) + 1) + 1) (1 / ((l : ℝ) + 1)) (l + 2) (by positivity)
  filter_upwards [hT₀.eventually_ge_atTop T₁] with n hn
  obtain ⟨p, hD, hζ, hm, rec', hcan, hsc⟩ := hT₁ (ind n)
  have hlate : ∀ i : Fin ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount,
      T₀ n ≤ ((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ →
      T₁ ≤ (F.tower.history (ind n)).time i.succ := fun i hi => by
    have htk : ((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ =
        (F.tower.history (ind n)).time i.succ / c n := rfl
    rw [htk, le_div_iff₀ (hc n), mul_comm] at hi
    linarith
  refine ⟨p.rescale (c n) (hc n), hD, hζ, hm,
    fun i hi => (rec' i (hlate i hi)).rescale (c n) (hc n), fun i hi b => ?_,
    fun i hi b => ?_⟩
  · exact ((rec' i (hlate i hi)).static b).hasCanonicalWindow_rescale (hcan i _ b) _ _
  · have e1 := ((rec' i (hlate i hi)).static b).rescale_scale (c n) (hc n)
    have e2 := ((records (ind n) i).static b).rescale_scale (c n) (hc n)
    rw [hsc i (hlate i hi) b] at e1
    exact e1.trans e2.symm

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventSlabScalarComparison_of_fineRecords
    {ε C1' C2' : ℝ} {Ctime' : ℝ≥0} (hεcone : ε ≤ Surgery.Topology.coneAccuracy) (hC20 : 0 ≤ C2')
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {T₀ : ℕ → ℝ} {p0 : ℕ → Surgery.Topology.CutoffParameters}
    {recordsK0 : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p0 n)}
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hfineK : ∀ l : ℕ, ∀ᶠ n in atTop, ∃ p : Surgery.Topology.CutoffParameters,
      ((l : ℝ) + 1) + 1 ≤ p.modelRadius ∧ p.modelAccuracy ≤ 1 / ((l : ℝ) + 1) ∧
      l + 2 ≤ p.modelOrder ∧
      ∃ rec : ∀ i : Fin (K n).eventCount, T₀ n ≤ (K n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (K n).toHistory i p,
        (∀ i hi b, ((rec i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((rec i hi).static b).neck.scale = ((recordsK0 n i hi).static b).neck.scale)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (Kh : ℕ → EventData.ObservedHistory.{u}) (hKh : Kh = fun n => (K n).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (hσ : ∀ n, (σ n : ℝ) = t n)
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (hyG : ∀ n, HEq (y n) (yG n))
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRlt : ∀ n : ℕ, (n : ℝ) + 1 < R n)
    (Rt : ℕ → ℝ) (hRtpos : ∀ n, 0 < Rt n) (hcmpL : ∀ n, Rt n / 2 < R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / Rt n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (Lt : ℕ → ℝ) (hL : Tendsto Lt atTop atTop) (L : ℕ → ℝ)
    (hLdef : ∀ n, L n = (Lt n - 2) / 2) {Cg : ℝ} (hCg : 8 ≤ Cg)
    (hgood' : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - (Lt n - 2) ^ 2 / Rt n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal ((Lt n - 2) / Real.sqrt (Rt n)) →
        4 * Rt n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / Rt n)
    {r : ℝ} (hr : 0 < r)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (a₀ : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a₀ n)
    (hpin : ∀ n (s : Icc (0 : ℝ) (Kh n).horizon)
      (x : ((Kh n).stageAt s).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage s) s)
        (a₀ n + s) x)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (T₀X : ℕ → ℝ) (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (hOldX : ∀ n (e : Fin (Kh n).eventCount), T₀X n ≤ (Kh n).time e.succ →
      ((Kh n).event e).old = ((Kh n).event e).transition.trace.retainedCore)
    (hdσ : ∀ n, riemannianEDistOf ((Kh n).stageMetric
        ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) (y n) ≠ ⊤)
    {nr : ℝ → ℝ} {Aκ κ Tκ : ℝ} (hκ : 0 < κ)
    (hWK : ∀ n, PickedBallKappaSeed.KappaSeedWindowFwd nr Aκ κ Tκ (Kh n))
    (hTκ : ∀ n, Tκ ≤ (Tn n : ℝ)) (htimeS : ∀ n, 2 * r ^ 2 < (Tn n : ℝ))
    (hvolS : ∀ n, ENNReal.ofReal (Aκ⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
      ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (pT n) r)
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r ^ 2 / 2 ≤ (σ n : ℝ) - T / Rt n)
    (hgate : ∀ᶠ n in atTop,
      riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
          ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
            ((Kh n).activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r))
    (hsepT : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
      (b : ((K n).toHistory.event i).RetainedBoundaryIndex), i.succ ≤ (j n).castSucc →
      t n - (K n).time i.succ ≤ θ₀ * (((recordsK0 n i hi).static b).neck.scale)⁻¹ →
      θ₀ * R n ≤ 1 / (2 * max (Ctime' : ℝ) 1) / max (max 1 Cg) 1 *
        ((recordsK0 n i hi).static b).neck.scale)
    (hsep4 : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
      (b : ((K n).toHistory.event i).RetainedBoundaryIndex), i.succ ≤ (j n).castSucc →
      t n - (K n).time i.succ ≤ θ₀ * (((recordsK0 n i hi).static b).neck.scale)⁻¹ →
      2 * (2 * (max (max 1 Cg) 1 * R n)) < ((recordsK0 n i hi).static b).neck.scale)
    (ρs : ℕ → ℝ → ℝ)
    (hsepρ : ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex),
        i.succ ≤ (j n).castSucc →
        (t n - B / R n ≤ (K n).time i.succ ∨
          t n - (K n).time i.succ ≤ θ₀ * (((recordsK0 n i hi).static b).neck.scale)⁻¹) →
        ((n : ℝ) + 1) * max ((n : ℝ) + 1) (ρs n (t n) ^ 2)⁻¹ ≤
          ((recordsK0 n i hi).static b).neck.scale)
    (hpre1 : ∀ n, (K n).EventSlabsDerivative Ctime' (max ((n : ℝ) + 1) (ρs n (t n) ^ 2)⁻¹)
      (j n).castSucc)
    (hpre2 : ∀ n, ((K n).toHistory.event (j n)).incoming.DerivativeBoundBefore Ctime'
      (max ((n : ℝ) + 1) (ρs n (t n) ^ 2)⁻¹) (t n)) :
    ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
          (yG n)
          (A / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
        ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) z ≤
          Q * ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) := by
  subst hKh
  intro A hA
  by_contra hneg
  have hfreq : ∀ Q : ℝ, 2 ≤ Q → ∃ᶠ n in atTop,
      ¬ ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
          (yG n)
          (A / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
        ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) z ≤
          Q * ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) :=
    fun Q hQ => Filter.not_eventually.mp fun h => hneg ⟨Q, hQ, h⟩
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently fun l : ℕ =>
    (hfreq ((l : ℝ) + 2) (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).and_eventually
      (hfineK l)
  choose pf hradf haccf hordf recf hcanf hscf using fun l => (hφP l).2
  have hφle : ∀ l, l ≤ φ l := hφ.id_le
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hφ1 : ∀ l : ℕ, (l : ℝ) + 1 ≤ (φ l : ℝ) + 1 := fun l => by
    have := (Nat.cast_le (α := ℝ)).mpr (hφle l)
    linarith
  have hXpos : ∀ (l : ℕ) (s : ℝ), 0 < max ((φ l : ℝ) + 1) (ρs (φ l) s ^ 2)⁻¹ := fun l s =>
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hmax : ∀ (l : ℕ) (s : ℝ),
      max ((l : ℝ) + 1) ((Real.sqrt (max ((φ l : ℝ) + 1) (ρs (φ l) s ^ 2)⁻¹))⁻¹ ^ 2)⁻¹ =
        max ((φ l : ℝ) + 1) (ρs (φ l) s ^ 2)⁻¹ := fun l s => by
    rw [inv_pow, Real.sq_sqrt (hXpos l s).le, inv_inv]
    exact max_eq_right ((hφ1 l).trans (le_max_left _ _))
  obtain ⟨Q₀, -, hev⟩ := EventData.ObservedHistory.incomingSlab_scalar_ball_bound_of_two_scale_comparison
    (K := fun l => K (φ l)) (j := fun l => j (φ l)) (t := fun l => t (φ l))
    (T₀ := fun l => T₀ (φ l)) (p := pf) (recordsK := recf) (yG := fun l => yG (φ l))
    (hεcone := hεcone) (hC20 := hC20) (hphi := hphi) (hθ₀ := hθ₀)
    (hjt := fun l => hjt (φ l)) (htj := fun l => htj (φ l)) (hcanK := hcanf)
    (hacc := haccf) (hrad2 := hradf) (hord := hordf)
    (hpinchK0 := fun l => hpinchK0 (φ l)) (Kh := fun l => (K (φ l)).toHistory) (hKh := rfl)
    (σ := fun l => σ (φ l)) (hσ := fun l => hσ (φ l)) (y := fun l => y (φ l))
    (hyG := fun l => hyG (φ l)) (R := fun l => R (φ l)) (hRpos := fun l => hRpos (φ l))
    (hRn := fun l => hRn (φ l)) (hRlt := fun l => lt_of_le_of_lt (hφ1 l) (hRlt (φ l)))
    (Rt := fun l => Rt (φ l)) (hRtpos := fun l => hRtpos (φ l))
    (hcmpL := fun l => hcmpL (φ l)) (hT₀ := fun B => hφt.eventually (hT₀ B))
    (Tn := fun l => Tn (φ l)) (aSeed := fun l => aSeed (φ l)) (haT := fun l => haT (φ l))
    (hsT := fun l => hsT (φ l)) (has := fun l => has (φ l)) (pT := fun l => pT (φ l))
    (seedTrace := fun l => seedTrace (φ l)) (Lt := fun l => Lt (φ l)) (hL := hL.comp hφt)
    (L := fun l => L (φ l)) (hLdef := fun l => hLdef (φ l)) (hCg := hCg)
    (hgood' := fun l => hgood' (φ l)) (hwin := fun T hT => hφt.eventually (hwin T hT))
    (hr := hr) (hsmall := fun l => hsmall (φ l)) (hclock := fun l => hclock (φ l))
    (a₀ := fun l => a₀ (φ l)) (ha₀ := fun l => ha₀ (φ l)) (hpin := fun l => hpin (φ l))
    (hRa := fun l => hRa (φ l)) (T₀X := fun l => T₀X (φ l)) (hT₀X := fun l => hT₀X (φ l))
    (hOldX := fun l => hOldX (φ l)) (hdσ := fun l => hdσ (φ l)) (hκ := hκ)
    (hWK := fun l => hWK (φ l)) (hTκ := fun l => hTκ (φ l)) (htimeS := fun l => htimeS (φ l))
    (hvolS := fun l => hvolS (φ l)) (hnrS := fun l => hnrS (φ l))
    (hwinF := fun T hT => hφt.eventually (hwinF T hT)) (hgate := hφt.eventually hgate)
    (hsepT := fun l i hi b hle hcond => by
      have e := hscf l i hi b
      rw [e] at hcond ⊢
      exact hsepT (φ l) i hi b hle hcond)
    (hsep4 := fun l i hi b hle hcond => by
      have e := hscf l i hi b
      rw [e] at hcond ⊢
      exact hsep4 (φ l) i hi b hle hcond)
    (ρs := fun l s => (Real.sqrt (max ((φ l : ℝ) + 1) (ρs (φ l) s ^ 2)⁻¹))⁻¹)
    (hsepρ := fun B hB => (hφt.eventually (hsepρ B hB)).mono fun l hl i hi b hle hcond => by
      have e := hscf l i hi b
      rw [e] at hcond ⊢
      rw [hmax l]
      exact le_trans (mul_le_mul_of_nonneg_right (hφ1 l) (hXpos l _).le) (hl i hi b hle hcond))
    (hpre1 := fun l => by
      rw [hmax l]
      exact hpre1 (φ l))
    (hpre2 := fun l => by
      rw [hmax l]
      exact hpre2 (φ l)) A hA
  obtain ⟨l, hl1, hl2⟩ := (hev.and (eventually_ge_atTop ⌈Q₀⌉₊)).exists
  apply (hφP l).1
  intro z hz
  refine (hl1 z hz).trans ?_
  have h2 : ((⌈Q₀⌉₊ : ℕ) : ℝ) ≤ (l : ℝ) + 2 := by exact_mod_cast (show ⌈Q₀⌉₊ ≤ l + 2 by omega)
  have hR0 : 0 < ((K (φ l)).toHistory.event (j (φ l))).incoming.flow.scalar (t (φ l)) (yG (φ l)) :=
    (hRn (φ l)) ▸ hRpos (φ l)
  exact mul_le_mul_of_nonneg_right ((Nat.le_ceil Q₀).trans h2) hR0.le

end DifferentialGeometry.RicciFlow.LongTime

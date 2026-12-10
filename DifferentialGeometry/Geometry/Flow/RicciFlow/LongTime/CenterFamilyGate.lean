module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Counterexample
public import DifferentialGeometry.Analysis.Estimates.FilterBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthExtensionCenterFamily
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SequentialRadiusSeparatedIncomingSlabScalarComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CenterHistoryDistance

public section

section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.incomingSlab_scalar_ball_bound_of_eventual_cutoff_parameters
    {ε C1' C2' : ℝ} {Ctime' : ℝ≥0} (hεcone : ε ≤ Surgery.Topology.coneAccuracy) (hC20 : 0 ≤ C2')
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n)}
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ᶠ n : ℕ in atTop, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ᶠ n : ℕ in atTop, n + 2 ≤ (p n).modelOrder)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (Kh : ℕ → EventData.ObservedHistory.{u}) (hKh : Kh = fun n => (K n).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (hσ : ∀ n, (σ n : ℝ) = t n)
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (hyG : ∀ n, HEq (y n) (yG n))
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRle : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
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
    {nr : ℕ → ℝ → ℝ} {Tκ : ℕ → ℝ} {Aκ κ : ℝ} (hκ : 0 < κ)
    (hWK : ∀ n, PickedBallKappaSeed.KappaSeedWindowFwd (nr n) Aκ κ (Tκ n) (Kh n))
    (hTκ : ∀ᶠ n in atTop, Tκ n ≤ (Tn n : ℝ)) (htimeS : ∀ n, 2 * r ^ 2 < (Tn n : ℝ))
    (hvolS : ∀ n, ENNReal.ofReal (Aκ⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
      ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (pT n) r)
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr n w ≤ r)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r ^ 2 / 2 ≤ (σ n : ℝ) - T / Rt n)
    (hgate : ∀ᶠ n in atTop,
      riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
          ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
            ((Kh n).activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r))
    (ρs : ℕ → ℝ → ℝ)
    (hceil : ∀ n, R n ≤ (ρs n (t n) ^ 2)⁻¹)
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
  exact EventData.ObservedHistory.incoming_ball_scalar_comparison_of_fresh_kappa_seed_and_separation_eventually
    (hεcone := hεcone) (hC20 := hC20) (hphi := hphi) (hθ₀ := hθ₀) (hjt := hjt) (htj := htj)
    (hcanK := hcanK) (hacc := hacc) (hrad := hrad) (hord := hord) (hpinchK0 := hpinchK0)
    (Kh := Kh) (hKh := hKh) (σ := σ) (hσ := hσ) (y := y) (hyG := hyG) (R := R)
    (hRpos := hRpos) (hRn := hRn)
    (hRle := hRle) (hT₀ := hT₀') (Tn := Tn) (aSeed := aSeed) (haT := haT) (hsT := hsT)
    (has := has) (pT := pT) (seedTrace := seedTrace) (L := L) (hL := hL') (hCg := (by linarith))
    (hgood := hgood) (hwin := hwin') (hr := hr) (hsmall := hsmall) (hclock := hclock) (a₀ := a₀)
    (ha₀ := ha₀) (hpin := hpin) (hRa := hRa) (T₀X := T₀X) (hT₀X := hT₀X) (hOldX := hOldX)
    (hdσ := hdσ) (hκ := hκ) (hWK := hWK) (hTκ := hTκ) (htimeS := htimeS) (hvolS := hvolS)
    (hnrS := hnrS) (hwinF := hwinF') (hgate := hgate) (ρs := ρs) (hceil := hceil)
    (hsepρ := hsepρ) (hpre1 := hpre1) (hpre2 := hpre2)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.incomingSlab_scalar_ball_bound_of_fine_cutoff_sequence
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
    (hRle : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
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
    {nr : ℕ → ℝ → ℝ} {Tκ : ℕ → ℝ} {Aκ κ : ℝ} (hκ : 0 < κ)
    (hWK : ∀ n, PickedBallKappaSeed.KappaSeedWindowFwd (nr n) Aκ κ (Tκ n) (Kh n))
    (hTκ : ∀ᶠ n in atTop, Tκ n ≤ (Tn n : ℝ)) (htimeS : ∀ n, 2 * r ^ 2 < (Tn n : ℝ))
    (hvolS : ∀ n, ENNReal.ofReal (Aκ⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
      ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (pT n) r)
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr n w ≤ r)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r ^ 2 / 2 ≤ (σ n : ℝ) - T / Rt n)
    (hgate : ∀ᶠ n in atTop,
      riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
          ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
            ((Kh n).activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r))
    (ρs : ℕ → ℝ → ℝ) (hceil : ∀ n, R n ≤ (ρs n (t n) ^ 2)⁻¹)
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
  have hinvX : ∀ (l : ℕ) (s : ℝ),
      ((Real.sqrt (max ((φ l : ℝ) + 1) (ρs (φ l) s ^ 2)⁻¹))⁻¹ ^ 2)⁻¹ =
        max ((φ l : ℝ) + 1) (ρs (φ l) s ^ 2)⁻¹ := fun l s => by
    rw [inv_pow, Real.sq_sqrt (hXpos l s).le, inv_inv]
  obtain ⟨Q₀, -, hev⟩ := EventData.ObservedHistory.incomingSlab_scalar_ball_bound_of_eventual_cutoff_parameters
    (K := fun l => K (φ l)) (j := fun l => j (φ l)) (t := fun l => t (φ l))
    (T₀ := fun l => T₀ (φ l)) (p := pf) (recordsK := recf) (yG := fun l => yG (φ l))
    (hεcone := hεcone) (hC20 := hC20) (hphi := hphi) (hθ₀ := hθ₀)
    (hjt := fun l => hjt (φ l)) (htj := fun l => htj (φ l)) (hcanK := hcanf)
    (hacc := Filter.Eventually.of_forall haccf)
    (hrad := Filter.Eventually.of_forall fun l => le_trans (by linarith) (hradf l))
    (hord := Filter.Eventually.of_forall hordf)
    (hpinchK0 := fun l => hpinchK0 (φ l)) (Kh := fun l => (K (φ l)).toHistory) (hKh := rfl)
    (σ := fun l => σ (φ l)) (hσ := fun l => hσ (φ l)) (y := fun l => y (φ l))
    (hyG := fun l => hyG (φ l)) (R := fun l => R (φ l)) (hRpos := fun l => hRpos (φ l))
    (hRn := fun l => hRn (φ l)) (hRle := fun l => le_trans (hφ1 l) (hRle (φ l)))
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
    (nr := fun l => nr (φ l)) (Tκ := fun l => Tκ (φ l))
    (hWK := fun l => hWK (φ l)) (hTκ := hφt.eventually hTκ) (htimeS := fun l => htimeS (φ l))
    (hvolS := fun l => hvolS (φ l)) (hnrS := fun l => hnrS (φ l))
    (hwinF := fun T hT => hφt.eventually (hwinF T hT)) (hgate := hφt.eventually hgate)
    (ρs := fun l s => (Real.sqrt (max ((φ l : ℝ) + 1) (ρs (φ l) s ^ 2)⁻¹))⁻¹)
    (hceil := fun l => by
      rw [hinvX l]
      exact (hceil (φ l)).trans (le_max_right _ _))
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

end ObservedHistory

theorem exists_R4_center_family_hcomp :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
      (i : ∀ k, Fin (K k).eventCount) {q : ℕ → Surgery.Topology.CutoffParameters}
      (rec : ∀ k, Surgery.Topology.GeometricCutoffRecord (K k).toHistory (i k) (q k))
      (Tn aSeed σ : ∀ k, Icc (0 : ℝ) (K k).toHistory.horizon)
      (haT : ∀ k, aSeed k ≤ Tn k) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k)
      (p : ∀ k, ((K k).toHistory.stageAt (Tn k)).Carrier)
      (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (K k).toHistory ((K k).toHistory.activeStage (aSeed k))
        ((K k).toHistory.activeStage (Tn k)) ((K k).toHistory.activeStage_mono (haT k)) (p k))
      (y : ∀ k, ((K k).toHistory.stageAt (σ k)).Carrier) (R Λ : ℕ → ℝ),
      (∀ k, 0 < R k) → (∀ k, 2 ≤ Λ k) → (∀ k, (aSeed k : ℝ) < σ k) →
      (∀ k, (σ k : ℝ) = (K k).time (i k).succ) →
      ∀ (hf : ∀ k, (K k).toHistory.activeStage (aSeed k) ≤ (i k).castSucc)
        (hl : ∀ k, (i k).succ ≤ (K k).toHistory.activeStage (Tn k)),
      (∀ k, ((K k).toHistory.event (i k)).old =
        ((K k).toHistory.event (i k)).transition.trace.retainedCore) →
      (∀ k b, ((rec k).static b).hasCanonicalWindow) →
      (∀ k, (q k).modelAccuracy ≤ ε₀) → (∀ k, 2 ≤ (q k).modelOrder) →
      (∀ k, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q k).modelRadius) →
      (∀ k b, metricScalarAt ((K k).toHistory.event (i k)).outputMetric
          ((seedTrace k).point (i k).succ ((hf k).trans (Fin.castSucc_lt_succ (i := i k)).le)
            (hl k)) < ((rec k).static b).neck.scale / 2) →
      (∀ k (wp : ((K k).toHistory.stage (i k).succ).Carrier), HEq (y k) wp →
        ∀ b, metricScalarAt ((K k).toHistory.event (i k)).outputMetric wp <
          ((rec k).static b).neck.scale / 2) →
      (∀ k, ∀ (v : Icc (0 : ℝ) (K k).toHistory.horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
        (σ k : ℝ) - Λ k ^ 2 / R k ≤ (v : ℝ) →
        ∀ z : ((K k).toHistory.stageAt v).Carrier,
          riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage v) v)
              ((seedTrace k).point ((K k).toHistory.activeStage v)
                ((K k).toHistory.activeStage_mono hav)
                ((K k).toHistory.activeStage_mono (hvs.trans (hsT k)))) z ≤
            riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage (σ k))
                (σ k))
                ((seedTrace k).point ((K k).toHistory.activeStage (σ k))
                  ((K k).toHistory.activeStage_mono (has k))
                  ((K k).toHistory.activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal (Λ k / Real.sqrt (R k)) →
          4 * R k ≤ metricScalarAt ((K k).toHistory.stageMetric
            ((K k).toHistory.activeStage v) v) z →
          (K k).toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z) →
      ∀ (Bad : ∀ k, ((K k).toHistory.stage (i k).castSucc).Carrier → ℝ → Prop),
      (∀ k, ∃ (pm : ((K k).toHistory.stage (i k).castSucc).Carrier)
          (wp : ((K k).toHistory.stage (i k).succ).Carrier),
          HEq (y k) wp ∧ ((K k).toHistory.event (i k)).RegularCrossing pm wp ∧
          ∃ᶠ t in 𝓝[<] (K k).time (i k).succ, Bad k pm t) →
      ∃ (pm : ∀ k, ((K k).toHistory.stage (i k).castSucc).Carrier)
        (t : ∀ k, Icc (0 : ℝ) (K k).toHistory.horizon)
        (y' : ∀ k, ((K k).toHistory.stageAt (t k)).Carrier)
        (hat : ∀ k, aSeed k ≤ t k) (hts : ∀ k, t k ≤ σ k),
        (∀ k, Bad k (pm k) (t k)) ∧ (∀ k, HEq (y' k) (pm k)) ∧
        (∀ k, (σ k : ℝ) - t k ≤ 1 / R k) ∧
        (∀ k, riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage (t k))
            (t k))
            ((seedTrace k).point ((K k).toHistory.activeStage (t k))
              ((K k).toHistory.activeStage_mono (hat k))
              ((K k).toHistory.activeStage_mono ((hts k).trans (hsT k)))) (y' k) ≤
          riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage (σ k))
              (σ k))
              ((seedTrace k).point ((K k).toHistory.activeStage (σ k))
                ((K k).toHistory.activeStage_mono (has k))
                ((K k).toHistory.activeStage_mono (hsT k))) (y k) +
            ENNReal.ofReal (1 / Real.sqrt (R k))) ∧
        ∀ k, ∀ (v : Icc (0 : ℝ) (K k).toHistory.horizon) (hav : aSeed k ≤ v) (hvt : v ≤ t k),
          (t k : ℝ) - (Λ k - 2) ^ 2 / R k ≤ (v : ℝ) →
          ∀ z : ((K k).toHistory.stageAt v).Carrier,
            riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage v) v)
                ((seedTrace k).point ((K k).toHistory.activeStage v)
                  ((K k).toHistory.activeStage_mono hav)
                  ((K k).toHistory.activeStage_mono (hvt.trans ((hts k).trans (hsT k))))) z ≤
              riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage (t k))
                  (t k))
                  ((seedTrace k).point ((K k).toHistory.activeStage (t k))
                    ((K k).toHistory.activeStage_mono (hat k))
                    ((K k).toHistory.activeStage_mono ((hts k).trans (hsT k)))) (y' k) +
                ENNReal.ofReal ((Λ k - 2) / Real.sqrt (R k)) →
            4 * R k ≤ metricScalarAt ((K k).toHistory.stageMetric
              ((K k).toHistory.activeStage v) v) z →
            (K k).toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
  obtain ⟨ε₀, hε₀, hR4⟩ := hcomp_R4_eventually.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro eps C1' C2' Ctime' K i q rec Tn aSeed σ haT hsT has p seedTrace y R Λ hR hΛ hasl hσ hf hl
    hOld hcan hacc hm hDm hseed hysc hgood Bad hbad
  choose pm wp hwp hcr hfreq using hbad
  have hgoodset : ∀ k, ∀ᶠ t' in 𝓝[<] (K k).time (i k).succ,
      (∀ (tt : Icc (0 : ℝ) (K k).toHistory.horizon), (tt : ℝ) = t' →
        ∀ (hat : aSeed k ≤ tt) (hts : tt ≤ σ k) (yy : ((K k).toHistory.stageAt tt).Carrier),
        HEq yy (pm k) →
        riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage tt) tt)
            ((seedTrace k).point ((K k).toHistory.activeStage tt)
              ((K k).toHistory.activeStage_mono hat)
              ((K k).toHistory.activeStage_mono (hts.trans (hsT k)))) yy ≤
          riemannianEDistOf ((K k).toHistory.stageMetric ((K k).toHistory.activeStage (σ k))
              (σ k))
              ((seedTrace k).point ((K k).toHistory.activeStage (σ k))
                ((K k).toHistory.activeStage_mono (has k))
                ((K k).toHistory.activeStage_mono (hsT k))) (y k) +
            ENNReal.ofReal (1 / Real.sqrt (R k))) ∧
      ((σ k : ℝ) - t' ≤ 1 / R k ∧ t' < σ k) ∧ (aSeed k : ℝ) < t' ∧
      (K k).time (i k).castSucc < t' := by
    intro k
    have hδ : 0 < 1 / Real.sqrt (R k) := by
      have := Real.sqrt_pos.mpr (hR k)
      positivity
    have h1 := hR4 (K k) (i k) (rec k) (haT k) (seedTrace k) (hf k) (hl k) (hOld k) (hcan k)
      (hacc k) (hm k) (hDm k) (hcr k) (hseed k) (hysc k (wp k) (hwp k)) hδ (σ k) (hσ k) (hsT k)
      (has k) (y k) (hwp k)
    have h2 := DifferentialGeometry.Analysis.eventually_sub_le_inv_nhdsWithin_Iio (s := (σ k : ℝ)) (hR k)
    rw [hσ k] at h2
    have h3 : ∀ᶠ t' in 𝓝[<] (K k).time (i k).succ, (aSeed k : ℝ) < t' :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (show (aSeed k : ℝ) < (K k).time (i k).succ from
        (hσ k) ▸ hasl k)) fun t' ht' => ht'.1
    have h4 : ∀ᶠ t' in 𝓝[<] (K k).time (i k).succ, (K k).time (i k).castSucc < t' :=
      Filter.mem_of_superset
        (Ioo_mem_nhdsLT ((K k).time_strictMono (Fin.castSucc_lt_succ (i := i k))))
        fun t' ht' => ht'.1
    filter_upwards [h1, h2, h3, h4] with t' a b c d
    refine ⟨a, ?_, c, d⟩
    rw [hσ k]
    exact b
  obtain ⟨t', ht'⟩ := DifferentialGeometry.Analysis.exists_seq_of_frequently_and_eventually_nhdsWithin_Iio hfreq hgoodset
  have hmem : ∀ k, t' k ∈ Ioo ((K k).time (i k).castSucc) ((K k).time (i k).succ) := fun k =>
    ⟨(ht' k).2.2.2.2, by rw [← hσ k]; exact (ht' k).2.2.1.2⟩
  let t : ∀ k, Icc (0 : ℝ) (K k).toHistory.horizon := fun k =>
    ⟨t' k, mem_Icc_of_mem_slab (K k) (i k) (hmem k)⟩
  have hact : ∀ k, (K k).toHistory.activeStage (t k) = (i k).castSucc := fun k =>
    Surgery.Topology.RetainedCoreHistory.activeStage_eq_castSucc_of_mem (H := K k) (i k) (t k) (hmem k)
  choose y' hy' using fun k => EventData.ObservedHistory.exists_heq_stageAt (K k).toHistory (hact k)
    (pm k)
  have hat : ∀ k, aSeed k ≤ t k := fun k => (ht' k).2.2.2.1.le
  have hts : ∀ k, t k ≤ σ k := fun k => (ht' k).2.2.1.2.le
  have hclose : ∀ k, (σ k : ℝ) - t k ≤ 1 / R k := fun k => (ht' k).2.2.1.1
  have hcomp := fun k => (ht' k).2.1 (t k) rfl (hat k) (hts k) (y' k) (hy' k)
  refine ⟨pm, t, y', hat, hts, fun k => (ht' k).1, hy', hclose, hcomp, ?_⟩
  exact EventData.ObservedHistory.hgood_center_transport_seq (fun k => (K k).toHistory) Tn aSeed σ t
    haT hsT has hat hts p seedTrace y y' hR hΛ hclose hgood hcomp

end DifferentialGeometry.RicciFlow.LongTime
end
end


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem false_of_no_center_family_of_not_traced_region :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {pF : Surgery.Topology.CutoffParameters}
      (records : ∀ n (e : Fin (F.tower.history n).eventCount),
        Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory e pF),
      (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
      pF.modelAccuracy ≤ ε₀ → 2 ≤ pF.modelOrder →
      DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < pF.modelRadius →
      ∀ (q : Surgery.Topology.CutoffParameters) (Aseed : ℝ) (Θ : ℕ → ℝ),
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
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ k in atTop,
          ∀ (e : Fin (Kh k).eventCount) b, (σ k : ℝ) - T / R k < (Kh k).time e.succ →
            2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R k) <
              (((records (ind k) e).rescale (c k) (hc k)).static b).neck.scale) →
      ∀ (T r : ℝ), 0 < T → 0 < r →
      (∀ m : ℕ, ¬ (
        ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
          let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
            ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
          ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
            (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
          ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
            (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
            (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
            (∀ k, ENNReal.ofReal (Aseed⁻¹ * 1 ^ 3) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh k).stageAt (Tn k)).Carrier
                ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
                (riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
                  (pT k) 1)) →
            (∀ k, 2 < (Tn k : ℝ)) →
            (∀ k (w : ℝ), (Tn k : ℝ) - 1 ^ 2 / 2 ≤ w → w ≤ (Tn k : ℝ) →
              q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k) ≤ 1) →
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
            (∀ᶠ k in atTop,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                  ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                    ((Kh k).activeStage_mono (hsT k))) (y k) +
                ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((Aseed + 3) * 1)) →
            (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
          ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
            (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
            ((Kh k).event (i k)).RegularCrossing p' q →
            ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ,
              ∀ (tt : Icc (0 : ℝ) (Kh k).horizon), (tt : ℝ) = t →
              ∀ y' : ((Kh k).stageAt tt).Carrier, HEq y' p' →
                (Kh k).isTracedRegion tt y' (r / Real.sqrt (R k)) (T / R k) ((m : ℝ) * R k))) →
      (
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, ENNReal.ofReal (Aseed⁻¹ * 1 ^ 3) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh k).stageAt (Tn k)).Carrier
              ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
              (riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
                (pT k) 1)) →
          (∀ k, 2 < (Tn k : ℝ)) →
          (∀ k (w : ℝ), (Tn k : ℝ) - 1 ^ 2 / 2 ≤ w → w ≤ (Tn k : ℝ) →
            q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k) ≤ 1) →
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
          (∀ k,
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                  ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((Aseed + 3) * 1)) →
          (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ (pm : ∀ k, ((Kh k).stage (i k).castSucc).Carrier)
          (t : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y' : ∀ k, ((Kh k).stageAt (t k)).Carrier)
          (hat : ∀ k, aSeed k ≤ t k) (hts : ∀ k, t k ≤ σ k),
          (∀ k, HEq (y' k) (pm k)) →
          (∀ k, ∃ wp : ((Kh k).stage (i k).succ).Carrier, HEq (y k) wp ∧
            ((Kh k).event (i k)).RegularCrossing (pm k) wp) →
          (∀ k, (Kh k).time (i k).castSucc < (t k : ℝ) ∧ (t k : ℝ) < (Kh k).time (i k).succ) →
          (∀ k, (σ k : ℝ) - t k ≤ 1 / R k) →
          (∀ k, riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k))
              ((seedTrace k).point ((Kh k).activeStage (t k)) ((Kh k).activeStage_mono (hat k))
                ((Kh k).activeStage_mono ((hts k).trans (hsT k)))) (y' k) ≤
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                  ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal (1 / Real.sqrt (R k))) →
          (∀ k, metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k)) (y' k) <
            2 * R k) →
          (∀ k, R k / 2 <
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k)) (y' k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvt : v ≤ t k),
            (t k : ℝ) - (L k - 2) ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvt.trans ((hts k).trans (hsT k))))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k))
                    ((seedTrace k).point ((Kh k).activeStage (t k))
                      ((Kh k).activeStage_mono (hat k))
                      ((Kh k).activeStage_mono ((hts k).trans (hsT k)))) (y' k) +
                  ENNReal.ofReal ((L k - 2) / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ k, ¬ (Kh k).isTracedRegion (t k) (y' k) (r / Real.sqrt (R k)) (T / R k)
            ((k : ℝ) * R k)) →
          (∀ k, Θ k ≤ c k * (Tn k : ℝ)) → (∀ k : ℕ, 2 * (k : ℝ) + 2 ≤ R k) →
          False) →
      False := by
  obtain ⟨ε₀, hε₀, hE1⟩ := exists_R4_center_family_hcomp.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F ε C1 C2 Ctime pF records hcanF hacc hord hrad q Aseed Θ hsepWK T r hT hr hneg
    hcont
  choose ind h0 using (fun m : ℕ => not_forall.mp (hneg m))
  choose c h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hc h0 using (fun m : ℕ => not_forall.mp (h0 m))
  let Kh' : ∀ m k, EventData.ObservedHistory.{u} := fun m k =>
    ((F.tower.history (ind m k)).rescale (c m k) (hc m k)).toHistory
  change ∀ m, ¬ (let Kh : ℕ → EventData.ObservedHistory.{u} := Kh' m; _) at h0
  choose Tn h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose pT h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hTc h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose aSeed h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose haT h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hclock h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hone h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hsm h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hvol h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hTn2 h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hnrS h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose seedTrace h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose σ h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose y h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose R h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hsT h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose has h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose L h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hRdef h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hRpos h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hRr h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hL h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hsel h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hgood h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose haS h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hTnS h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hroom h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hradii h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hgate h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hceil h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose i h0 using (fun m : ℕ => not_forall.mp (h0 m))
  choose hi h0 using (fun m : ℕ => not_forall.mp (h0 m))
  simp -zetaDelta only [not_forall, Filter.not_eventually, exists_prop] at h0
  have hbad := h0
  have hsep1 : ∀ m, ∀ᶠ k in atTop, ∀ b, 2 * max (3 / ((1 : ℝ) / 100) ^ 2) (1 * R m k) <
      (((records (ind m k) (i m k)).rescale (c m k) (hc m k)).static b).neck.scale := by
    intro m
    filter_upwards [hsepWK (ind m) (c m) (hc m) (Tn m) (pT m) (hTc m) (aSeed m) (haT m)
      (hclock m) (hone m) (hsm m) (seedTrace m) (σ m) (y m) (R m) (hsT m) (has m) (L m)
      (hRdef m) (hRpos m) (hRr m) (hL m) (hsel m) (hgood m) (haS m) (hTnS m) (hroom m)
      (hradii m) (i m) (hi m) 1 one_pos 1 zero_le_one] with k hk b
    refine hk (i m k) b ?_
    exact (sub_lt_self _ (one_div_pos.mpr (hRpos m k))).trans_eq (hi m k)
  have hΘk : ∀ m, ∀ᶠ k in atTop, Θ m ≤ c m k * (Tn m k : ℝ) := fun m => by
    obtain ⟨N, hN⟩ := exists_nat_ge (Θ m)
    filter_upwards [eventually_ge_atTop N] with k hk
    have h1 : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hN, h1, hTc m k]
  obtain ⟨κ, hκ⟩ := DifferentialGeometry.Analysis.Calculus.exists_diag_pick hbad
    (E := fun m T k => (aSeed m k : ℝ) ≤ σ m k - T / R m k ∧
      (Tn m k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ m k : ℝ) - T / R m k)
    (Fd := fun m T k => T + 1 ≤ L m k ∧
      T ≤ R m k * ((σ m k : ℝ) - ((Tn m k : ℝ) - 1 ^ (2 : ℕ) / 2)) ∧
      T ≤ 1 / 200 * Real.sqrt (R m k) ∧
      (∀ b, 2 * max (3 / ((1 : ℝ) / 100) ^ 2) (1 * R m k) <
        (((records (ind m k) (i m k)).rescale (c m k) (hc m k)).static b).neck.scale) ∧
      (riemannianEDistOf ((Kh' m k).stageMetric ((Kh' m k).activeStage (σ m k)) (σ m k))
          ((seedTrace m k).point ((Kh' m k).activeStage (σ m k))
            ((Kh' m k).activeStage_mono (has m k)) ((Kh' m k).activeStage_mono (hsT m k)))
            (y m k) +
        ENNReal.ofReal ((L m k + 1) / Real.sqrt (R m k)) ≤ ENNReal.ofReal ((Aseed + 3) * 1)) ∧
      Θ m ≤ c m k * (Tn m k : ℝ) ∧ 2 * m + 1 ≤ k)
    (fun m T hT => (haS m T hT).and (hTnS m T hT))
    (fun m T => ((hL m).eventually_ge_atTop (T + 1)).and (((hroom m).eventually_ge_atTop T).and
      (((hradii m).eventually_ge_atTop T).and ((hsep1 m).and ((hgate m).and
        ((hΘk m).and (eventually_ge_atTop (2 * m + 1))))))))
  have hmk : ∀ m : ℕ, (m : ℝ) ≤ (κ m : ℝ) := fun m => by exact_mod_cast (hκ m).2.2.2
  have hRpos' : ∀ m, 0 < R m (κ m) := fun m => hRpos m (κ m)
  have hTc' : ∀ m : ℕ, (m : ℝ) + 1 ≤ c m (κ m) * (Tn m (κ m) : ℝ) := fun m =>
    le_trans (by linarith only [hmk m]) (hTc m (κ m))
  have hRr' : ∀ m : ℕ, (m : ℝ) + 1 ≤ R m (κ m) := fun m =>
    le_trans (by linarith only [hmk m]) (hRr m (κ m))
  have hL' : Tendsto (fun m => L m (κ m)) atTop atTop :=
    DifferentialGeometry.Analysis.Calculus.tendsto_of_diag fun m => by linarith only [(hκ m).2.2.1.1]
  have hroom' : Tendsto (fun m => R m (κ m) * ((σ m (κ m) : ℝ) -
      ((Tn m (κ m) : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop :=
    DifferentialGeometry.Analysis.Calculus.tendsto_of_diag
      (L := fun m k => R m k * ((σ m k : ℝ) - ((Tn m k : ℝ) - 1 ^ (2 : ℕ) / 2)))
      fun m => (hκ m).2.2.1.2.1
  have hradii' : Tendsto (fun m => 1 / 200 * Real.sqrt (R m (κ m))) atTop atTop :=
    DifferentialGeometry.Analysis.Calculus.tendsto_of_diag (L := fun m k => 1 / 200 * Real.sqrt (R m k))
      fun m => (hκ m).2.2.1.2.2.1
  have haS' : ∀ T : ℝ, 0 < T → ∀ᶠ m in atTop,
      (aSeed m (κ m) : ℝ) ≤ σ m (κ m) - T / R m (κ m) :=
    DifferentialGeometry.Analysis.Calculus.eventually_of_diag
      (E := fun m T k => (aSeed m k : ℝ) ≤ σ m k - T / R m k)
      (fun m T T' k hTT' h => le_trans h (by
        have := div_le_div_of_nonneg_right hTT' (hRpos m k).le
        linarith only [this])) fun m => (hκ m).2.1.1
  have hTnS' : ∀ T : ℝ, 0 < T → ∀ᶠ m in atTop,
      (Tn m (κ m) : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ m (κ m) : ℝ) - T / R m (κ m) :=
    DifferentialGeometry.Analysis.Calculus.eventually_of_diag
      (E := fun m T k => (Tn m k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ m k : ℝ) - T / R m k)
      (fun m T T' k hTT' h => le_trans h (by
        have := div_le_div_of_nonneg_right hTT' (hRpos m k).le
        linarith only [this])) fun m => (hκ m).2.1.2
  let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun m =>
    (F.tower.history (ind m (κ m))).rescale (c m (κ m)) (hc m (κ m))
  have hasl : ∀ m, (aSeed m (κ m) : ℝ) < σ m (κ m) := fun m => by
    have h1 := (hκ m).2.1.1
    have h2 : 0 < ((m : ℝ) + 1) / R m (κ m) := div_pos (by positivity) (hRpos m (κ m))
    linarith only [h1, h2]
  have hf : ∀ m, (K m).toHistory.activeStage (aSeed m (κ m)) ≤ (i m (κ m)).castSucc := fun m =>
    EventData.ObservedHistory.activeStage_le_castSucc (K m).toHistory (i m (κ m)) (aSeed m (κ m))
      ((hasl m).trans_eq (hi m (κ m)))
  have hl : ∀ m, (i m (κ m)).succ ≤ (K m).toHistory.activeStage (Tn m (κ m)) := fun m =>
    (EventData.ObservedHistory.activeStage_eq_succ_of_time (K m).toHistory (i m (κ m)) (σ m (κ m)) (hi m (κ m))).symm.le.trans
      ((K m).toHistory.activeStage_mono (hsT m (κ m)))
  obtain ⟨pm, t, y', hat, hts, hB, hy', hclose, hcompR, hgood'⟩ := hE1 (eps := ε) (C1' := C1)
    (C2' := C2) (Ctime' := Ctime) K (fun m => i m (κ m))
    (q := fun m => pF.rescale (c m (κ m)) (hc m (κ m)))
    (fun m => (records (ind m (κ m)) (i m (κ m))).rescale (c m (κ m)) (hc m (κ m)))
    (fun m => Tn m (κ m)) (fun m => aSeed m (κ m)) (fun m => σ m (κ m))
    (fun m => haT m (κ m)) (fun m => hsT m (κ m)) (fun m => has m (κ m))
    (fun m => pT m (κ m)) (fun m => seedTrace m (κ m)) (fun m => y m (κ m))
    (fun m => R m (κ m)) (fun m => L m (κ m)) hRpos'
    (fun m => by linarith only [(hκ m).2.2.1.1, hmk m, (by positivity : (0 : ℝ) ≤ m)])
    hasl (fun m => hi m (κ m)) hf hl
    (fun m => ((records (ind m (κ m)) (i m (κ m))).rescale (c m (κ m))
      (hc m (κ m))).old_eq_retained)
    (fun m b => ((records (ind m (κ m)) (i m (κ m))).static b).hasCanonicalWindow_rescale
      (hcanF _ _ b) _ _)
    (fun _ => hacc) (fun _ => hord) (fun _ => hrad)
    (fun m b => by
      refine scalar_lt_half_scale_of_sep_seed ((hκ m).2.2.1.2.2.2.1 b) ?_
      have h1 := EventData.ObservedHistory.seed_scalar_le_of_smallParabolic (K m).toHistory (haT m (κ m))
        (hsm m (κ m)) (hclock m (κ m)) (seedTrace m (κ m)) (σ m (κ m)) (has m (κ m))
        (hsT m (κ m)) (i m (κ m)).succ
        (EventData.ObservedHistory.activeStage_eq_succ_of_time (K m).toHistory (i m (κ m)) (σ m (κ m)) (hi m (κ m)))
        ((hf m).trans (Fin.castSucc_lt_succ (i := i m (κ m))).le) (hl m)
      rw [hi m (κ m), EventData.ObservedHistory.stageMetric_succ_time] at h1
      exact h1.trans (by norm_num))
    (fun m wp hwp b => by
      refine scalar_lt_half_scale_of_sep ((hκ m).2.2.1.2.2.2.1 b) ?_
      have h := EventData.ObservedHistory.scalar_eq_of_heq (K m).toHistory (i m (κ m))
        (hi m (κ m)) hwp
      rw [← hRdef m (κ m)] at h
      rw [← h]
      linarith only)
    (fun m => hgood m (κ m))
    (fun m pm' t' =>
      (∃ wp : ((K m).toHistory.stage (i m (κ m)).succ).Carrier, HEq (y m (κ m)) wp ∧
        ((K m).toHistory.event (i m (κ m))).RegularCrossing pm' wp) ∧
      ((K m).time (i m (κ m)).castSucc < t' ∧ t' < (K m).time (i m (κ m)).succ) ∧
      (∀ (tt : Icc (0 : ℝ) (K m).toHistory.horizon), (tt : ℝ) = t' →
        ∀ yy : ((K m).toHistory.stageAt tt).Carrier, HEq yy pm' →
          metricScalarAt ((K m).toHistory.stageMetric ((K m).toHistory.activeStage tt) tt) yy <
            2 * R m (κ m)) ∧
      (∀ (tt : Icc (0 : ℝ) (K m).toHistory.horizon), (tt : ℝ) = t' →
        ∀ yy : ((K m).toHistory.stageAt tt).Carrier, HEq yy pm' →
          R m (κ m) / 2 <
            metricScalarAt ((K m).toHistory.stageMetric ((K m).toHistory.activeStage tt) tt) yy) ∧
      ∃ tt : Icc (0 : ℝ) (K m).toHistory.horizon, (tt : ℝ) = t' ∧
        ∃ yy : ((K m).toHistory.stageAt tt).Carrier, HEq yy pm' ∧
          ¬ (K m).toHistory.isTracedRegion tt yy (r / Real.sqrt (R m (κ m)))
            (T / R m (κ m)) ((m : ℝ) * R m (κ m)))
    (fun m => by
      obtain ⟨p', q, hq, hcr, hfr⟩ := (hκ m).1
      refine ⟨p', q, hq, hcr, ?_⟩
      have hR2 : metricScalarAt ((K m).toHistory.event (i m (κ m))).outputMetric q <
          2 * R m (κ m) := by
        have h := EventData.ObservedHistory.scalar_eq_of_heq (K m).toHistory (i m (κ m))
          (hi m (κ m)) hq
        rw [← hRdef m (κ m)] at h
        rw [← h]
        linarith only [hRpos m (κ m)]
      have hcmp := EventData.ObservedHistory.eventually_centerScalar_lt_of_regularCrossing
        (K m).toHistory (i m (κ m)) hcr hR2
      have hR3 : R m (κ m) / 2 <
          metricScalarAt ((K m).toHistory.event (i m (κ m))).outputMetric q := by
        have h := EventData.ObservedHistory.scalar_eq_of_heq (K m).toHistory (i m (κ m))
          (hi m (κ m)) hq
        rw [← hRdef m (κ m)] at h
        rw [← h]
        linarith only [hRpos m (κ m)]
      have hcmpL := eventually_centerScalar_gt_of_regularCrossing
        (K m).toHistory (i m (κ m)) hcr hR3
      have hslab : ∀ᶠ t' in 𝓝[<] (K m).time (i m (κ m)).succ,
          t' ∈ Ioo ((K m).time (i m (κ m)).castSucc) ((K m).time (i m (κ m)).succ) :=
        Ioo_mem_nhdsLT ((K m).time_strictMono (Fin.castSucc_lt_succ (i := i m (κ m))))
      exact (hfr.and_eventually (hcmp.and (hcmpL.and hslab))).mono fun t' h =>
        ⟨⟨q, hq, hcr⟩, h.2.2.2, h.2.1, h.2.2.1, h.1⟩)
  have hcross := fun k => (hB k).1
  have hslab := fun k => (hB k).2.1
  have hcmp := fun k => (hB k).2.2.1 (t k) rfl (y' k) (hy' k)
  have hcmpL := fun k => (hB k).2.2.2.1 (t k) rfl (y' k) (hy' k)
  have hbadTR : ∀ k, ¬ (K k).toHistory.isTracedRegion (t k) (y' k) (r / Real.sqrt (R k (κ k)))
      (T / R k (κ k)) ((k : ℝ) * R k (κ k)) := by
    intro k
    obtain ⟨tt, htt, yy, hyy, hn⟩ := (hB k).2.2.2.2
    obtain rfl : tt = t k := Subtype.ext htt
    obtain rfl : yy = y' k := eq_of_heq (hyy.trans (hy' k).symm)
    exact hn
  exact hcont (fun m => ind m (κ m)) (fun m => c m (κ m)) (fun m => hc m (κ m))
    (fun m => Tn m (κ m)) (fun m => pT m (κ m)) hTc' (fun m => aSeed m (κ m))
    (fun m => haT m (κ m)) (fun m => hclock m (κ m)) (fun m => hone m (κ m))
    (fun m => hsm m (κ m)) (fun m => hvol m (κ m)) (fun m => hTn2 m (κ m))
    (fun m => hnrS m (κ m)) (fun m => seedTrace m (κ m)) (fun m => σ m (κ m))
    (fun m => y m (κ m)) (fun m => R m (κ m)) (fun m => hsT m (κ m)) (fun m => has m (κ m))
    (fun m => L m (κ m)) (fun m => hRdef m (κ m)) hRpos' hRr' hL' (fun m => hsel m (κ m))
    (fun m => hgood m (κ m)) haS' hTnS' hroom' hradii'
    (fun m => (hκ m).2.2.1.2.2.2.2.1) (fun m => hceil m (κ m)) (fun m => i m (κ m))
    (fun m => hi m (κ m)) pm t y' hat hts hy' hcross hslab hclose hcompR hcmp hcmpL hgood' hbadTR
    (fun m => (hκ m).2.2.1.2.2.2.2.2.1) (fun m => by
      have h1 : (2 * m + 1 : ℕ) ≤ κ m := (hκ m).2.2.1.2.2.2.2.2.2
      have h2 : (2 : ℝ) * m + 1 ≤ (κ m : ℝ) := by exact_mod_cast h1
      linarith only [h2, hRr m (κ m)])

end DifferentialGeometry.RicciFlow.LongTime

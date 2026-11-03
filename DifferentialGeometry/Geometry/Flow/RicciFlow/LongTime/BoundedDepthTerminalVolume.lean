module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BackwardTraceChainCaptureLateRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistoryTerminalVolumeWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.ParabolicTerminalBallFlowWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TracedTerminalCompactness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

local instance BoundedDepthTerminalVolume.instSigmaCompactSpaceSubtypeCarrierMemOpensTerminalRegularOpen {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

open ObservedHistory in
theorem RetainedCoreHistory.normalized_terminal_volume_of_fixed_depth
    (Phi : ℝ → ℝ) (hPhi : Perelman.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → RetainedCoreHistory.{u})
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.base.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hs : ∀ n, (H n).horizon < s n)
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (U : ∀ n, Set ((H n).stage (Fin.last (H n).eventCount)).Carrier) (c : ℕ → ℝ)
    {β : ℝ} (hβ : 0 < β)
    (hdepth : ∀ᶠ n in atTop, β ≤ Q n * (s n - c n))
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U n, ∀ A : BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
        (Fin.le_last first) z,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ), c n ≤ t →
      q n < ((H n).toHistory.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (Fin.le_last _)) →
      |derivWithin (fun v => ((H n).toHistory.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (Fin.le_last _))) (Iic t) t| ≤
        C * ((H n).toHistory.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (hfinal : ∀ n, ∀ y ∈ U n,
      ∀ t ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (s n), c n ≤ t →
      q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount,
      Perelman.PhiAlmostNonnegative ((H n).toHistory.event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (c n)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩ Ici (c n)) Phi)
    {rho : ℝ}
    (hU : ∀ n, ∀ y ∈ riemannianBallOf
      (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) rho, y.val ∈ U n)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ first : Fin ((H n).eventCount + 1),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
              (Fin.le_last first) y.val)) ∧
          (H n).time first ≤ s n - θ / Q n)
    {κ σ₀ : ℝ} (σ : ℕ → ℝ) (hκ : 0 < κ) (hσ₀ : 0 < σ₀)
    (hσQ : ∀ n, σ₀ ≤ σ n * Real.sqrt (Q n))
    (htested : ∀ n (t : ℝ) (ht : (H n).horizon < t) (hts : t < s n), c n ≤ t →
      let A := (H n).extendHorizon t ht.le
        ((G n).closedPrefix t ((H n).time_le_horizon.trans_lt ht) hts) (hinit n)
      let time : Icc (0 : ℝ) A.horizon := ⟨t, (H n).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ z ∈ U n, ∀ (y : (A.toHistory.stageAt time).Carrier), HEq y z →
      ∀ (b : ℝ), 0 < b → b ≤ σ n →
        A.toHistory.isParabolicallyRmControlledBall time y b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
                y b)) :
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ J : ℝ, 0 ≤ J →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * J ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) r,
        ENNReal.ofReal (κ' * a ^ 3) ≤ riemannianVolumeMeasure ThreeModel (G n).terminalRegularOpen
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric)
          (riemannianBallOf (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric)
            y a) := by
  intro r R hr hrR hRrho J hJ
  obtain ⟨b, A, θ1, hb, hbr, hA, hθ1, hbudget1, hbuf⟩ := hbuffer r hr (hrR.trans hRrho)
  obtain ⟨θ0, hθ0, hθ01, hθ0β⟩ : ∃ θ0 : ℝ, 0 < θ0 ∧ θ0 ≤ θ1 ∧ θ0 ≤ β :=
    ⟨min θ1 β, lt_min hθ1 hβ, min_le_left _ _, min_le_right _ _⟩
  have hbudget : 6 * C * (A * θ0) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ01 (zero_le_one.trans hA))
      (mul_nonneg (by norm_num) C.coe_nonneg)).trans hbudget1
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hAp
  have hgap : 0 < R - r := sub_pos.mpr hrR
  let a0 := min (b / 2) (min (R - r) (min σ₀ (min 1 (1 / (J + 1)))))
  have ha0 : 0 < a0 := by
    dsimp [a0]
    exact lt_min (half_pos hb)
      (lt_min hgap (lt_min hσ₀ (lt_min one_pos (one_div_pos.mpr (by linarith only [hJ])))))
  have ha0b : a0 ≤ b / 2 := min_le_left _ _
  have ha0R : a0 ≤ R - r := (min_le_right _ _).trans (min_le_left _ _)
  have ha0σ : a0 ≤ σ₀ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha01 : a0 ≤ 1 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have ha0J : a0 ≤ 1 / (J + 1) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  let θ := min (A * θ0) ((a0 * Real.sqrt A) ^ 2)
  have hθ : 0 < θ := by
    dsimp [θ]
    exact lt_min (mul_pos hAp hθ0) (pow_pos (mul_pos ha0 hsqrtA) 2)
  have hθA : θ ≤ A * θ0 := min_le_left _ _
  obtain ⟨α, hα, _, hαθ, hball⟩ :=
    exists_uniform_parabolically_controlled_incoming_terminal_ball_radius_window
      hPhi hθ
  have hαa0 : α ≤ a0 * Real.sqrt A := by
    have hh : α ^ 2 ≤ (a0 * Real.sqrt A) ^ 2 := hαθ.trans (min_le_right _ _)
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα.le).symm
      _ ≤ Real.sqrt ((a0 * Real.sqrt A) ^ 2) := Real.sqrt_le_sqrt hh
      _ = a0 * Real.sqrt A := Real.sqrt_sq (mul_nonneg ha0.le hsqrtA.le)
  let a := α / Real.sqrt A
  have ha : 0 < a := div_pos hα hsqrtA
  have haa0 : a ≤ a0 := (div_le_iff₀ hsqrtA).mpr hαa0
  have hab : a < b := (haa0.trans ha0b).trans_lt (by linarith only [hb])
  have haJ : a * (J + 1) ≤ 1 := (le_div_iff₀ (by linarith only [hJ])).mp (haa0.trans ha0J)
  have ha1 : a ≤ 1 := haa0.trans ha01
  have hasmall : a ^ 4 * J ^ 2 ≤ 1 := by
    have h1 : a ^ 2 ≤ a := by
      calc a ^ 2 = a * a := by rw [pow_two]
        _ ≤ 1 * a := mul_le_mul_of_nonneg_right ha1 ha.le
        _ = a := one_mul a
    have h2 : a ^ 2 * J ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 hJ).trans
        ((mul_le_mul_of_nonneg_left (by linarith only [hJ]) ha.le).trans haJ)
    have hh := pow_le_pow_left₀ (mul_nonneg (sq_nonneg a) hJ) h2 2
    calc a ^ 4 * J ^ 2 = (a ^ 2 * J) ^ 2 := by ring
      _ ≤ 1 ^ 2 := hh
      _ = 1 := by norm_num
  refine ⟨a, κ, ha, hκ, by linarith only [haa0.trans ha0R], hasmall, ?_⟩
  filter_upwards [hbuf, hdepth] with n hn hβn y hy
  obtain ⟨first, htrace, hstart1⟩ := hn.2.2
  have hQp : 0 < Q n := zero_lt_one.trans_le (hQ n)
  have hstart : (H n).time first ≤ s n - θ0 / Q n :=
    hstart1.trans (sub_le_sub_left (div_le_div_of_nonneg_right hθ01 hQp.le) _)
  have hAQ : 1 ≤ A * Q n := (hQ n).trans (le_mul_of_one_le_left hQp.le hA)
  have hsqrtQ : 0 < Real.sqrt (Q n) := Real.sqrt_pos.mpr hQp
  have hsub : riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n)) ⊆
      riemannianClosedBallOf (scaleMetric (Q n) hQp (L n).metric) (x n) (r + b) := by
    have heq : riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n)) =
        riemannianClosedBallOf (scaleMetric (Q n) hQp (L n).metric) y b := by
      rw [← riemannianClosedBallOf_scaleMetric (Q n) hQp]
      congr 1
      exact mul_div_cancel₀ b hsqrtQ.ne'
    rw [heq]
    exact riemannianClosedBallOf_subset_of_add_radius_le _ hr.le hb.le le_rfl hy
  have hrho : 0 < rho := hr.trans (hrR.trans hRrho)
  have hyU : ∀ z ∈ riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n)), z.val ∈ U n :=
    fun z hz => hU n z (riemannianClosedBallOf_subset_riemannianBallOf _ _ hbr hrho (hsub hz))
  have hcompact : IsCompact (riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n))) :=
    hn.1.of_isClosed_subset
      (Geometry.Metric.isClosed_riemannianClosedBallOf (L n).metric y _) hsub
  have hradius : α / Real.sqrt (A * Q n) = a / Real.sqrt (Q n) := by
    rw [Real.sqrt_mul hAp.le]
    dsimp [a]
    rw [div_div]
  have hstart' : (H n).time first ≤ s n - θ / (A * Q n) := by
    have hh : θ / (A * Q n) ≤ θ0 / Q n := by
      have hh := div_le_div_of_nonneg_right hθA (mul_pos hAp hQp).le
      have heq : A * θ0 / (A * Q n) = θ0 / Q n :=
        mul_div_mul_left θ0 (Q n) hAp.ne'
      rwa [heq] at hh
    exact hstart.trans (sub_le_sub_left hh _)
  have hwn : c n ≤ s n - θ / (A * Q n) := by
    have hθβ : θ / A ≤ β := (div_le_iff₀ hAp).mpr
      (hθA.trans ((mul_comm A θ0).trans_le (mul_le_mul_of_nonneg_right hθ0β hAp.le)))
    have h1 : θ ≤ Q n * (s n - c n) * A := (div_le_iff₀ hAp).mp (hθβ.trans hβn)
    have h2 : θ / (A * Q n) ≤ s n - c n := by
      rw [div_le_iff₀ (mul_pos hAp hQp)]
      calc θ ≤ Q n * (s n - c n) * A := h1
        _ = (s n - c n) * (A * Q n) := by ac_rfl
    linarith only [h2]
  have hIci : Ici (s n - θ / (A * Q n)) ⊆ Ici (c n) := Ici_subset_Ici.mpr hwn
  have hbudget' : 6 * C * θ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hθA (mul_nonneg (by norm_num) C.coe_nonneg)).trans hbudget
  obtain ⟨p, S, _, _, _, _, hslabs, hlast, B, _, hBRadius, hB, _, himage, _, _⟩ :=
    hball (H n).toHistory first (Fin.last (H n).eventCount) (Fin.le_last first) (G n) (L n) y
      hAQ (hinit n) (div_pos hb hsqrtQ) hcompact (U n) hyU (hq n)
      ((hqQ n).trans (le_mul_of_one_le_left hQp.le hA))
      (fun j hf _ z hz B t ht hct => hderiv n j first hf z hz B t ht (hwn.trans hct))
      (fun z hz t ht hct => hfinal n z.val (hyU z hz) t ht (hwn.trans hct))
      (fun j _ _ => Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinch n j)
        (inter_subset_inter_right _ hIci))
      (Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinchFinal n)
        (inter_subset_inter_right _ hIci))
      (fun z hz => hn.2.1 z (hsub hz)) (fun z hz => htrace z (hsub hz)) hstart' hbudget'
      (by rw [hradius]; exact (div_lt_div_iff_of_pos_right hsqrtQ).mpr hab)
  have hBr : B.radius = a / Real.sqrt (Q n) := hBRadius.trans hradius
  have hBσ : B.radius ≤ σ n := by
    rw [hBr, div_le_iff₀ hsqrtQ]
    exact (haa0.trans ha0σ).trans (hσQ n)
  exact (H n).normalized_terminal_volume_ball_ge_of_tested_incomingFootprint_flow_ball_window
    (G n) (L n) (hinit n) (hs n) first
    (riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n))) hstart'
    (sub_le_self _ (div_nonneg hθ.le (mul_pos hAp hQp).le)) S
    (fun j hf => hslabs j hf (Fin.le_last _)) hlast (U n) (x n) y
    (hU n y (riemannianClosedBallOf_subset_riemannianBallOf _ _ (hrR.trans hRrho) hrho hy))
    hQp hr.le
    (by linarith only [hab.le]) B hB hBr hn.1 hy (by simpa only [hBRadius] using himage) hBσ
    (fun t ht hts hct => htested n t ht hts (hwn.trans hct))

end DifferentialGeometry.RicciFlow.Surgery.Topology

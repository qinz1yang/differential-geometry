module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornFineCutNecks
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsingToSlab
public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HornSeparationSliceTransfer
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarSeparation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalNeckNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCoreFrontierDistance

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.ofReal_lt_riemannianEDistOf_of_gradientBoundBefore
    (L : G.TerminalLimitMetric) {Cgrad : ℝ≥0} {q M A : ℝ} (hqM : q ≤ M) (hM : 0 < M)
    (hA : 0 < A) (hgrad : G.GradientBoundBefore Cgrad q s) (x w : G.terminalRegularOpen)
    (hw : metricScalarAt L.metric w ≤ M) (hx7 : 7 * M ≤ metricScalarAt L.metric x)
    (hx : 18 * A ^ 2 * M ≤ localPropagationRadius Cgrad ^ 2 * metricScalarAt L.metric x) :
    ENNReal.ofReal (2 * A / Real.sqrt (metricScalarAt L.metric x)) <
      riemannianEDistOf L.metric x w := by
  have hCnonneg : 0 ≤ (Cgrad : ℝ) := Cgrad.coe_nonneg
  have hrad_sq : (localPropagationRadius (Cgrad : ℝ)) ^ 2 =
      1 / (400 * ((Cgrad : ℝ) + 1) ^ 2) := by
    unfold localPropagationRadius
    field_simp
    ring
  have hx_lower : 7200 * A ^ 2 * M * ((Cgrad : ℝ) + 1) ^ 2 ≤
      metricScalarAt L.metric x := by
    rw [hrad_sq] at hx
    have hden : 0 < 400 * ((Cgrad : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hx hden.le
    field_simp [hden.ne'] at this
    nlinarith
  have hx' : 2 * M * (1 + Cgrad * (2 * A)) ^ 2 <
      metricScalarAt L.metric x := by
    by_cases hcase : (1 : ℝ) / 50 ≤ (Cgrad : ℝ) * A
    · have hsquare : ((Cgrad : ℝ) * A) ^ 2 ≤ A ^ 2 * ((Cgrad : ℝ) + 1) ^ 2 := by
        have hle : (Cgrad : ℝ) * A ≤ A * ((Cgrad : ℝ) + 1) := by
          nlinarith [hA.le, hCnonneg]
        have hnn : 0 ≤ (Cgrad : ℝ) * A := mul_nonneg hCnonneg hA.le
        have hsq := sq_le_sq' (by nlinarith [hnn]) hle
        simpa only [mul_pow] using hsq
      have hcompare : 2 * (1 + (Cgrad : ℝ) * (2 * A)) ^ 2 ≤
          7000 * ((Cgrad : ℝ) * A) ^ 2 := by
        ring_nf
        nlinarith only [sq_nonneg ((Cgrad : ℝ) * A - 1 / 50), hcase]
      have hcompareM : 2 * M * (1 + Cgrad * (2 * A)) ^ 2 ≤
          7000 * ((Cgrad : ℝ) * A) ^ 2 * M := by
        nlinarith [hcompare, hM.le]
      have hsquareM : 7000 * ((Cgrad : ℝ) * A) ^ 2 * M ≤
          7000 * A ^ 2 * M * ((Cgrad : ℝ) + 1) ^ 2 := by
        nlinarith [hsquare, hM.le]
      have hlower : 7000 * A ^ 2 * M * ((Cgrad : ℝ) + 1) ^ 2 <
          metricScalarAt L.metric x := by
        have hpos : 0 < A ^ 2 * M * ((Cgrad : ℝ) + 1) ^ 2 := by positivity
        nlinarith [hx_lower]
      exact lt_of_le_of_lt (le_trans hcompareM hsquareM) hlower
    · have hcase' : (Cgrad : ℝ) * A < 1 / 50 := lt_of_not_ge hcase
      have hthr : 2 * M * (1 + Cgrad * (2 * A)) ^ 2 < 7 * M := by
        have hsquare : (1 + (Cgrad : ℝ) * (2 * A)) ^ 2 < (26 / 25 : ℝ) ^ 2 := by
          have htwo : (Cgrad : ℝ) * (2 * A) < 2 / 50 := by nlinarith
          have hpos : 0 ≤ 1 + (Cgrad : ℝ) * (2 * A) := by positivity
          nlinarith
        nlinarith
      linarith
  have hxM : 2 * M < metricScalarAt L.metric x := by
    have hsq : 1 ≤ (1 + (Cgrad : ℝ) * (2 * A)) ^ 2 := by
      have hCA : 0 ≤ (Cgrad : ℝ) * (2 * A) := by positivity
      nlinarith [sq_nonneg ((Cgrad : ℝ) * (2 * A)), hCA]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * M)]
  refine DifferentialGeometry.Geometry.Metric.ofReal_lt_riemannianEDistOf_of_inv_sqrt_gap
    (A := 2 * A) L.metric Cgrad.coe_nonneg (by positivity : (0 : ℝ) < 2 * M)
    (by positivity : (0 : ℝ) ≤ 2 * A) hx' ?_
  intro r hr hball
  apply L.inv_sqrt_sub_inv_sqrt_scalar_le_of_gradientBoundBefore (x := x) (y := w) hgrad
  · linarith
  · exact hxM
  · linarith
  · exact hball


theorem TerminalLimitMetric.exists_normalizedNeck_of_eventually_strongNeck
    (L : G.TerminalLimitMetric) {Ctime : ℝ≥0} {q : ℝ} (hq : 0 < q)
    (hderiv : G.DerivativeBoundBefore Ctime q s) {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (hpinch : RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico a s) phi)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x) {εc : ℝ} (hεc : 0 < εc)
    (hεc2 : εc < 1 / 2)
    (hev : ∀ᶠ τ in 𝓝[<] s, Nonempty (RicciFlow.Perelman.CanonicalNeighborhood.StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) (εc / 8) x.1 τ)) :
    ∃ N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric εc (⌊εc⁻¹⌋₊ + 1), N.center = x := by
  obtain ⟨τs, hτs⟩ := (𝓝[<] s).exists_seq_tendsto
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hτs.eventually hev)
  have hτ' : Tendsto (fun n => τs (n + n₀)) atTop (𝓝[<] s) :=
    hτs.comp (tendsto_add_atTop_nat n₀)
  have hinv2 : 2 < εc⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hεc]
    linarith
  have hinv : (εc / 8)⁻¹ = 8 * εc⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
  have hfit : εc⁻¹ + 1 ≤ (εc / 8)⁻¹ := by
    rw [hinv]
    linarith
  have hk : ⌊εc⁻¹⌋₊ + 1 ≤ ⌈(εc / 8)⁻¹⌉₊ := by
    have h1 : ((⌊εc⁻¹⌋₊ : ℕ) : ℝ) + 1 ≤ ((⌈(εc / 8)⁻¹⌉₊ : ℕ) : ℝ) := by
      have hf := Nat.floor_le (inv_nonneg.mpr hεc.le)
      have hc' := Nat.le_ceil ((εc / 8)⁻¹)
      linarith
    exact_mod_cast h1
  obtain ⟨n, N, hN, -, -⟩ := (L.eventually_normalizedNeck_of_strongNecks_of_scalar_control hτ'
    hq (fun y t ht hy => hderiv y t ht hy) hphi hpinch x hx hεc (by linarith) (by linarith)
    hfit _ hk (fun n => (hn₀ (n + n₀) (by omega)).some)).exists
  exact ⟨N, hN⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem exists_terminal_scalar_bound_on_ball_of_slab :
    ∃ εcone : ℝ, 0 < εcone ∧ ∀ (κ C1 C2 : ℝ), 0 < κ → ∀ (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ},
      DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → ∀ ε : ℝ, ε ≤ εcone → ∀ A : ℝ, 0 < A →
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
        (L : G.TerminalLimitMetric)
        (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount)) {q ρ : ℝ}, 1 ≤ q → 0 < ρ →
        H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
        G.DerivativeBoundBefore Ctime q s → G.GradientBoundBefore Cgrad q s →
        H.EventSlabsPinched phi →
        Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
        G.SpatiallyCanonicalBefore ε C1 C2 q s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ρ t₀) →
        ∀ x : G.terminalRegularOpen, 2 * Λ * q ≤ metricScalarAt L.metric x →
          2 * Λ ^ 2 ≤ ρ ^ 2 * metricScalarAt L.metric x →
          2 * Λ < metricScalarAt L.metric x * (s - H.time (Fin.last H.eventCount)) →
          ∀ z ∈ riemannianBallOf L.metric x (5 * A / Real.sqrt (metricScalarAt L.metric x)),
            metricScalarAt L.metric z ≤ 2 * Q * metricScalarAt L.metric x := by
  refine ⟨coneAccuracy, coneAccuracy_pos, fun κ C1 C2 hκ Ctime Cgrad phi hphi ε hε A hA => ?_⟩
  obtain ⟨Q, Λ, hQ1, hΛ1, hQ⟩ :=
    exists_scalar_bound_at_distance_of_slab_window_of_le_coneAccuracy.{u} hε κ C1 C2 hκ
      Ctime Cgrad hphi (6 * A) (by positivity)
  refine ⟨Q, Λ, hQ1, hΛ1, ?_⟩
  intro H hend s G L hG q ρ hq1 hρ hderivH hderivG hgradG hpinchH hpinchG hcan hnc x hxq
    hxρ hxwin z hz
  set R := metricScalarAt L.metric x with hRdef
  have hR : 0 < R := by nlinarith only [hxq, hΛ1, hq1]
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hgap : 2 * Λ / R < s - H.time (Fin.last H.eventCount) :=
    (div_lt_iff₀ hR).mpr (by linarith only [hxwin])
  have hscal := Metric.tendsto_nhds.mp (L.tendsto_metricScalarAt x) (R / 10) (by positivity)
  apply le_of_tendsto (L.tendsto_metricScalarAt z)
  filter_upwards [hscal, L.eventually_riemannianEDistOf_lt x z hz,
    Ioo_mem_nhdsLT
      (show H.time (Fin.last H.eventCount) + 2 * Λ / R < s by linarith only [hgap])]
    with t ht hdt hlate
  rw [Real.dist_eq] at ht
  have hts : t < s := hlate.2
  have hΛR : 0 < 2 * Λ / R := by positivity
  have hT : H.time (Fin.last H.eventCount) < t := by linarith only [hlate.1, hΛR]
  have hRt1 := abs_lt.mp ht
  set Rt := metricScalarAt (G.flow.metric t) (x : (H.stage (Fin.last H.eventCount)).Carrier)
    with hRt
  have hRtlo : 9 / 10 * R ≤ Rt := by linarith only [hRt1.1]
  have hRthi : Rt ≤ 11 / 10 * R := by linarith only [hRt1.2]
  have hRtpos : 0 < Rt := by linarith only [hRtlo, hR]
  let S := G.closedPrefix t hT hts
  have hΛq : Λ * q < S.flow.scalar t x.1 := by
    change Λ * q < Rt
    linarith only [hRtlo, hxq, hR]
  have hwin : H.time (Fin.last H.eventCount) ≤ t - Λ / S.flow.scalar t x.1 := by
    change H.time (Fin.last H.eventCount) ≤ t - Λ / Rt
    have hdiv : Λ / Rt ≤ 2 * Λ / R := by
      rw [div_le_div_iff₀ hRtpos hR]
      nlinarith only [hRtlo, hΛ1, hR]
    linarith only [hlate.1, hdiv]
  have hρt : Λ ≤ ρ * Real.sqrt (S.flow.scalar t x.1) := by
    change Λ ≤ ρ * Real.sqrt Rt
    have hsq : Λ ^ 2 ≤ (ρ * Real.sqrt Rt) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hRtpos.le]
      have hρRt := mul_le_mul_of_nonneg_left hRtlo (sq_nonneg ρ)
      nlinarith only [hxρ, hρRt]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hzball : z.1 ∈ riemannianBallOf (S.flow.metric t) x.1
      (6 * A / Real.sqrt (S.flow.scalar t x.1)) := by
    change riemannianEDistOf (G.flow.metric t) x.1 z.1 <
      ENNReal.ofReal (6 * A / Real.sqrt Rt)
    have hsRt : 0 < Real.sqrt Rt := Real.sqrt_pos.mpr hRtpos
    have hsqrt : Real.sqrt Rt ≤ 6 / 5 * Real.sqrt R := by
      have hsq : Real.sqrt Rt ^ 2 ≤ (6 / 5 * Real.sqrt R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hRtpos.le, Real.sq_sqrt hR.le]
        linarith only [hRthi, hR]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    have hrad : 5 * A / Real.sqrt R ≤ 6 * A / Real.sqrt Rt := by
      rw [div_le_div_iff₀ hsR hsRt]
      nlinarith only [hsqrt, hA]
    exact hdt.trans_le (ENNReal.ofReal_le_ofReal hrad)
  have hball := hQ H hend S hG x.1 q ρ hq1 hΛq hwin
    (fun y hy => hcan y t ⟨hT, hts⟩ hy) hderivH
    (fun y t' ht' hy => hderivG y t' ⟨ht'.1, ht'.2.trans hts⟩ hy)
    (fun y t' ht' hy => hgradG y t' ⟨ht'.1, ht'.2.trans hts⟩ hy) hpinchH
    (fun t' ht' => hpinchG t' ⟨ht'.1, ht'.2.trans hts⟩)
    (fun T hT' hTs hTle => hnc t ⟨hT, hts⟩ T hT' (hTs.trans hts) hTle) hρt z.1 hzball
  change metricScalarAt (G.flow.metric t) z.1 ≤ Q * Rt at hball
  change metricScalarAt (G.flow.metric t) z.1 ≤ 2 * Q * R
  calc
    metricScalarAt (G.flow.metric t) z.1 ≤ Q * Rt := hball
    _ ≤ Q * (2 * R) := mul_le_mul_of_nonneg_left
      (by linarith only [hRthi, hR]) (by linarith only [hQ1])
    _ = 2 * Q * R := by ring

theorem eventually_strongNeck_of_terminal_window
    (H : RetainedCoreHistory.{u}) (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {κ ρ δ Q₀ θ : ℝ} (hκ : 0 < κ) {phi : ℝ → ℝ}
    (hpinch : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi)
    (hnc : ∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
      H.TerminalNoncollapsedBefore hend G hG κ ρ t₀)
    (x : G.terminalRegularOpen) (hθ : 0 < θ) (hR : 0 < metricScalarAt L.metric x)
    (hQ₀ : 2 * Q₀ ≤ metricScalarAt L.metric x)
    (hlong : 4 * θ ≤ metricScalarAt L.metric x * (s - H.time (Fin.last H.eventCount)))
    (hev : ∀ᶠ τ in 𝓝[<] s, Q₀ ≤ G.flow.scalar τ x.1 →
      H.time (Fin.last H.eventCount) ≤ τ - θ / G.flow.scalar τ x.1 →
      Perelman.PhiAlmostNonnegative G.flow (Icc (τ - θ / G.flow.scalar τ x.1) τ) phi →
      (∀ (τ' : (Analysis.TimeInterval.RealTimeInterval.closedOpen _ s G.lt).FlowTime)
        (B : Noncollapsing.FlowMetricBall G.flow τ'),
        τ - θ / G.flow.scalar τ x.1 ≤ τ' → (τ' : ℝ) ≤ τ → B.radius ≤ ρ →
          B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed κ) →
      Nonempty (Perelman.CanonicalNeighborhood.StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) δ x.1 τ)) :
    ∀ᶠ τ in 𝓝[<] s, Nonempty (Perelman.CanonicalNeighborhood.StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) δ x.1 τ) := by
  set R := metricScalarAt L.metric x with hRdef
  have hlate : H.time (Fin.last H.eventCount) + 2 * θ / R < s := by
    have h : 2 * θ / R < s - H.time (Fin.last H.eventCount) := by
      rw [div_lt_iff₀ hR]
      linarith only [hlong, hθ]
    linarith only [h]
  have hscal := Metric.tendsto_nhds.mp (L.tendsto_metricScalarAt x) (R / 10) (by positivity)
  filter_upwards [hev, hscal, Ioo_mem_nhdsLT hlate] with τ h hτ hl
  rw [Real.dist_eq] at hτ
  have hτ1 := abs_lt.mp hτ
  have hRτlo : 9 / 10 * R ≤ G.flow.scalar τ x.1 := by
    change 9 / 10 * R ≤ metricScalarAt (G.flow.metric τ) x.1
    linarith only [hτ1.1]
  have hRτpos : 0 < G.flow.scalar τ x.1 := by linarith only [hRτlo, hR]
  have hθ' : θ / G.flow.scalar τ x.1 ≤ 2 * θ / R := by
    rw [div_le_div_iff₀ hRτpos hR]
    have hhalf : R ≤ 2 * G.flow.scalar τ x.1 := by linarith only [hRτlo, hR]
    have hmul := mul_le_mul_of_nonneg_left hhalf hθ.le
    linarith only [hmul]
  have hwin : H.time (Fin.last H.eventCount) ≤ τ - θ / G.flow.scalar τ x.1 := by
    linarith only [hl.1, hθ']
  have hat : H.time (Fin.last H.eventCount) < τ :=
    lt_of_le_of_lt hwin (sub_lt_self _ (div_pos hθ hRτpos))
  exact h (by linarith only [hQ₀, hRτlo, hR]) hwin
    (fun t ht => hpinch t ⟨hwin.trans ht.1, ht.2.trans_lt hl.2⟩)
    (fun τ' B _ hτ' hr hB => H.isKappaNoncollapsed_of_terminalNoncollapsedBefore hend G hG hκ
      (hnc τ ⟨hat, hl.2⟩) τ' B hτ' hr hB)

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

private theorem long_slab_threshold_bounds {Λb Q₀ A ρ ρ0 θB M R Qc T : ℝ} (hΛb : 1 ≤ Λb)
    (hQ₀ : 0 < Q₀) (hρ : 0 < ρ) (hρ0 : 0 < ρ0) (hM1 : 1 ≤ M) (hT : 0 < T)
    (hK : (16 + 2 * Λb + 2 * Λb ^ 2 / ρ ^ 2 + 2 * Q₀ + 18 * A ^ 2 / ρ0 ^ 2) * M ≤ Qc)
    (hQR : Qc ≤ R) (hlong : 2 * (2 * (Λb + θB)) ≤ Qc * T) :
    16 * M ≤ R ∧ 2 * Λb * M ≤ R ∧ 2 * Λb ^ 2 ≤ ρ ^ 2 * R ∧ 2 * Q₀ ≤ R ∧
      18 * A ^ 2 * M ≤ ρ0 ^ 2 * R ∧ 4 * (Λb + θB) ≤ R * T := by
  have hM0 : 0 ≤ M := by linarith
  have hX : 0 ≤ 2 * Λb ^ 2 / ρ ^ 2 := by positivity
  have hY : 0 ≤ 18 * A ^ 2 / ρ0 ^ 2 := by positivity
  have hexp : (16 + 2 * Λb + 2 * Λb ^ 2 / ρ ^ 2 + 2 * Q₀ + 18 * A ^ 2 / ρ0 ^ 2) * M =
      16 * M + 2 * Λb * M + 2 * Λb ^ 2 / ρ ^ 2 * M + 2 * Q₀ * M + 18 * A ^ 2 / ρ0 ^ 2 * M := by
    ring
  rw [hexp] at hK
  have hXM : 2 * Λb ^ 2 / ρ ^ 2 ≤ 2 * Λb ^ 2 / ρ ^ 2 * M := le_mul_of_one_le_right hX hM1
  have hYM : 0 ≤ 18 * A ^ 2 / ρ0 ^ 2 * M := mul_nonneg hY hM0
  have hΛM : 0 ≤ 2 * Λb * M := mul_nonneg (by linarith) hM0
  have hQM : 2 * Q₀ ≤ 2 * Q₀ * M := le_mul_of_one_le_right (by linarith) hM1
  refine ⟨by linarith, by linarith, ?_, by linarith, ?_, ?_⟩
  · have h : 2 * Λb ^ 2 / ρ ^ 2 ≤ R := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  · have h : 18 * A ^ 2 / ρ0 ^ 2 * M ≤ R := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    linarith
  · have h := mul_le_mul_of_nonneg_right hQR hT.le
    linarith

private theorem long_slab_scalar_bounds {M R : ℝ} (hM1 : 1 ≤ M) (h16 : 16 * M ≤ R) :
    0 < R ∧ 2 * M < R ∧ 7 * M ≤ R := by
  exact ⟨by linarith only [hM1, h16], by linarith only [hM1, h16],
    by linarith only [hM1, h16]⟩

private theorem long_slab_window_bounds {Λb θB R T : ℝ} (hΛb : 1 ≤ Λb) (hθB : 0 < θB)
    (hlong : 4 * (Λb + θB) ≤ R * T) :
    2 * Λb < R * T ∧ 4 * θB ≤ R * T := by
  exact ⟨by linarith only [hΛb, hθB, hlong], by linarith only [hΛb, hlong]⟩

theorem exists_fineCutNecks_of_long_terminal_slab :
    ∃ eta εcone : ℝ, 0 < eta ∧ 0 < εcone ∧
    ∀ {κ ρ : ℝ}, 0 < κ → 0 < ρ → ∀ (C1 C2 : ℝ) (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ},
      DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → ∀ εbar : ℝ, εbar ≤ εcone →
    ∀ {εc : ℝ}, 0 < εc → εc < 1 / 2 →
    ∃ K θ : ℝ, 1 ≤ K ∧ 0 < θ ∧
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u})
      (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
      (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint) (parameters : Surgery.Topology.CutoffParameters)
      (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)) (q : ℝ),
      H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
      G.DerivativeBoundBefore Ctime q s → G.GradientBoundBefore Cgrad q s →
      H.EventSlabsPinched phi →
      Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
      G.SpatiallyCanonicalBefore εbar C1 C2 q s →
      (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
        H.TerminalNoncollapsedBefore hend G hG κ ρ t₀) →
      ∀ {ε Λ : ℝ} (P : TerminalCorePresentation
        { stage := H.stage (Fin.last H.eventCount)
          startTime := H.time (Fin.last H.eventCount)
          endTime := s
          startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
          startTime_lt_endTime := G.lt
          slab := G
          terminal := L
          singular := hsing
          parameters := parameters } ε Λ), ε ≤ eta →
      ∀ Qc : ℝ, K * max (Λ * (P.coreRadius ^ 2)⁻¹) (max q 1) ≤ Qc →
        2 * θ ≤ Qc * (s - H.time (Fin.last H.eventCount)) → P.FineCutNecks εc Qc := by
  obtain ⟨eta, heta, hthr⟩ :=
    exists_strongNeck_threshold_of_horn_point_at_slice_of_frontier_scalar_lt.{u}
  obtain ⟨εcone, hεcone, hballs⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_terminal_scalar_bound_on_ball_of_slab.{u}
  refine ⟨eta, εcone, heta, hεcone, ?_⟩
  intro κ ρ hκ hρ C1 C2 Ctime Cgrad phi hphi εbar hεbar εc hεc hεc2
  obtain ⟨A, Q₀, θB, hA, hQ₀, hθB, hstrong⟩ :=
    hthr (delta := εc / 8) (by positivity) (by linarith only [hεc2]) hκ hρ hphi
  obtain ⟨Qb, Λb, hQb, hΛb, hballH⟩ := hballs κ C1 C2 hκ Ctime Cgrad hphi εbar hεbar A hA
  have hρ0 : 0 < localPropagationRadius Cgrad := localPropagationRadius_pos Cgrad.coe_nonneg
  have hX : 0 ≤ 2 * Λb ^ 2 / ρ ^ 2 := by positivity
  have hY : 0 ≤ 18 * A ^ 2 / localPropagationRadius Cgrad ^ 2 := by positivity
  refine ⟨16 + 2 * Λb + 2 * Λb ^ 2 / ρ ^ 2 + 2 * Q₀ + 18 * A ^ 2 / localPropagationRadius Cgrad ^ 2,
    2 * (Λb + θB), by linarith only [hΛb, hQ₀, hX, hY], by positivity, ?_⟩
  intro H hend s G L hsing parameters hG q hderivH hderivG hgradG hpinchH hpinchG hcan hnc
    ε Λ P hε Qc hQc hlong c e x hx hQx
  have hQx' : Qc ≤ metricScalarAt L.metric x := hQx
  have hq1M : max q 1 ≤ max (Λ * (P.coreRadius ^ 2)⁻¹) (max q 1) := le_max_right _ _
  have hM1 : 1 ≤ max (Λ * (P.coreRadius ^ 2)⁻¹) (max q 1) := (le_max_right q 1).trans hq1M
  have hΛM : Λ * (P.coreRadius ^ 2)⁻¹ ≤ max (Λ * (P.coreRadius ^ 2)⁻¹) (max q 1) :=
    le_max_left _ _
  have hmono : q ≤ max q 1 := le_max_left q 1
  obtain ⟨h16, hΛbM, hΛρ, hQ₀R, hAR, hlongR⟩ := long_slab_threshold_bounds hΛb hQ₀ hρ hρ0 hM1
    (sub_pos.mpr G.lt) hQc hQx' hlong
  have hc : c ∈ P.component := by
    by_contra h
    exact (P.hornIndex_empty c h).false e
  obtain ⟨δN, kN, N, hNx, hδN, hkN⟩ := P.horn_spatial_neck c e x hx
  obtain ⟨hR, h2M, h7M⟩ := long_slab_scalar_bounds hM1 h16
  obtain ⟨hballWindow, hneckWindow⟩ := long_slab_window_bounds hΛb hθB hlongR
  have hscale : N.scale = metricScalarAt L.metric N.center := N.scale_scalar
  have hfs : ∀ w ∈ frontier (P.core c), 2 * metricScalarAt L.metric w < N.scale := by
    intro w hw
    have h : metricScalarAt L.metric w ≤ Λ * (P.coreRadius ^ 2)⁻¹ := P.frontier_scalar_le c hc hw
    rw [hscale, hNx]
    exact (mul_le_mul_of_nonneg_left (h.trans hΛM) (by norm_num)).trans_lt h2M
  have hfd : ∀ w ∈ frontier (P.core c), ENNReal.ofReal
      (2 * A / Real.sqrt (metricScalarAt L.metric N.center)) <
        riemannianEDistOf L.metric N.center w := by
    intro w hw
    have h : metricScalarAt L.metric w ≤ Λ * (P.coreRadius ^ 2)⁻¹ := P.frontier_scalar_le c hc hw
    rw [hNx]
    exact L.ofReal_lt_riemannianEDistOf_of_gradientBoundBefore
      ((le_max_left q 1).trans hq1M) (one_pos.trans_le hM1) hA hgradG x w
      (h.trans hΛM) h7M hAR
  have hΛq : 2 * Λb * max q 1 ≤ metricScalarAt L.metric x :=
    (mul_le_mul_of_nonneg_left hq1M
      (mul_nonneg (by norm_num) (zero_le_one.trans hΛb))).trans hΛbM
  have hbd := hballH H hend G L hG (q := max q 1) (le_max_right _ _) hρ
    (fun j hj y t ht hy => hderivH j hj y t ht (hmono.trans_lt hy))
    (fun y t ht hy => hderivG y t ht (hmono.trans_lt hy))
    (fun y t ht hy => hgradG y t ht (hmono.trans_lt hy)) hpinchH hpinchG
    (fun y t ht hy => hcan y t ht (hmono.trans_lt hy)) hnc x hΛq hΛρ hballWindow
  rw [← hNx] at hbd
  have hev := hstrong P hε c hc e N hδN hkN (interior_subset (hNx.symm ▸ hx)) hfs hfd hbd
  rw [hNx] at hev
  have hev2 := H.eventually_strongNeck_of_terminal_window hend G L hG hκ hpinchG hnc x hθB
    hR hQ₀R hneckWindow hev
  obtain ⟨Nf, hNf⟩ := L.exists_normalizedNeck_of_eventually_strongNeck
    (lt_of_lt_of_le one_pos (le_max_right q 1))
    (fun y t ht hy => hderivG y t ht (hmono.trans_lt hy)) hphi hpinchG x hR hεc hεc2 hev2
  exact ⟨εc, _, Nf, hNf, le_rfl, le_rfl⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation

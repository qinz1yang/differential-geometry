module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapBounds
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBackwardStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceDistortion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosenessWindowedWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowFlowPushforward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WindowComparisonGeometry

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.RicciRestriction DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (activeStage_eq_of_time_mem backwardSurvivorInitialMetric_inner_le_exp)
open DifferentialGeometry.RicciFlow.Surgery.Topology (BackwardPointTrace.apply_point_eq_of_stage_eq RetainedCoreHistory.exists_window_point_of_edist_le)
open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (lt_time_succ_of_activeStage_eq)

namespace RetainedCoreHistory

universe u

theorem exists_scalar_lower_bound_of_cap_window_trace :
    ∃ c : ℝ, 0 < c ∧ ∀ Θ : ℝ, 0 < Θ → Θ < 1 → ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ D : ℝ, 0 < D →
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → R ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ θcap : ℝ), 0 < qcan → θcap ≤ Θ →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hl : j.succ ≤ k) (y : (H.stage k).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j).static b).window x →
      t - H.time j.succ ≤ θcap * (((records j).static b).neck.scale)⁻¹ →
      ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
    c * ((records j).static b).neck.scale ≤
      (1 - ((records j).static b).neck.scale * (t - H.time j.succ)) * Gk.flow.scalar t y := by
  obtain ⟨c₀, hc₀, hscalar₀⟩ := exists_standard_scalar_lower_bound
  refine ⟨c₀ / 2, by positivity, fun Θ hΘ hΘ1 C => ?_⟩
  obtain ⟨eta, heta, hlower⟩ := exists_uniform_standard_metric_scalar_lower_comparison Θ hΘ.le hΘ1
  obtain ⟨P, Creset, Cbirth, -, -, hCbirth, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace.{u} Θ C hΘ hΘ1
  refine ⟨Cbirth, hCbirth, fun D hD => ?_⟩
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hwindow⟩ := hbridge D eta eta hD heta heta 2
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ θcap hqcan hθ hHI hlow
    k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hage hxD hbirth haq
  obtain ⟨G, L, -, -, hL, -, -, -, -, -, -, -, z, -, hy, Ξ, -, -, hΞmark, hΞ, gflow, S, -, hS2,
      -, -, hS5, -, -, Q, -, hclose⟩ :=
    hwindow H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ θcap hqcan hθ hHI hlow
      k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hage hxD hbirth haq
  set q := ((records j).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j).static b).neck.scale_pos
  have hjt : H.time j.succ < t := (H.time_strictMono.monotone hl).trans_lt hkt
  set T := q * (t - H.time j.succ) with hTdef
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hjt.le)
  have hTΘ : T ≤ Θ := by
    have h1 : q * (t - H.time j.succ) ≤ q * (θcap * q⁻¹) := mul_le_mul_of_nonneg_left hage hq.le
    have h2 : q * (θcap * q⁻¹) = θcap := by field_simp
    linarith only [h1, h2, hTdef, hθ]
  have hTmem : T ∈ Icc 0 Θ := ⟨hT0, hTΘ⟩
  have hclT := (hclose T ⟨hT0, le_rfl⟩).2
  have hRS : c₀ / (1 - T) / 2 ≤ metricScalarAt (S.metric T) z := by
    have h := (hlower Q (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (S.metric T) T hTmem z
      (fun i hi => (hclT i hi z).le)).2
    rw [metricScalarAt_restrictOpen] at h
    have hQ := hscalar₀ Q z.val T ⟨hT0, hTΘ.trans_lt hΘ1⟩
    linarith only [h, hQ]
  have htimeT : H.time j.succ + T / q = t := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne']
    ring
  have hST : S.metric T = localPullMetric (scaleMetric q hq (gflow t)) Ξ hΞ := by
    have h := hS5 T
    rwa [htimeT] at h
  have hgt : gflow t = H.toHistory.backwardSurvivorIncomingMetric j.succ k hl G L t :=
    hS2 t ⟨hkt.le, le_rfl⟩
  have hpoint : (Ξ z).val.val = y := congrArg Subtype.val hΞmark
  have hscalarT : metricScalarAt (S.metric T) z = q⁻¹ * Gk.flow.scalar t y := by
    rw [hST, metricScalarAt_localPullMetric_scaleMetric, hgt,
      EventData.ObservedHistory.metricScalarAt_backwardSurvivorIncomingMetric_terminal _ _ _ _ _ _
        (Gk.flow.metric t) hL, hpoint]
    rfl
  have h1T : 0 < 1 - T := by linarith only [hTΘ, hΘ1]
  have hG : Gk.flow.scalar t y = q * metricScalarAt (S.metric T) z := by
    rw [hscalarT, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  have hdiv : c₀ / (1 - T) / 2 * (1 - T) = c₀ / 2 := by field_simp
  rw [hG]
  have h3 := mul_le_mul_of_nonneg_left hRS (mul_nonneg hq.le h1T.le)
  nlinarith only [h3, hdiv, hq]

theorem exists_capWindow_age_bound_of_scalar_le_along_trace :
    ∃ c : ℝ, 0 < c ∧ ∀ Θ : ℝ, 0 < Θ → Θ < 1 → ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ D : ℝ, 0 < D →
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → R ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (u t : Icc (0 : ℝ) H.toHistory.horizon), u ≤ t →
      H.EventSlabsDerivative C qcan (H.toHistory.activeStage t) →
      (∀ i : Fin H.eventCount, i.castSucc = H.toHistory.activeStage t →
        (H.toHistory.event i).incoming.DerivativeBoundBefore C qcan t) →
      (∀ h : H.time (Fin.last H.eventCount) < H.horizon,
        H.toHistory.activeStage t = Fin.last H.eventCount →
        ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore C qcan t) →
    ∀ (j : Fin H.eventCount) (hl : j.succ ≤ H.toHistory.activeStage t)
      (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j).static b).window x → ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
      (u : ℝ) ≤ H.time j.succ →
    ∀ M θcap : ℝ, 0 < θcap → θcap < Θ →
      (∀ (v : Icc (0 : ℝ) H.toHistory.horizon) (hjv : j.succ ≤ H.toHistory.activeStage v)
          (hvt : v ≤ t),
        metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
          (A.point (H.toHistory.activeStage v) hjv (H.toHistory.activeStage_mono hvt)) ≤ M) →
      M * ((t : ℝ) - u) * (1 - θcap) ≤ c * θcap →
      (t : ℝ) - H.time j.succ ≤ θcap * (((records j).static b).neck.scale)⁻¹ := by
  obtain ⟨c, hc, hB⟩ := exists_scalar_lower_bound_of_cap_window_trace.{u}
  refine ⟨c, hc, fun Θ hΘ hΘ1 C => ?_⟩
  obtain ⟨Cbirth, hCb, hB⟩ := hB Θ hΘ hΘ1 C
  refine ⟨Cbirth, hCb, fun D hD => ?_⟩
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, hB⟩ := hB D hD
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ hqcan hHI hlow u t hut
    hslabs hcurrent hfinal j hl y A b x hmark hxD hbirth haq huj M θcap hθ0 hθΘ hscal hMθ
  set q := ((records j).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j).static b).neck.scale_pos
  set Tj := H.time j.succ with hTj
  by_contra hcon
  have hage : θcap < q * ((t : ℝ) - Tj) := by
    have h1 := mul_lt_mul_of_pos_left (lt_of_not_ge hcon) hq
    rwa [show q * (θcap * q⁻¹) = θcap by field_simp] at h1
  have hinf : (Ioo θcap (min (q * ((t : ℝ) - Tj)) Θ)).Infinite :=
    Set.Ioo_infinite (lt_min hage hθΘ)
  obtain ⟨τ, hτ, hτE⟩ :=
    hinf.exists_notMem_finset (Finset.univ.image fun k => q * (H.time k - Tj))
  have hτ0 : 0 < τ := hθ0.trans hτ.1
  have hτage : τ < q * ((t : ℝ) - Tj) := hτ.2.trans_le (min_le_left _ _)
  have hτΘ : τ < Θ := hτ.2.trans_le (min_le_right _ _)
  set t' := Tj + τ / q with ht'
  have hτq : 0 < τ / q := div_pos hτ0 hq
  have hTjt' : Tj < t' := by linarith
  have ht't : t' < t := by
    have h1 : τ / q < (t : ℝ) - Tj := by rw [div_lt_iff₀ hq]; linarith
    linarith
  have hτeq : q * (t' - Tj) = τ := by rw [ht']; field_simp; ring
  have ht'ne : ∀ k, H.time k ≠ t' := by
    intro k hk
    apply hτE
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
    rw [hk, hτeq]
  let v : Icc (0 : ℝ) H.toHistory.horizon :=
    ⟨t', (H.toHistory.time_nonneg _).trans hTjt'.le, ht't.le.trans t.2.2⟩
  have hjv : j.succ ≤ H.toHistory.activeStage v := H.toHistory.le_activeStage v j.succ hTjt'.le
  have hvt : v ≤ t := ht't.le
  have hkt := H.toHistory.activeStage_mono hvt
  have hkv : H.time (H.toHistory.activeStage v) < t' :=
    lt_of_le_of_ne (H.toHistory.activeStage_time_le v) (ht'ne _)
  have hage' : t' - Tj ≤ τ * q⁻¹ := le_of_eq (by rw [ht']; ring)
  have hkey : c * q ≤ (1 - τ) *
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
        (A.point (H.toHistory.activeStage v) hjv hkt) := by
    by_cases hk : H.toHistory.activeStage v = Fin.last H.eventCount
    · have hlt : H.time (Fin.last H.eventCount) < H.horizon := by
        have h1 := hkv
        rw [hk] at h1
        exact h1.trans (ht't.trans_le t.2.2)
      have htl : H.toHistory.activeStage t = Fin.last H.eventCount :=
        le_antisymm (Fin.le_last _) (hk ▸ hkt)
      have hji : j.succ ≤ Fin.last H.eventCount := hk ▸ hjv
      have hit : Fin.last H.eventCount ≤ H.toHistory.activeStage t := htl.ge
      have hder : H.EventSlabsDerivative C qcan (Fin.last H.eventCount) := htl ▸ hslabs
      have hdbb : ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl).DerivativeBoundBefore
          C qcan t' :=
        ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl).derivativeBoundBefore_mono
          ht't.le (hfinal hlt htl)
      have hk' : H.time (Fin.last H.eventCount) < t' := hk ▸ hkv
      have hb := hB H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ τ hqcan hτΘ.le hHI
        hlow (Fin.last H.eventCount) H.horizon
        ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl) (H.horizon_slab_initial_metric hlt) hder t' hk'
        (ht't.trans_le t.2.2) hdbb j hji (A.point (Fin.last H.eventCount) hji hit)
        (A.restrictLast hji hit) b x hmark hage' hxD hbirth haq
      rw [hτeq] at hb
      have heq := BackwardPointTrace.apply_point_eq_of_stage_eq A
        (fun m p => metricScalarAt (H.toHistory.stageMetric m t') p) hk.symm hji hit hjv hkt
      have hsl : metricScalarAt (H.toHistory.stageMetric (Fin.last H.eventCount) t')
          (A.point (Fin.last H.eventCount) hji hit) =
          ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl).flow.scalar t'
            (A.point (Fin.last H.eventCount) hji hit) := by
        rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := hlt)]
        rfl
      change c * q ≤ (1 - τ) * metricScalarAt (H.toHistory.stageMetric _ t') _
      rw [← heq, hsl]
      exact hb
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hk
      have hti : t' < H.time i.succ :=
        EventData.ObservedHistory.lt_time_succ_of_activeStage_eq H.toHistory v i hi.symm
      have hji : j.succ ≤ i.castSucc := hi ▸ hjv
      have hit : i.castSucc ≤ H.toHistory.activeStage t := hi ▸ hkt
      have hder : H.EventSlabsDerivative C qcan i.castSucc :=
        fun j' hj' => hslabs j' (hj'.trans_le hit)
      have hdbb : (H.toHistory.event i).incoming.DerivativeBoundBefore C qcan t' := by
        rcases eq_or_lt_of_le hit with heq | hlt
        · exact (H.toHistory.event i).incoming.derivativeBoundBefore_mono ht't.le
            (hcurrent i heq)
        · exact (H.toHistory.event i).incoming.derivativeBoundBefore_mono hti.le (hslabs i hlt)
      have hk' : H.time i.castSucc < t' := hi ▸ hkv
      have hb := hB H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ τ hqcan hτΘ.le hHI
        hlow i.castSucc (H.time i.succ) (H.toHistory.event i).incoming (H.event_initial i) hder
        t' hk' hti hdbb j hji (A.point i.castSucc hji hit) (A.restrictLast hji hit) b x hmark
        hage' hxD hbirth haq
      rw [hτeq] at hb
      have heq := BackwardPointTrace.apply_point_eq_of_stage_eq A
        (fun m p => metricScalarAt (H.toHistory.stageMetric m t') p) hi hji hit hjv hkt
      have hsl : metricScalarAt (H.toHistory.stageMetric i.castSucc t')
          (A.point i.castSucc hji hit) =
          (H.toHistory.event i).incoming.flow.scalar t' (A.point i.castSucc hji hit) := by
        rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
        rfl
      change c * q ≤ (1 - τ) * metricScalarAt (H.toHistory.stageMetric _ t') _
      rw [← heq, hsl]
      exact hb
  have hMs := hscal v hjv hvt
  have h1τ : 0 < 1 - τ := by linarith
  have hM0 : 0 < M := by
    by_contra hM
    have h2 := mul_le_mul_of_nonneg_left (hMs.trans (not_lt.mp hM)) h1τ.le
    nlinarith
  have htu : (0 : ℝ) ≤ (t : ℝ) - u := sub_nonneg.mpr hut
  have hqtu : τ ≤ q * ((t : ℝ) - u) := by nlinarith
  have hcq : c * q ≤ (1 - τ) * M := hkey.trans (mul_le_mul_of_nonneg_left hMs h1τ.le)
  have h3 : c * τ ≤ (1 - τ) * M * ((t : ℝ) - u) := by
    calc c * τ ≤ c * (q * ((t : ℝ) - u)) := mul_le_mul_of_nonneg_left hqtu hc.le
      _ = c * q * ((t : ℝ) - u) := by ring
      _ ≤ (1 - τ) * M * ((t : ℝ) - u) := mul_le_mul_of_nonneg_right hcq htu
  have h4 : (1 - τ) * M * ((t : ℝ) - u) ≤ (1 - θcap) * M * ((t : ℝ) - u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hτ.1]) hM0.le) htu
  have h5 : c * θcap < c * τ := mul_lt_mul_of_pos_left hτ.1 hc
  nlinarith

variable (H : RetainedCoreHistory.{u})

theorem initialMetric_inner_le_exp_of_normSq_le (K : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) K.horizon) (x : (K.stage (K.activeStage t)).Carrier) {C : ℝ}
    (hbound : ∀ r ∈ Icc (K.time (K.activeStage t)) (t : ℝ),
      normSq0S (K.stageMetric (K.activeStage t) r) x 4
        (metricRm04At (K.stageMetric (K.activeStage t) r) x) ≤ C)
    (w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    (K.initialMetric (K.activeStage t)).inner x w w ≤
      Real.exp (18 * Real.sqrt C * ((t : ℝ) - K.time (K.activeStage t))) *
        (K.stageMetric (K.activeStage t) t).inner x w w := by
  have hta := K.activeStage_time_le t
  have h := K.stageMetric_inner_le_exp_of_normSq_le (K.activeStage t) x le_rfl
    (fun i hi => EventData.ObservedHistory.lt_time_succ_of_activeStage_eq K t i hi) t.2.2 hbound
    ⟨le_rfl, hta⟩ ⟨hta, le_rfl⟩ w
  rwa [K.stageMetric_initial, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hta)] at h

private theorem exp_metric_distortion_compose (L a b c v : ℝ) :
    Real.exp (18 * L * (b - a)) * (Real.exp (18 * L * (c - b)) * v) =
      Real.exp (18 * L * (c - a)) * v := by
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem sqrt_exp_eighteen_mul_eq_exp_nine_mul (L T : ℝ) :
    Real.sqrt (Real.exp (18 * L * T)) = Real.exp (9 * L * T) := by
  rw [show 18 * L * T = 9 * L * T + 9 * L * T by ring,
    Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

private theorem backwardSurvivorInitialMetric_inner_le_exp_at (K : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) K.horizon) (first : Fin (K.eventCount + 1))
    (hle : first ≤ K.activeStage t) (a : Icc (0 : ℝ) K.horizon)
    (ha : (a : ℝ) = K.time first) (haStage : K.activeStage a = first) (hat : a ≤ t)
    {L : ℝ} (hL : 0 ≤ L) (q : K.backwardSurvivorDomain first (K.activeStage t) hle)
    (hbound : ∀ (v : Icc (0 : ℝ) K.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      normSq0S (K.stageMetric (K.activeStage v) v)
          (((Classical.choice q.property).restrictFirst (le_of_eq haStage.symm)
            (K.activeStage_mono hat)).point (K.activeStage v) (K.activeStage_mono hav)
            (K.activeStage_mono hvt)) 4
        (metricRm04At (K.stageMetric (K.activeStage v) v)
          (((Classical.choice q.property).restrictFirst (le_of_eq haStage.symm)
            (K.activeStage_mono hat)).point (K.activeStage v) (K.activeStage_mono hav)
            (K.activeStage_mono hvt))) ≤ L ^ 2)
    (w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) :
    (K.backwardSurvivorInitialMetric first (K.activeStage t) hle first le_rfl hle).inner q w w ≤
      Real.exp (18 * L * ((t : ℝ) - K.time first)) *
        ((K.stageMetric (K.activeStage t) t).restrictOpen
          (K.backwardSurvivorDomain first (K.activeStage t) hle)).inner q w w := by
  have hb1 : ∀ v : Icc (0 : ℝ) K.horizon, K.time first ≤ v →
      (v : ℝ) ≤ K.time (K.activeStage t) →
      ∀ (hf : first ≤ K.activeStage v)
        (hl : K.activeStage v ≤ K.activeStage t),
        normSq0S (K.stageMetric (K.activeStage v) v)
            ((Classical.choice q.property).point (K.activeStage v) hf hl) 4
          (metricRm04At (K.stageMetric (K.activeStage v) v)
            ((Classical.choice q.property).point (K.activeStage v) hf hl)) ≤
          L ^ 2 := fun v hv1 hv2 _ _ =>
    hbound v (by change (a : ℝ) ≤ v; rw [ha]; exact hv1)
      (hv2.trans (K.activeStage_time_le t))
  have hb2 : ∀ s ∈ Icc (K.time (K.activeStage t)) (t : ℝ),
      normSq0S (K.stageMetric (K.activeStage t) s) q.val 4
        (metricRm04At (K.stageMetric (K.activeStage t) s) q.val) ≤
        L ^ 2 := by
    intro s hs
    let v : Icc (0 : ℝ) K.horizon :=
      ⟨s, (K.time_nonneg _).trans hs.1, hs.2.trans t.2.2⟩
    have hav : K.activeStage v = K.activeStage t :=
      EventData.ObservedHistory.activeStage_eq_of_time_mem K v _ hs.1 (fun i' h =>
        hs.2.trans_lt
          (EventData.ObservedHistory.lt_time_succ_of_activeStage_eq K t i' h))
    have huv : a ≤ v := by
      change (a : ℝ) ≤ s
      rw [ha]
      exact (K.time_strictMono.monotone hle).trans hs.1
    have hb := hbound v huv hs.2
    have heq := BackwardPointTrace.apply_point_eq_of_stage_eq
      ((Classical.choice q.property).restrictFirst (le_of_eq haStage.symm)
        (K.activeStage_mono hat))
      (fun m x => normSq0S (K.stageMetric m s) x 4
        (metricRm04At (K.stageMetric m s) x))
      hav (K.activeStage_mono huv) (K.activeStage_mono hs.2)
      (K.activeStage_mono hat) le_rfl
    rw [BackwardPointTrace.endpoint_eq] at heq
    exact heq.symm.le.trans hb
  have h1 := EventData.ObservedHistory.backwardSurvivorInitialMetric_inner_le_exp K hle q hb1 w
  have h2 := initialMetric_inner_le_exp_of_normSq_le K t q.val hb2 w
  rw [Real.sqrt_sq hL] at h1 h2
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  calc _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := exp_metric_distortion_compose _ _ _ _ _

theorem exists_cap_capture_of_ball_point_without_trace_of_scalar_le {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {M r Dcap Dstar : ℝ} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (y z : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hz : z ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r)
    (hzt : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) z))
    (hM : 1 ≤ M)
    (hscal : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u ≤ w) (hwt : w ≤ t)
        (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
          (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
        (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
        metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
          (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
            (H.toHistory.activeStage_mono hvt)) ≤ 2 * M)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r < Dcap) :
    ∃ (j : Fin H.eventCount) (hl : j.succ ≤ H.toHistory.activeStage t)
      (A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (zs : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
      (Az : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl zs)
      (x xc : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      zs ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r ∧
      (∀ p' : (H.toHistory.stage j.castSucc).Carrier,
        ¬ (H.toHistory.event j).RegularCrossing p' (Az.point j.succ le_rfl hl)) ∧
      Az.point j.succ le_rfl hl = ((records j).static b).window xc ∧
      ‖xc.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      A.point j.succ le_rfl hl = ((records j).static b).window x ∧ ‖x.val‖ < Dcap ∧
      riemannianEDistOf (H.toHistory.initialMetric j.succ) (((records j).static b).window xc)
          (A.point j.succ le_rfl hl) ≤
        ENNReal.ofReal
          (Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r) ∧
      ((records j).static b).neck.scale ≤ 4 * M ∧ (u : ℝ) ≤ H.time j.succ := by
  classical
  let good : Fin H.eventCount → Prop := fun j =>
    H.toHistory.activeStage u ≤ j.castSucc ∧ ∃ (hl : j.succ ≤ H.toHistory.activeStage t)
      (w : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier),
      w ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r ∧
      ∃ A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl w,
        ∀ p' : (H.toHistory.stage j.castSucc).Carrier,
          ¬ (H.toHistory.event j).RegularCrossing p' (A.point j.succ le_rfl hl)
  obtain ⟨j₀, hf₀, hl₀, A₀, hno₀⟩ :=
    H.toHistory.exists_latest_event_without_regularCrossing _ z hzt
  let S := Finset.univ.filter good
  have hSne : S.Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀, hl₀, z, hz, A₀, hno₀⟩⟩
  obtain ⟨j, hjS, hjmax⟩ : ∃ j ∈ S, ∀ j' ∈ S, j' ≤ j :=
    ⟨S.max' hSne, S.max'_mem hSne, fun j' h => S.le_max' j' h⟩
  obtain ⟨-, hfj, hlj, zs, hzs, As, hnos⟩ := Finset.mem_filter.mp hjS
  have htr : ∀ w ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      Nonempty (BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hlj w) := by
    intro w hw
    by_contra hn
    obtain ⟨j', hf', hl', A', hno'⟩ :=
      H.toHistory.exists_latest_event_without_regularCrossing hlj w (not_nonempty_iff.mp hn)
    have hmem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hfj.trans ((Fin.castSucc_lt_succ (i := j)).le.trans hf'), hl', w, hw, A', hno'⟩
    have h1 : j'.val ≤ j.val := hjmax j' hmem
    have h2 : j.val + 1 ≤ j'.val := hf'
    exact (Nat.not_succ_le_self j.val) (h2.trans h1)
  have hr : 0 < r := by
    have h : riemannianEDistOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y z <
        ENNReal.ofReal r := hz
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h)
  have hyB :
      y ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r := by
    change riemannianEDistOf _ y y < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  let u' : Icc (0 : ℝ) H.toHistory.horizon :=
    ⟨H.toHistory.time j.succ, H.toHistory.time_nonneg _, H.toHistory.time_le_horizon_at _⟩
  have hau' : H.toHistory.activeStage u' = j.succ := H.toHistory.activeStage_at_time j.succ
  have hu'u : u ≤ u' := by
    change (u : ℝ) ≤ H.toHistory.time j.succ
    by_contra hle
    have h := H.toHistory.le_activeStage u j.succ (not_le.mp hle).le
    exact absurd (h.trans hfj) (not_le_of_gt (Fin.castSucc_lt_succ (i := j)))
  have hu't : u' ≤ t := by
    change H.toHistory.time j.succ ≤ (t : ℝ)
    exact (H.toHistory.time_strictMono.monotone hlj).trans (H.toHistory.activeStage_time_le t)
  have hRm : ∀ q ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      ∀ Aq : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hlj q,
      ∀ (v : Icc (0 : ℝ) H.toHistory.horizon) (huv : u' ≤ v) (hvt : v ≤ t),
        normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            ((Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)).point
              (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
              (H.toHistory.activeStage_mono hvt)) 4
          (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            ((Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)).point
              (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
              (H.toHistory.activeStage_mono hvt))) ≤
          (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := fun q hq Aq v huv hvt =>
    (H.normSq_rm_le_of_backwardPointTrace_of_scalar_le_two_mul hphi hpinch hu't hlast
      (Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)) hM
      (hscal q hq u' hu'u hu't _)).1 v huv hvt
  obtain ⟨b, zc, hzc⟩ := (records j).exists_cap_of_not_regularCrossing_target hnos
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan j b
  obtain ⟨xz, hxzn, hxz⟩ := hcap zc
  have hspos : 0 < ((records j).static b).neck.scale := ((records j).static b).neck.scale_pos
  have hsM : ((records j).static b).neck.scale ≤ 4 * M := by
    have hb := hscal zs hzs u' hu'u hu't
      (As.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)) u' le_rfl hu't
    have heq := BackwardPointTrace.apply_point_eq_of_stage_eq As
      (fun m q => metricScalarAt (H.toHistory.stageMetric m (H.toHistory.time j.succ)) q)
      hau' ((le_of_eq hau'.symm).trans (H.toHistory.activeStage_mono (le_refl u')))
      (H.toHistory.activeStage_mono hu't) le_rfl hlj
    have h2 : metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap zc) ≤ 2 * M := by
      rw [((records j).static b).scalar_eq, ← hzc, H.toHistory.event_output j,
        ← H.toHistory.stageMetric_initial]
      exact heq.symm.le.trans hb
    linarith only [h2, hscale j b zc]
  have hΛ0 : 0 ≤ 8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M := by
    have := hphi.pos 0
    have := hphi.pos 1
    have : 0 ≤ M := zero_le_one.trans hM
    positivity
  have hlocal : ∀ q : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj,
      q.val ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
        (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
          le_rfl hlj).inner q v v ≤
        Real.exp (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
          ((t : ℝ) - H.toHistory.time j.succ)) *
          ((H.toHistory.stageMetric (H.toHistory.activeStage t) t).restrictOpen
            (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj)).inner
            q v v := by
    intro q hq v
    exact backwardSurvivorInitialMetric_inner_le_exp_at H.toHistory t j.succ hlj u' rfl hau'
      hu't hΛ0 q (hRm q.val hq (Classical.choice q.property)) v
  have hyz : riemannianEDistOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y zs <
      ENNReal.ofReal r := hzs
  let y' : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj :=
    ⟨y, htr y hyB⟩
  let z' : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj :=
    ⟨zs, htr zs hzs⟩
  have hyzU := Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
    (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
    (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj) y' z'
    (fun w hw => htr w hw) hyz
  have hsub := riemannianBallOf_subset_of_inner_le_mul
    ((H.toHistory.stageMetric (H.toHistory.activeStage t) t).restrictOpen
      (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj))
    (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
      le_rfl hlj) y' (r := r) (Real.exp_pos _) (fun q hq v => hlocal q (by
        have h1 : riemannianEDistOf
            ((H.toHistory.stageMetric (H.toHistory.activeStage t) t).restrictOpen
              (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj)) y' q <
            ENNReal.ofReal r := hq
        exact lt_of_le_of_lt (riemannianEDistOf_le_restrictOpen _ _ y' q) h1) v)
  have hz'' := hsub hyzU
  have hmap := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
      le_rfl hlj)
    (H.toHistory.initialMetric j.succ)
    (H.toHistory.backwardSurvivorMap j.succ (H.toHistory.activeStage t) hlj j.succ le_rfl hlj)
    (H.toHistory.backwardSurvivorMap_isLocalDiffeomorph _ _ hlj j.succ le_rfl hlj) one_pos
    (fun x v => by
      rw [one_mul, EventData.ObservedHistory.backwardSurvivorInitialMetric, localPullMetric_inner])
    y' z'
  have hΦz : H.toHistory.backwardSurvivorMap j.succ (H.toHistory.activeStage t) hlj j.succ le_rfl
      hlj z' = As.point j.succ le_rfl hlj :=
    H.toHistory.backwardSurvivorMap_eq_point _ _ hlj j.succ le_rfl hlj z' As
  have hexp : Real.sqrt (Real.exp (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - H.toHistory.time j.succ))) =
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
        ((t : ℝ) - H.toHistory.time j.succ)) := by
    exact sqrt_exp_eighteen_mul_eq_exp_nine_mul _ _
  set dd := Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - H.toHistory.time j.succ)) * r with hdd
  have hnear : riemannianEDistOf (H.toHistory.initialMetric j.succ)
      (((records j).static b).window xz)
      ((Classical.choice (htr y hyB)).point j.succ le_rfl hlj) ≤ ENNReal.ofReal dd := by
    rw [hxz, ← hzc, ← hΦz, riemannianEDistOf_comm]
    have h3 : riemannianEDistOf (H.toHistory.backwardSurvivorInitialMetric j.succ
        (H.toHistory.activeStage t) hlj j.succ le_rfl hlj) y' z' <
        ENNReal.ofReal (Real.sqrt (Real.exp (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
          ((t : ℝ) - H.toHistory.time j.succ))) * r) := hz''
    rw [hexp] at h3
    refine hmap.trans ?_
    rw [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul]
    exact h3.le
  have hwin' : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
      (Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r) <
        Dcap := by
    rw [← mul_assoc]
    exact hwin
  have hdd' : dd ≤ Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - u)) * r := by
    have hu : (u : ℝ) ≤ H.toHistory.time j.succ := hu'u
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hr.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu (t : ℝ))
      (mul_nonneg (by norm_num) hΛ0)
  obtain ⟨x, hxn', hxeq⟩ :=
    RetainedCoreHistory.exists_window_point_of_edist_le H records hcan hacc j b hsM hDstar
      hDmodel xz hxzn _ (hnear.trans (ENNReal.ofReal_le_ofReal hdd'))
      (mul_nonneg (Real.exp_pos _).le hr.le) hwin'
  have hzxc : As.point j.succ le_rfl hlj = ((records j).static b).window xz := hzc.trans hxz.symm
  exact ⟨j, hlj, Classical.choice (htr y hyB), b, zs, As, x, xz, hzs, hnos, hzxc, hxzn,
    hxeq.symm, hxn', hnear.trans (ENNReal.ofReal_le_ofReal hdd'), hsM, hu'u⟩

theorem exists_isTracedRegion_or_capWindowPoint_of_scalar_le_along_traces :
    ∃ c : ℝ, 0 < c ∧ ∀ Θ : ℝ, 0 < Θ → Θ < 1 → ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ Dstar : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd < Dstar →
    ∃ Rrad : ℝ, Dstar + 1 < Rrad ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → Rrad ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ i b, qcan ≤ Cbirth * ((records i).static b).neck.scale) →
      (∀ i b, 1 ≤ a₀ * ((records i).static b).neck.scale) →
    ∀ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → H.EventSlabsPinched phi →
    ∀ u t : Icc (0 : ℝ) H.toHistory.horizon, u ≤ t →
      (H.toHistory.activeStage t = Fin.last H.eventCount →
        ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
          Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
            (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi) →
      H.EventSlabsDerivative C qcan (H.toHistory.activeStage t) →
      (∀ i : Fin H.eventCount, i.castSucc = H.toHistory.activeStage t →
        (H.toHistory.event i).incoming.DerivativeBoundBefore C qcan t) →
      (∀ h : H.time (Fin.last H.eventCount) < H.horizon,
        H.toHistory.activeStage t = Fin.last H.eventCount →
        ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore C qcan t) →
    ∀ (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier) (M ρ Dcap θcap : ℝ),
      0 < ρ → (u : ℝ) < t → 1 ≤ M → 0 < θcap → θcap < Θ → Dcap ≤ Dstar →
      (∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y ρ,
        ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u ≤ w) (hwt : w ≤ t)
          (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
            (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
          (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
              (H.toHistory.activeStage_mono hvt)) ≤ 2 * M) →
      2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * ρ < Dcap →
      2 * M * ((t : ℝ) - u) * (1 - θcap) ≤ c * θcap →
      H.toHistory.isTracedRegion t y ρ ((t : ℝ) - u) (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ∨
        H.CapWindowPoint records (H.toHistory.activeStage t) y t Dcap θcap := by
  obtain ⟨c, hc, hC⟩ := exists_capWindow_age_bound_of_scalar_le_along_trace.{u}
  refine ⟨c, hc, fun Θ hΘ hΘ1 C => ?_⟩
  obtain ⟨Cbirth, hCb, hC⟩ := hC Θ hΘ hΘ1 C
  refine ⟨Cbirth, hCb, fun Dstar hDs => ?_⟩
  obtain ⟨ε₀, hε₀, hsc⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u}
    Dstar hDs
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, hC⟩ :=
    hC Dstar (DifferentialGeometry.Geometry.Neck.transitionEnd_pos.trans hDs)
  refine ⟨R, hDR, m₀, hm₀, min ζ₀ ε₀, δ₀, lt_min hζ₀ hε₀, (min_le_left _ _).trans hζh, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ hqcan hHI hlow hbirth haq
    phi hphi hpinch u t hut hlast hslabs hcurrent hfinal y M ρ Dcap θcap hρ hut' hM hθ0 hθΘ hDc
    hscal hwin hθM
  have hradius : Dstar ≤ p.modelRadius := by rw [hfam.2.1]; linarith
  have hacc : p.modelAccuracy ≤ 1 / 2 := by
    rw [hfam.2.2.2.1]
    exact hζp.trans ((min_le_left _ _).trans hζh)
  have hcan := hfam.2.2.2.2.2.1
  have hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric
        (((records i).static b).witness.cap z) := fun i b z =>
    hsc (H.toHistory.event i) hradius
      (by rw [hfam.2.2.2.1]; exact hζp.trans (min_le_right _ _))
      (by rw [hfam.2.2.1]; omega) ((records i).static b) (hcan i b) z
  by_cases htr : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
      y ρ, Nonempty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
        (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) x)
  · refine Or.inl ⟨hρ, by linarith, u, hut, by ring, fun x hx => ?_⟩
    obtain ⟨A⟩ := htr x hx
    exact ⟨A, H.normSq_rm_le_of_backwardPointTrace_of_scalar_le_two_mul hphi hpinch hut hlast A
      hM (hscal x hx u le_rfl hut A)⟩
  · refine Or.inr ?_
    push Not at htr
    obtain ⟨z, hz, hzt⟩ := htr
    obtain ⟨j, hl, A, b, -, -, x, -, -, -, -, -, hx, hxn, -, -, huj⟩ :=
      H.exists_cap_capture_of_ball_point_without_trace_of_scalar_le records hcan hscale hacc hphi
        hpinch hut hlast y z hz hzt hM hscal hDc hradius hwin
    refine ⟨j, hl, A, b, x, hx, by linarith, ?_⟩
    have hyB :
        y ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y ρ := by
      change riemannianEDistOf _ y y < ENNReal.ofReal ρ
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hρ
    let u' : Icc (0 : ℝ) H.toHistory.horizon :=
      ⟨H.toHistory.time j.succ, H.toHistory.time_nonneg _, H.toHistory.time_le_horizon_at _⟩
    have hau' : H.toHistory.activeStage u' = j.succ := H.toHistory.activeStage_at_time j.succ
    have hu't : u' ≤ t :=
      (H.toHistory.time_strictMono.monotone hl).trans (H.toHistory.activeStage_time_le t)
    refine hC H p₀ δbound ρbound records hfam hδb hRp hmp (hζp.trans (min_le_left _ _)) qcan a₀
      hqcan hHI hlow u t hut hslabs hcurrent hfinal j hl y A b x hx (by linarith) (hbirth j b)
      (haq j b) huj (2 * M) θcap hθ0 hθΘ (fun v hjv hvt => ?_) hθM
    have hu'v : u' ≤ v :=
      (H.toHistory.time_strictMono.monotone hjv).trans (H.toHistory.activeStage_time_le v)
    exact hscal y hyB u' huj hu't (A.restrictFirst (le_of_eq hau'.symm)
      (H.toHistory.activeStage_mono hu't)) v hu'v hvt

theorem sqrt_exp_metric_distortion_rescale {K Q R T A : ℝ} (hQ : 0 ≤ Q) (hR : 0 < R) :
    Real.sqrt (8 * (Q * R)) * Real.exp (9 * (K * (Q * R)) * (T / R)) * (A / Real.sqrt R) =
      Real.sqrt (8 * Q) * Real.exp (9 * K * Q * T) * A := by
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have h1 : Real.sqrt (8 * (Q * R)) = Real.sqrt (8 * Q) * Real.sqrt R := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  have h2 : 9 * (K * (Q * R)) * (T / R) = 9 * K * Q * T := by field_simp
  rw [h1, h2]
  field_simp

theorem two_mul_mul_one_sub_le_of_thetaCap_bounds {c T Q R θcap : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hQ : 0 < Q) (hR : 0 < R) (hθ4 : 1 / 4 ≤ θcap) (hθ : 1 - c / (8 * T * Q) ≤ θcap) :
    2 * (Q * R) * (T / R) * (1 - θcap) ≤ c * θcap := by
  have h1 : 2 * (Q * R) * (T / R) = 2 * Q * T := by field_simp
  have h2 : 1 - θcap ≤ c / (8 * T * Q) := by linarith
  have h3 : 2 * Q * T * (c / (8 * T * Q)) = c / 4 := by field_simp; ring
  rw [h1]
  calc 2 * Q * T * (1 - θcap) ≤ 2 * Q * T * (c / (8 * T * Q)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = c / 4 := h3
    _ ≤ c * θcap := by nlinarith

theorem exists_isTracedRegion_or_capWindowPoint_at_scale :
    ∃ c : ℝ, 0 < c ∧ ∀ Θ : ℝ, 0 < Θ → Θ < 1 → ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ Dstar : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd < Dstar →
    ∃ Rrad : ℝ, Dstar + 1 < Rrad ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → Rrad ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ i b, qcan ≤ Cbirth * ((records i).static b).neck.scale) →
      (∀ i b, 1 ≤ a₀ * ((records i).static b).neck.scale) →
    ∀ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → H.EventSlabsPinched phi →
    ∀ u t : Icc (0 : ℝ) H.toHistory.horizon, u ≤ t →
      (H.toHistory.activeStage t = Fin.last H.eventCount →
        ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
          Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
            (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi) →
      H.EventSlabsDerivative C qcan (H.toHistory.activeStage t) →
      (∀ i : Fin H.eventCount, i.castSucc = H.toHistory.activeStage t →
        (H.toHistory.event i).incoming.DerivativeBoundBefore C qcan t) →
      (∀ h : H.time (Fin.last H.eventCount) < H.horizon,
        H.toHistory.activeStage t = Fin.last H.eventCount →
        ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore C qcan t) →
    ∀ (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier) (R A T Q Dcap θcap : ℝ),
      0 < R → 0 < A → 0 < T → 1 ≤ Q * R → (u : ℝ) = t - T / R →
      1 / 4 ≤ θcap → 1 - c / (8 * T * Q) ≤ θcap → θcap < Θ → Dcap ≤ Dstar →
      (∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y
          (A / Real.sqrt R),
        ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u ≤ w) (hwt : w ≤ t)
          (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
            (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
          (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
              (H.toHistory.activeStage_mono hvt)) ≤ 2 * (Q * R)) →
      2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * Q) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0)) * Q * T) * A < Dcap →
      H.toHistory.isTracedRegion t y (A / Real.sqrt R) (T / R)
          (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (Q * R)) ∨
        H.CapWindowPoint records (H.toHistory.activeStage t) y t Dcap θcap := by
  obtain ⟨c, hc, hD⟩ := exists_isTracedRegion_or_capWindowPoint_of_scalar_le_along_traces.{u}
  refine ⟨c, hc, fun Θ hΘ hΘ1 C => ?_⟩
  obtain ⟨Cbirth, hCb, hD⟩ := hD Θ hΘ hΘ1 C
  refine ⟨Cbirth, hCb, fun Dstar hDs => ?_⟩
  obtain ⟨Rrad, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, hD⟩ := hD Dstar hDs
  refine ⟨Rrad, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ hqcan hHI hlow hbirth haq
    phi hphi hpinch u t hut hlast hslabs hcurrent hfinal y R A T Q Dcap θcap hR hA hT hQR hu hθ4
    hθ hθΘ hDc hscal hwin
  have hQ : 0 < Q := by
    by_contra h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hR.le]
  have htu : (t : ℝ) - u = T / R := by rw [hu]; ring
  have hTR : 0 < T / R := div_pos hT hR
  have hwin' : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * (Q * R)) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (Q * R)) * ((t : ℝ) - u)) *
        (A / Real.sqrt R) < Dcap := by
    rw [htu, sqrt_exp_metric_distortion_rescale hQ.le hR]
    exact hwin
  have h := hD H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ hqcan hHI hlow hbirth haq
    phi hphi hpinch u t hut hlast hslabs hcurrent hfinal y (Q * R) (A / Real.sqrt R) Dcap θcap
    (div_pos hA (Real.sqrt_pos.mpr hR)) (by linarith) hQR (by linarith) hθΘ hDc hscal hwin'
    (by rw [htu]; exact two_mul_mul_one_sub_le_of_thetaCap_bounds hc hT hQ hR hθ4 hθ)
  rwa [htu] at h

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

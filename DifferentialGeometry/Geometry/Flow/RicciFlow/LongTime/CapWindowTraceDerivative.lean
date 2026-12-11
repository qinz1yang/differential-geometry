module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CapWindowStdCompLate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosenessEndpointWitness
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardActionComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCurvatureComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardAction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosenessWindowedWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowFlowPushforward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WindowComparisonGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapHistory

public section


set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

namespace RetainedCoreHistory

universe u

theorem capWindow_trace_localDt_theta (Θ : ℝ) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ D : ℝ, 0 < D →
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) {p : CutoffParameters} {T₀ : ℝ}
      (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
        GeometricCutoffRecord H.toHistory i p),
      (∀ i hi b, ((records i hi).static b).hasCanonicalWindow) →
      R ≤ p.modelRadius → m₀ ≤ p.modelOrder → p.modelAccuracy ≤ ζ₀ →
    ∀ {pF : CutoffParameters}, (∀ i, GeometricCutoffRecord H.toHistory i pF) →
    ∀ δbound : ℝ, (∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
        pF.delta (H.time i.succ) ≤ δbound) →
      δbound ≤ δ₀ →
    ∀ (qcan a₀ θcap : ℝ), 0 < qcan → θcap ≤ Θ →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hj : T₀ ≤ H.time j.succ) (hl : j.succ ≤ k)
      (y : (H.stage k).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j hj).static b).window x →
      t - H.time j.succ ≤ θcap * (((records j hj).static b).neck.scale)⁻¹ →
      ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j hj).static b).neck.scale →
      1 ≤ a₀ * ((records j hj).static b).neck.scale →
    c * ((records j hj).static b).neck.scale ≤ Gk.flow.scalar t y ∧
      |derivWithin (fun v => Gk.flow.scalar v y) (Iic t) t| ≤ C' * Gk.flow.scalar t y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential Gk.flow t y v| ≤
          C' * Gk.flow.scalar t y * Real.sqrt (Gk.flow.scalar t y) *
            Real.sqrt ((Gk.flow.metric t).inner y v v) := by
  obtain ⟨ε₀, A₀, hε₀, hA₀, hjet₀⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      Θ hΘ.le hΘ1 0
  obtain ⟨ε₁, A₁, hε₁, hA₁, hjet₁⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      Θ hΘ.le hΘ1 1
  obtain ⟨ε₂, A₂, hε₂, hA₂, hjet₂⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      Θ hΘ.le hΘ1 2
  obtain ⟨eta, heta, hlower⟩ := exists_uniform_standard_metric_scalar_lower_comparison Θ hΘ.le hΘ1
  obtain ⟨c₀, hc₀, hscalar₀⟩ := exists_standard_scalar_lower_bound
  set B : ℝ := A₀ + A₁ + A₂ with hBdef
  have hB : 0 ≤ B := by positivity
  set c : ℝ := c₀ / 2 with hcdef
  have hc : 0 < c := by positivity
  set ε : ℝ := min (min ε₀ ε₁) (min ε₂ eta) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (lt_min hε₂ heta)
  refine ⟨c, ((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 6 * Real.sqrt B +
    2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 4 * B) / c ^ 2 +
    (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt B / (c * Real.sqrt c) + 1, hc,
    by positivity, fun C => ?_⟩
  obtain ⟨P, Creset, Cbirth, -, -, hCbirth, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace_late.{u} Θ C hΘ hΘ1
  refine ⟨Cbirth, hCbirth, ?_⟩
  intro D hD
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hwindow⟩ := hbridge D ε ε hD hε hε 4
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
  intro H p T₀ records hcan hRp hmp hζp pF recordsF δbound hdelta hδb qcan a₀ θcap hqcan hθ hHI
    hlow k s Gk hGk hderiv t hkt hts hcur j hj hl y A b x hanchor hage hxD hbirth haq
  obtain ⟨G, L, -, -, hL, -, -, -, -, -, -, -, z, -, hy, Ξ, -, -, hΞmark, hΞ, gflow, S, -, hS2,
      -, -, hS5, -, -, Q, -, hclose⟩ :=
    hwindow H records hcan hRp hmp hζp recordsF δbound hdelta hδb qcan a₀ θcap hqcan hθ hHI
      hlow k s Gk hGk hderiv t hkt hts hcur j hj hl y A b x hanchor hage hxD hbirth haq
  set q := ((records j hj).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j hj).static b).neck.scale_pos
  have hjt : H.time j.succ < t := (H.time_strictMono.monotone hl).trans_lt hkt
  set T := q * (t - H.time j.succ) with hTdef
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hjt.le)
  have hTΘ : T ≤ Θ := by
    have h1 : q * (t - H.time j.succ) ≤ q * (θcap * q⁻¹) := mul_le_mul_of_nonneg_left hage hq.le
    have h2 : q * (θcap * q⁻¹) = θcap := by field_simp
    linarith only [h1, h2, hTdef, hθ]
  have hTmem : T ∈ Icc 0 Θ := ⟨hT0, hTΘ⟩
  have hclT := (hclose T ⟨hT0, le_rfl⟩).1
  have hsmall : ∀ i ≤ 4, Convergence.metricDerivNorm i (S.metric T)
      ((Q.val.metric T).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) z ≤ ε :=
    fun i hi => (hclT i hi z).le
  have hjS : ∀ i ≤ 2, curvDerivNormSq i (S.metric T) z ≤ B := by
    intro i hi
    interval_cases i
    · have h := hjet₀ _ (S.metric T) Q T hTmem z (fun i hi => (hsmall i (by omega)).trans
        ((min_le_left _ _).trans (min_le_left _ _)))
      linarith only [h, hBdef, hA₁, hA₂]
    · have h := hjet₁ _ (S.metric T) Q T hTmem z (fun i hi => (hsmall i (by omega)).trans
        ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h, hBdef, hA₀, hA₂]
    · have h := hjet₂ _ (S.metric T) Q T hTmem z (fun i hi => (hsmall i (by omega)).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      linarith only [h, hBdef, hA₀, hA₁]
  have hRS : c ≤ metricScalarAt (S.metric T) z := by
    have h := (hlower Q (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (S.metric T) T hTmem z (fun i hi =>
      (hsmall i (by omega)).trans ((min_le_right _ _).trans (min_le_right _ _)))).2
    rw [RicciRestriction.metricScalarAt_restrictOpen] at h
    have hQ := hscalar₀ Q z.val T ⟨hT0, hTΘ.trans_lt hΘ1⟩
    have hdiv : c₀ ≤ c₀ / (1 - T) := by
      rw [le_div_iff₀ (by linarith only [hTΘ, hΘ1])]
      nlinarith only [mul_nonneg hc₀.le hT0]
    rw [hcdef]
    linarith only [h, hQ, hdiv]
  have htimeT : H.time j.succ + T / q = t := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne']
    ring
  have hST : S.metric T = localPullMetric (scaleMetric q hq (gflow t)) Ξ hΞ := by
    have h := hS5 T
    rwa [htimeT] at h
  have hgt : gflow t = H.toHistory.backwardSurvivorIncomingMetric j.succ k hl G L t :=
    hS2 t ⟨hkt.le, le_rfl⟩
  have hpoint : (Ξ z).val.val = y :=
    congrArg Subtype.val hΞmark
  have hscalarT : metricScalarAt (S.metric T) z = q⁻¹ * Gk.flow.scalar t y := by
    rw [hST, metricScalarAt_localPullMetric_scaleMetric, hgt,
      EventData.ObservedHistory.metricScalarAt_backwardSurvivorIncomingMetric_terminal _ _ _ _ _ _
        (Gk.flow.metric t) hL, hpoint]
    rfl
  have hjG : ∀ i ≤ 2, curvDerivNormSq i (Gk.flow.metric t) y ≤ q ^ (i + 2) * B := by
    intro i hi
    have h := curvDerivNormSq_localPullMetric_scaleMetric (gflow t) Ξ hΞ hq i z
    rw [← hST, hgt, EventData.ObservedHistory.curvDerivNormSq_backwardSurvivorIncomingMetric_terminal
      _ _ _ _ _ _ (Gk.flow.metric t) hL, hpoint] at h
    have h' : curvDerivNormSq i (Gk.flow.metric t) y =
        q ^ (i + 2) * curvDerivNormSq i (S.metric T) z := by
      rw [h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, one_mul]
    rw [h']
    exact mul_le_mul_of_nonneg_left (hjS i hi) (pow_nonneg hq.le _)
  have hRG : c * q ≤ Gk.flow.scalar t y := by
    have h : Gk.flow.scalar t y = q * metricScalarAt (S.metric T) z := by
      rw [hscalarT, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    rw [h, mul_comm c q]
    exact mul_le_mul_of_nonneg_left hRS hq.le
  have hreg : t ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time k) s Gk.lt).regular := ⟨hkt, hts⟩
  obtain ⟨hd, hg⟩ := abs_scalar_derivatives_le_of_scaled_curvature_jets Gk.flow Gk.equation hreg
    hq hB hc y hjG hRG
  exact ⟨hRG, hd, hg⟩

theorem capWindow_trace_localDt :
    ∃ Ctime₀ : ℝ≥0, 0 < Ctime₀ ∧ ∀ C : ℝ≥0, ∀ θcap : ℝ, θcap < 1 →
    ∃ Cbirth : ℝ, 0 < Cbirth ∧ ∀ Dcap : ℝ, 0 < Dcap →
    ∃ (Rcap : ℝ) (mcap : ℕ), Dcap + 1 < Rcap ∧
    ∃ ζcap δcap : ℝ, 0 < ζcap ∧ 0 < δcap ∧
    ∀ (H : RetainedCoreHistory.{u}) {p : CutoffParameters} {T₀ : ℝ}
      (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
        GeometricCutoffRecord H.toHistory i p),
      (∀ i hi b, ((records i hi).static b).hasCanonicalWindow) →
      Rcap ≤ p.modelRadius → mcap ≤ p.modelOrder → p.modelAccuracy ≤ ζcap →
    ∀ {pF : CutoffParameters}, (∀ i, GeometricCutoffRecord H.toHistory i pF) →
    ∀ δbound : ℝ, (∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
        pF.delta (H.time i.succ) ≤ δbound) →
      δbound ≤ δcap →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hj : T₀ ≤ H.time j.succ) (hl : j.succ ≤ k)
      (y : (H.stage k).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j hj).static b).window x →
      t - H.time j.succ ≤ θcap * (((records j hj).static b).neck.scale)⁻¹ →
      ‖x.val‖ < Dcap + 1 →
      qcan ≤ Cbirth * ((records j hj).static b).neck.scale →
      1 ≤ a₀ * ((records j hj).static b).neck.scale →
    |derivWithin (fun v => Gk.flow.scalar v y) (Iic t) t| ≤
        (Ctime₀ : ℝ) * Gk.flow.scalar t y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        |Evolution.Curvature.scalarDifferential Gk.flow t y v| ≤
          (Ctime₀ : ℝ) * Gk.flow.scalar t y * Real.sqrt (Gk.flow.scalar t y) *
            Real.sqrt ((Gk.flow.metric t).inner y v v) := by
  obtain ⟨τQ, hτQ, hL6⟩ :=
    exists_uniform_orientedWitness_of_standard_close_endpoint (δ := 1 / 4) (by norm_num)
      (by norm_num)
  obtain ⟨CA, hCA, hA⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_scalar_derivative_bounds_of_window_orientedWitness.{u}
  obtain ⟨c₀, hc₀, hQlow⟩ := exists_standard_scalar_lower_bound
  set Θ₃ := 2 * τQ / (c₀ + 2 * τQ) with hΘ₃def
  have hΘ₃ : 0 < Θ₃ := by positivity
  have hΘ₃1 : Θ₃ < 1 := by
    rw [hΘ₃def, div_lt_one (by positivity)]
    linarith only [hc₀]
  obtain ⟨cB, CB, hcB, hCB, hyoung⟩ := capWindow_trace_localDt_theta.{u} Θ₃ hΘ₃ hΘ₃1
  set Ctime₀ : ℝ≥0 := ⟨max CA CB, le_max_of_le_left hCA.le⟩ with hC₀def
  have hC₀ : (Ctime₀ : ℝ) = max CA CB := rfl
  refine ⟨Ctime₀, by rw [← NNReal.coe_pos, hC₀]; exact lt_max_of_lt_left hCA, ?_⟩
  intro C θcap hθcap
  set Θ := max θcap (1 / 2) with hΘdef
  have hΘ1 : Θ < 1 := max_lt hθcap (by norm_num)
  have hΘ0 : 0 < Θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨eta, heta, hlower⟩ :=
    exists_uniform_standard_metric_scalar_lower_comparison Θ hΘ0.le hΘ1
  obtain ⟨Pb, Creset, Cb1, -, -, hCb1, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace_late.{u} Θ C hΘ0 hΘ1
  obtain ⟨Cb2, hCb2, hy2⟩ := hyoung C
  refine ⟨min Cb1 Cb2, lt_min hCb1 hCb2, fun Dcap hDcap => ?_⟩
  obtain ⟨DW, NW, eW, hDW, heW, hwit⟩ := hL6 Θ (Dcap + 1) hΘ1
  obtain ⟨R1, hR1, m1, -, ζ1, δ1, hζ1, -, hδ1', hbr⟩ :=
    hbridge DW eW eta (by linarith only [hDW, hDcap]) heW heta NW
  obtain ⟨R2, hR2, m2, -, ζ2, δ2, hζ2, -, hδ2, hyc⟩ := hy2 Dcap hDcap
  refine ⟨max R1 R2, max m1 m2, hR2.trans_le (le_max_right _ _),
    min ζ1 ζ2, min δ1 δ2, lt_min hζ1 hζ2, lt_min hδ1' hδ2, ?_⟩
  intro H p T₀ records hcan hrad hord hacc pF recordsF δbound hdelta hδb qcan a₀ hqcan hHI1
    hHI2 k s Gk hGk hderiv t hkt hts hcur j hj hl y A b x hanchor hage hxD hbirth haq
  set q := ((records j hj).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j hj).static b).neck.scale_pos
  have hba : H.time j.succ ≤ H.time k := H.time_strictMono.monotone hl
  have hθΘ : θcap ≤ Θ := le_max_left _ _
  have hxD' : ‖x.val‖ < DW + 1 := by linarith only [hxD, hDW]
  have hbirth1 : qcan ≤ Cb1 * q :=
    hbirth.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq.le)
  have hbirth2 : qcan ≤ Cb2 * q :=
    hbirth.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le)
  obtain ⟨G, L, hG, -, hL, -, -, -, -, -, -, -, z, hzx, hy, Ξ, -, -, hΞmark, hΞ, gflow, S,
      -, hS2, hS3, -, hS5, -, -, Q, -, hclose⟩ :=
    hbr H records hcan ((le_max_left _ _).trans hrad) ((le_max_left _ _).trans hord)
      (hacc.trans (min_le_left _ _)) recordsF δbound hdelta (hδb.trans (min_le_left _ _))
      qcan a₀ θcap hqcan hθΘ hHI1 hHI2 k s Gk hGk hderiv t hkt hts hcur
      j hj hl y A b x hanchor hage hxD' hbirth1 haq
  have hyz : (Ξ z).val.val = y := congrArg Subtype.val hΞmark
  set T := q * (t - H.time j.succ) with hTdef
  have hjt : H.time j.succ < t := hba.trans_lt hkt
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hjt.le)
  have hTθ : T ≤ θcap := by
    have h1 := mul_le_mul_of_nonneg_left hage hq.le
    rwa [mul_comm θcap, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h1
  have hTmem : T ∈ Icc 0 T := ⟨hT0, le_rfl⟩
  have htT : H.time j.succ + T / q = t := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne']
    ring
  have hST := H.capWindow_flow_metric_eq Gk hl hΞ hq hG hL hS2 hS5 T hTmem
    (by rw [htT]; linarith only [hkt])
  rw [htT] at hST
  have hΦ := H.toHistory.isLocalDiffeomorph_backwardSurvivorIncomingDomain_val_val j.succ k hl G hΞ
  have hCAt : CA ≤ (Ctime₀ : ℝ) := by rw [hC₀]; exact le_max_left _ _
  have hCBt : CB ≤ (Ctime₀ : ℝ) := by rw [hC₀]; exact le_max_right _ _
  by_cases hyng : t - H.time j.succ ≤ Θ₃ * q⁻¹
  · obtain ⟨hcR, hd, hg⟩ := hyc H records hcan ((le_max_right _ _).trans hrad)
      ((le_max_right _ _).trans hord) (hacc.trans (min_le_right _ _)) recordsF δbound hdelta
      (hδb.trans (min_le_right _ _)) qcan a₀ Θ₃ hqcan le_rfl hHI1 hHI2 k s Gk hGk hderiv t hkt
      hts hcur j hj hl y A b x hanchor hyng hxD hbirth2 haq
    have hR0 : 0 ≤ Gk.flow.scalar t y := le_trans (mul_nonneg hcB.le hq.le) hcR
    refine ⟨hd.trans (mul_le_mul_of_nonneg_right hCBt (sq_nonneg _)), fun v => (hg v).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCBt hR0) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · have hTΘ₃ : Θ₃ ≤ T := by
      have h1 := mul_le_mul_of_nonneg_left (not_le.mp hyng).le hq.le
      rwa [mul_comm Θ₃, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h1
    have hT1 : T < 1 := hTθ.trans_lt hθcap
    have hlow := (hlower Q (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow DW) (S.metric T) T
      ⟨hT0, hTθ.trans hθΘ⟩ z (fun i hi => ((hclose T hTmem).2 i hi z).le)).2
    rw [RicciRestriction.metricScalarAt_restrictOpen] at hlow
    have hτ := le_mul_of_half_standard_scalar_lower hτQ.le hc₀ hT1
      (hQlow Q z.val T ⟨hT0, hT1⟩) hlow hTΘ₃
    have hw : ∀ o, OrientedWitness S _ o (1 / 4) standardModelKappa z T := fun o =>
      hwit Q T hT0 (hTθ.trans hθΘ) S hS3 (fun τ hτ' => (hclose τ hτ').1) o z
        (by rw [hzx]; linarith only [hxD]) hτ
    have h := hA Gk S hS3 hΦ hq hkt hts le_rfl hST hw le_rfl Ctime₀ Ctime₀ hCAt hCAt
    subst hyz
    exact h

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

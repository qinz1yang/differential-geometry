module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AlongGeodesic
public import DifferentialGeometry.Analysis.Integration.Fatou
public import DifferentialGeometry.Topology.Semicontinuity
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (mem_regularizedStage_Ioo)

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T B v : ℝ} {p : (H.stage last).Carrier}

open Classical in
variable (H) in
private def pieceLagrangian (hle : first ≤ last) (T v : ℝ) (p : (H.stage last).Carrier)
    (j : H.StageInterval first last) (Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (r : ℝ) : ℝ :=
  if hZ : (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T v p then
    H.stageRegularizedLagrangian j.val T (H.historyLCurve hle T v p ⟨Z, hZ⟩ j) r
  else 0

private theorem pieceLagrangian_of_mem (j : H.StageInterval first last) {Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hZ : (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T v p) (r : ℝ) :
    H.pieceLagrangian hle T v p j Z r =
      H.stageRegularizedLagrangian j.val T (H.historyLCurve hle T v p ⟨Z, hZ⟩ j) r := by
  unfold pieceLagrangian
  exact dite_eq_left hZ

private theorem continuousAt_pieceLagrangian (hv : 0 < v) {Z₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hZ₀ : (Z₀ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpOpenDomain hle T v p)
    (j : H.StageInterval first last) {r : ℝ}
    (hr : r ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) :
    ContinuousAt (fun Z => H.pieceLagrangian hle T v p j Z r) Z₀ := by
  have hdom₀ := historyLExpOpenDomain_subset_historyLExpDomain hZ₀
  have hupper : T - 0 ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    obtain ⟨lo₀, -, W₀, -, -, ha₀, -⟩ :=
      hasHistoryLInitialVector_historyLCurve (⟨Z₀, hdom₀⟩ : H.historyLExpDomain hle T v p)
    have h := W₀.upper_mem_Icc
    rwa [ha₀] at h
  have hb := H.regularizedStage_bounds le_rfl hv.le hupper
    (isHistoryLGeodesicOn_historyLCurve (⟨Z₀, hdom₀⟩ : H.historyLExpDomain hle T v p)).1 j
  have hr0v : r ∈ Ioo 0 v := ⟨hb.1.trans_lt hr.1, hr.2.trans_le hb.2.2⟩
  obtain ⟨V, hV, hZ₀V, -, hVdom, lo, hi, hlo, hhi, W, K, hK, hrK, hKW, β, hβ, -, hrep⟩ :=
    exists_contMDiffOn_window_family_historyLCurve hv hZ₀ hr0v
  have hIoo := mem_Ioo_of_mem_regularizedStage_Ioo hr
  have hjW : lo ≤ j.val ∧ j.val ≤ hi :=
    LWindow.mem_range_of_mem_clock_Icc W (hKW hrK) ⟨hIoo.1.le, hIoo.2.le⟩
  have hopen : IsOpen (V ×ˢ K) := hV.prod hK
  have hG := continuousOn_lRegularizedLagrangian_family_of_contMDiffOn_one W.S W.solution T hV hK
    (hβ.of_le (by decide)) subset_rfl fun s hs => W.mem_carrier (Ioo_subset_Icc_self (hKW hs))
  have hpair : ContinuousAt (fun Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => (Z, r)) Z₀ :=
    continuousAt_id.prodMk continuousAt_const
  have hGc : ContinuousAt (fun Z => lRegularizedLagrangian W.S T (fun s => β (Z, s)) r) Z₀ :=
    ContinuousAt.comp (f := fun Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => (Z, r))
      ((hG (Z₀, r) ⟨hZ₀V, hrK⟩).continuousAt (hopen.mem_nhds ⟨hZ₀V, hrK⟩)) hpair
  refine hGc.congr ?_
  filter_upwards [hV.mem_nhds hZ₀V] with Z hZ
  have hO : IsOpen (K ∩ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    := hK.inter isOpen_Ioo
  have hev : H.historyLCurve hle T v p ⟨Z, hVdom Z hZ⟩ j =ᶠ[𝓝 r]
      W.f ⟨j.val, hjW⟩ ∘ fun s => β (Z, s) := by
    filter_upwards [hO.mem_nhds ⟨hrK, hr⟩] with s hs
    exact hrep Z hZ ⟨j.val, hjW⟩ s ⟨hs.1, mem_regularizedStage_Ioo W.nonneg (hKW hs.1)
      (mem_Ioo_of_mem_regularizedStage_Ioo hs.2)⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun s => β (Z, s)) r :=
    ((((hβ (Z, r) ⟨hZ, hrK⟩).contMDiffAt (hopen.mem_nhds ⟨hZ, hrK⟩)).comp r
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by decide))
  rw [pieceLagrangian_of_mem j (hVdom Z hZ) r, _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stageRegularizedLagrangian_congr_nhds
    j.val T hev, H.stageRegularizedLagrangian_comp_eq_of_localPullMetric j.val W.S
    (W.f ⟨j.val, hjW⟩) (W.localDiffeomorph _) T hmd
    (W.metric ⟨j.val, hjW⟩ r (mem_regularizedStage_Ioo W.nonneg (hKW hrK) hIoo))]

private theorem neg_le_stageRegularizedLagrangian
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (j : H.StageInterval first last) (β : ℝ → (H.stage j.val).Carrier) {r : ℝ}
    (hr : r ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) :
    -(2 * B * r ^ 2) ≤ H.stageRegularizedLagrangian j.val T β r := by
  have hsc := hfloor j.val _ (H.mapsTo_regularizedStage_Ioo T 0 v j.val hr) (β r)
  have hkin : 0 ≤ (H.stageMetric j.val (T - r ^ 2)).inner (β r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) β r)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) β r) := by
    by_cases h0 : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) β r = 0
    · rw [h0]
      simp
    · exact ((H.stageMetric j.val _).pos _ _ h0).le
  unfold stageRegularizedLagrangian
  nlinarith [sq_nonneg r]

private theorem regularizedStage_le_of_mem_historyLExpDomain (hv : 0 < v)
    (Z : H.historyLExpDomain hle T v p) (j : H.StageInterval first last) :
    H.regularizedStageStart T 0 j.val ≤ H.regularizedStageEnd T v j.val := by
  have hupper : T - 0 ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    obtain ⟨lo₀, -, W₀, -, -, ha₀, -⟩ := hasHistoryLInitialVector_historyLCurve Z
    have h := W₀.upper_mem_Icc
    rwa [ha₀] at h
  exact (H.regularizedStage_bounds le_rfl hv.le hupper
    (isHistoryLGeodesicOn_historyLCurve Z).1 j).2.1

private theorem lowerSemicontinuousAt_integral_pieceLagrangian
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x) (hv : 0 < v) {Z₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hZ₀ : (Z₀ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpOpenDomain hle T v p)
    (j : H.StageInterval first last) :
    LowerSemicontinuousAt (fun Z => ∫ r in Ioo (H.regularizedStageStart T 0 j.val)
      (H.regularizedStageEnd T v j.val), H.pieceLagrangian hle T v p j Z r) Z₀ := by
  classical
  set I : Set ℝ := Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)
    with hI
  have hIfin : (volume : Measure ℝ) I ≠ ⊤ := by
    have h : (volume : Measure ℝ) (Icc (H.regularizedStageStart T 0 j.val)
        (H.regularizedStageEnd T v j.val)) < ⊤ := isCompact_Icc.measure_lt_top
    exact ne_of_lt (lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self) h)
  have hneg : Integrable (fun r : ℝ => -(2 * B * r ^ 2)) (volume.restrict I) := by
    have h : Integrable (fun r : ℝ => 2 * B * r ^ 2) (volume.restrict I) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    change Integrable (-(fun r : ℝ => 2 * B * r ^ 2)) (volume.restrict I)
    exact h.neg
  have hg : Integrable (fun r : ℝ => (0 : ℝ) ⊓ (-(2 * B * r ^ 2))) (volume.restrict I) := by
    change Integrable ((fun _ : ℝ => (0 : ℝ)) ⊓ fun r : ℝ => -(2 * B * r ^ 2))
      (volume.restrict I)
    exact (integrable_const (0 : ℝ)).inf hneg
  have hfint : ∀ Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      Integrable (H.pieceLagrangian hle T v p j Z) (volume.restrict I) := by
    intro Z
    by_cases hZ : Z ∈ H.historyLExpDomain hle T v p
    · have hab := regularizedStage_le_of_mem_historyLExpDomain hv ⟨Z, hZ⟩ j
      have h := intervalIntegrable_stageRegularizedLagrangian_historyLCurve hv ⟨Z, hZ⟩ j
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at h
      exact h.congr_fun (fun r _ => (pieceLagrangian_of_mem j hZ r).symm) measurableSet_Ioo
    · have hzero : H.pieceLagrangian hle T v p j Z = fun _ => (0 : ℝ) := by
        funext r
        simp only [pieceLagrangian, dite_eq_right hZ]
      rw [hzero]
      exact integrable_zero ℝ ℝ (volume.restrict I)
  have hbound : ∀ Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, ∀ᵐ r ∂(volume.restrict I),
      (0 : ℝ) ⊓ (-(2 * B * r ^ 2)) ≤ H.pieceLagrangian hle T v p j Z r := by
    intro Z
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    by_cases hZ : Z ∈ H.historyLExpDomain hle T v p
    · rw [pieceLagrangian_of_mem j hZ r]
      exact (inf_le_right : (0 : ℝ) ⊓ (-(2 * B * r ^ 2)) ≤ -(2 * B * r ^ 2)).trans
        (neg_le_stageRegularizedLagrangian hfloor j
          (H.historyLCurve hle T v p ⟨Z, hZ⟩ j) hr)
    · have hzero : H.pieceLagrangian hle T v p j Z r = 0 := by
        simp only [pieceLagrangian, dite_eq_right hZ]
      rw [hzero]
      exact inf_le_left
  have hcont : ∀ᵐ r ∂(volume.restrict I),
      ContinuousAt (fun Z => H.pieceLagrangian hle T v p j Z r) Z₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact continuousAt_pieceLagrangian hv hZ₀ j hr
  exact MeasureTheory.lowerSemicontinuousAt_integral_of_continuousAt_of_integrable_le
    (X := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (x₀ := Z₀) (μ := volume) (s := I) hg hbound hfint hcont

private theorem historyLCurve_last_zero (Z : H.historyLExpDomain hle T v p) :
    H.historyLCurve hle T v p Z ⟨last, hle, le_rfl⟩ 0 = p := by
  obtain ⟨lo, hlo, W, x, Zx, ha0, hx, -, hdom, heqB⟩ := hasHistoryLInitialVector_historyLCurve Z
  obtain ⟨α₁, J, hJo, hJc, h0J, -, hcurve⟩ := hdom
  have hupper : T - 0 ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    have h := W.upper_mem_Icc
    rwa [ha0] at h
  have h0 : (0 : ℝ) ∈ Icc (H.regularizedStageStart T 0 last) (H.regularizedStageEnd T W.b last) :=
    ⟨(H.regularizedStageStart_eq_of_mem_Icc le_rfl hupper).le, Real.sqrt_nonneg _⟩
  have e := heqB ⟨last, W.le, le_rfl⟩ h0
  have hc : lRegularizedCurve W.S W.D T x Zx 0 = x :=
    (lRegularizedCurve_eqOn W.S W.solution T hJo hJc h0J hcurve h0J).trans hcurve.1
  simp only [Function.comp_apply, hc, hx] at e
  exact e.symm

private theorem measurableSet_historyMinDomain_of_isOpen
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x) (hv : 0 < v) {U : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hU : IsOpen U) (hKU : H.historyMinDomain hle T B v p ⊆ U)
    (hUd : U ⊆ H.historyLExpDomain hle T v p) {f : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → (H.stage first).Carrier}
    (hf : ContinuousOn f U)
    (hfeq : ∀ Z (hZ : Z ∈ H.historyLExpDomain hle T v p), f Z = H.historyLExp hle T v p ⟨Z, hZ⟩)
    {L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ} (hL : ∀ Z ∈ U, LowerSemicontinuousAt L Z)
    (hLeq : ∀ Z (hZ : Z ∈ H.historyLExpDomain hle T v p),
      L Z = H.historyLAction hle T v p ⟨Z, hZ⟩) :
    @MeasurableSet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (H.historyMinDomain hle T B v p) := by
  set c := H.regularizedCost first last hle T B 0 v p with hcdef
  have hchar : ∀ Z ∈ U, Z ∈ H.historyMinDomain hle T B v p ↔ ((L Z : ℝ) : WithTop ℝ) ≤ c (f Z) := by
    intro Z hZU
    have hd := hUd hZU
    set Zd : H.historyLExpDomain hle T v p := ⟨Z, hd⟩
    constructor
    · intro hK
      rw [hfeq Z hd, hLeq Z hd]
      exact (regularizedCost_historyLExp_eq hfloor hv Zd hK).ge
    · intro hle'
      have hgeo := isHistoryLGeodesicOn_historyLCurve Zd
      have hupper : T - 0 ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
        obtain ⟨lo₀, -, W₀, -, -, ha₀, -⟩ := hasHistoryLInitialVector_historyLCurve Zd
        have h := W₀.upper_mem_Icc
        rwa [ha₀] at h
      have hAC := absolutelyContinuousOnInterval_historyLCurve hv Zd
      have hact := regularizedExtendedAction_historyLCurve_eq_historyLAction_of_mem hfloor hv Zd
      have hmem : H.regularizedExtendedAction first last T B 0 v (H.historyLCurve hle T v p Zd) ∈
          H.regularizedActionValues first last hle T B 0 v p
            (H.historyLCurve hle T v p Zd ⟨first, le_rfl, hle⟩ v) := by
        refine ⟨le_rfl, hv.le, hupper, hgeo.1, _, hAC, historyLCurve_last_zero Zd, rfl,
          fun i hf hl => ?_, rfl⟩
        obtain ⟨z, -, h1, h2⟩ := hgeo.2.1 i hf hl
        exact ⟨z, h1, h2⟩
      have hcle := H.regularizedCost_le_of_competitor first last hle T B 0 v p _ hmem
      have hfZ : f Z = H.historyLCurve hle T v p Zd ⟨first, le_rfl, hle⟩ v := hfeq Z hd
      rw [hfZ, hLeq Z hd, ← hact] at hle'
      refine ⟨H.historyLCurve hle T v p Zd, hgeo, hasHistoryLInitialVector_historyLCurve Zd,
        hAC, historyLCurve_last_zero Zd, le_antisymm hle' hcle, ?_⟩
      rw [hact]
      exact WithTop.coe_ne_top
  set O : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := {Z | Z ∈ U ∧ c (f Z) < ((L Z : ℝ) : WithTop ℝ)} with hOdef
  have hKeq : H.historyMinDomain hle T B v p = U \ O := by
    ext Z
    constructor
    · intro hK
      have hZU := hKU hK
      exact ⟨hZU, fun hO => not_lt.2 ((hchar Z hZU).1 hK) hO.2⟩
    · rintro ⟨hZU, hnO⟩
      exact (hchar Z hZU).2 (not_lt.1 fun h => hnO ⟨hZU, h⟩)
  have hO : IsOpen O := by
    rw [hOdef]
    exact DifferentialGeometry.Topology.isOpen_setOf_upperSemicontinuous_comp_lt_lowerSemicontinuous
      hU hf (upperSemicontinuous_regularizedCost (hle := hle) (p := p) hv hfloor)
      (fun Z hZ => (hL Z hZ).lowerSemicontinuousWithinAt U)
  rw [hKeq]
  have hUm : @MeasurableSet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) U :=
    MeasurableSpace.measurableSet_generateFrom hU
  have hOm : @MeasurableSet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) O :=
    MeasurableSpace.measurableSet_generateFrom hO
  exact @MeasurableSet.diff DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) U O hUm hOm

theorem measurableSet_historyMinDomain_of_mem_Ioo (hv : 0 < v)
    (hend : T - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first))
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x) :
    @MeasurableSet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (H.historyMinDomain hle T B v p) := by
  classical
  rcases (H.historyMinDomain hle T B v p).eq_empty_or_nonempty with he | ⟨Z₁, hZ₁⟩
  · rw [he]
    exact @MeasurableSet.empty DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
  have hsubU := historyMinDomain_subset_historyLExpOpenDomain (hle := hle) (p := p) hv hend hfloor
  obtain ⟨f, hf, hfeq⟩ := exists_contMDiffOn_historyLExp (hle := hle) (p := p) hv
    (H.historyLExp hle T v p ⟨Z₁, historyMinDomain_subset_historyLExpDomain hZ₁⟩)
  set L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ := fun Z => ∑ j : H.StageInterval first last,
    ∫ r in Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      H.pieceLagrangian hle T v p j Z r with hLdef
  have hLeq : ∀ Z (hZ : Z ∈ H.historyLExpDomain hle T v p),
      L Z = H.historyLAction hle T v p ⟨Z, hZ⟩ := by
    intro Z hZ
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [stageRegularizedAction, intervalIntegral.integral_of_le
      (regularizedStage_le_of_mem_historyLExpDomain hv ⟨Z, hZ⟩ j), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ => pieceLagrangian_of_mem j hZ r
  refine measurableSet_historyMinDomain_of_isOpen hfloor hv (isOpen_historyLExpOpenDomain hv)
    hsubU historyLExpOpenDomain_subset_historyLExpDomain hf.continuousOn hfeq
    (fun Z hZ => lowerSemicontinuousAt_sum fun j _ =>
      lowerSemicontinuousAt_integral_pieceLagrangian hfloor hv hZ j) hLeq

theorem measurableSet_historyMinDomain (hv : 0 < v)
    (hT : T ∈ Ico (H.time last) (H.stageEndTime last))
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x) :
    @MeasurableSet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (H.historyMinDomain hle T B v p) := by
  rcases (H.historyMinDomain hle T B v p).eq_empty_or_nonempty with he | ⟨Z₁, hZ₁⟩
  · rw [he]
    exact @MeasurableSet.empty DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
  obtain ⟨U, hU, hKU, hUd, ⟨f, hf, hfeq⟩, L, hL, hLeq⟩ :=
    exists_isOpen_superset_historyMinDomain_subset_historyLExpDomain (hle := hle) (p := p) hv hT
      hfloor (H.historyLExp hle T v p ⟨Z₁, historyMinDomain_subset_historyLExpDomain hZ₁⟩)
  exact measurableSet_historyMinDomain_of_isOpen hfloor hv hU hKU hUd hf.continuousOn hfeq
    (fun Z hZ => (hL.continuousAt (hU.mem_nhds hZ)).lowerSemicontinuousAt) hLeq

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

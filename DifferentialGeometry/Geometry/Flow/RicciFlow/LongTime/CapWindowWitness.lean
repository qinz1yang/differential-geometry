module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SlabWitnessTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardWindowCapWitness
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalScalarGradient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapCurvatureJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosenessWindowedWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowFlowPushforward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WindowComparisonGeometry

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

theorem abs_mfderiv_metricScalarAt_le_of_scaled_jet {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (g : Q.Metric) {q B c : ℝ} (hq : 0 < q) (hc : 0 < c) (x : Q.Carrier)
    (hfirst : curvDerivNormSq 1 g x ≤ q ^ 3 * B) (hR : c * q ≤ metricScalarAt g x)
    (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
      (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt B / (c * Real.sqrt c) *
        metricScalarAt g x * Real.sqrt (metricScalarAt g x) * Real.sqrt (g.inner x v v) :=
  abs_scalarDifferential_le_of_scaled_curvature_jet
    (⟨fun _ => g⟩ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Q.Carrier))
    (t := 0) hq hc x hfirst hR v

namespace MetricCutCapEvent.PresentedStaticCap
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.exists_capWitness_of_standardClose {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (Cs Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 1 ≤ Cs ∧ 0 < εcap ∧
    ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
      {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m →
      ∀ C1 C2 : ℝ, Cs ≤ C1 → Cs ≤ C2 → ∀ x : Topology.Manifold.ThreeBall,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric ε C1 C2 (S.inclusion (S.witness.cap x)),
        W.capTubeHasNeckChart ε := by
  obtain ⟨ε₀', c₀, B, hε₀', hc₀, hB, hjet⟩ :=
    Surgery.Topology.exists_presentedStaticCap_window_curvature_bounds.{u}
  obtain ⟨S₀⟩ := standard_solution_nonempty
  obtain ⟨eta, heta, hlower⟩ :=
    exists_uniform_standard_metric_scalar_lower_comparison 0 le_rfl zero_lt_one
  obtain ⟨Cw, hCw, hM4⟩ := exists_window_cap_spatialCanonicalWitness_of_standard_close
    (r := DifferentialGeometry.Geometry.Neck.transitionEnd + 1) (Θ := 0) hε hε' zero_lt_one
  obtain ⟨Λ, hΛ, hplace⟩ := StandardSolution.exists_window_ball_placement (Θ := 0) zero_lt_one
  set L := 4 * Cw + 1 with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hΛL : 0 ≤ Λ * (L + 1) := by positivity
  obtain ⟨Dw, N, e, hrD, he, hwin⟩ := hM4 (Λ * (L + 1))
  set Cg : ℝ := (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt B / (c₀ * Real.sqrt c₀)
    with hCgdef
  have hTE : 0 < DifferentialGeometry.Geometry.Neck.transitionEnd := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  refine ⟨max Cw Cg, Dw + 1, max N 4, min (min e eta) ε₀', hCw.trans (le_max_left _ _),
    lt_min (lt_min he heta) hε₀', ?_⟩
  intro P Q a s E fixed D ε₀ m b S hS hacc hrad hord C1 C2 hC1 hC2 x
  have hεe : ε₀ ≤ e := hacc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεeta : ε₀ ≤ eta := hacc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεjet : ε₀ ≤ ε₀' := hacc.trans (min_le_right _ _)
  have hNm : N ≤ m := (le_max_left _ _).trans hord
  have h4m : 4 ≤ m := (le_max_right _ _).trans hord
  have hDw0 : 0 < Dw := by linarith
  have hDwD : Dw ≤ D := by linarith
  have hsub : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw ≤ DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D :=
    fun _ hx => hx.trans_le (add_le_add hDwD (le_refl 1))
  obtain ⟨u, hu, hux⟩ : ∃ u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      S.window u = S.inclusion (S.witness.cap x) := by
    obtain ⟨-, -, -, -, -, -, -, hcover⟩ := hS
    exact hcover x
  set S' := S.restrictCanonicalWindow hS hDw0 hDwD (le_refl m) (le_refl ε₀) with hS'def
  let z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw := ⟨u.val, show ‖u.val‖ < Dw + 1 by linarith⟩
  have hz : ‖z.val‖ < DifferentialGeometry.Geometry.Neck.transitionEnd + 1 := by
    change ‖u.val‖ < _
    linarith
  have hzS : S'.window z = S.inclusion (S.witness.cap x) := by
    rw [hS'def, EventData.MetricCutCapEvent.PresentedStaticCap.restrictCanonicalWindow_window]
    exact hux
  have hq : 0 < S'.neck.scale := S'.neck.scale_pos
  have hclose : ∀ i ≤ m, ∀ v : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i S'.witness.windowMetric
        ((S₀.val.metric 0).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw)) v < ε₀ := by
    intro i hi v
    have hv : ‖v.val‖ < Dw + 1 := v.2
    have h := DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.metricDerivNorm_flat hsub S.witness.windowMetric
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) i v
    rw [SmoothRiemannianMetric.restrictOpen_flat] at h
    rw [S₀.val.initial]
    exact h.trans_lt (S.metricDerivNorm_window_lt hi _ (show ‖v.val‖ < D by linarith))
  have hlow' : ∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw,
      (∀ v : TangentSpace (𝓡 3) y,
        (1 / 2) * ((S₀.val.metric 0).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw)).inner y v v ≤
          S'.witness.windowMetric.inner y v v) ∧
      (1 / 2) * metricScalarAt ((S₀.val.metric 0).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw)) y ≤
        metricScalarAt S'.witness.windowMetric y := fun y =>
    hlower S₀ _ _ 0 ⟨le_rfl, le_rfl⟩ y fun j hj =>
      (hclose j (by omega) y).le.trans hεeta
  have hzr : ‖(z : EuclideanSpace ℝ (Fin 3))‖ + Λ * (L + 1) < Dw + 1 := by
    have h := hz
    linarith
  obtain ⟨hcpt, -⟩ := hplace Dw L z hL0 hzr S₀ 0 ⟨le_rfl, le_rfl⟩ S'.witness.windowMetric
    (fun y v => (hlow' y).1 v)
  have hg : S'.witness.windowMetric = localPullMetric (scaleMetric S'.neck.scale hq E.outputMetric)
      S'.window S'.window_isLocalDiffeomorph := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner, scaleMetric_inner]
    exact S'.window_inner y v w
  obtain ⟨hRout, hjout⟩ := hjet S' hεjet h4m z (show ‖z.val‖ < Dw by linarith)
  have hgradOut : ∀ w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (S'.window z),
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) (S'.window z) w)| ≤
        C2 * metricScalarAt E.outputMetric (S'.window z) *
          Real.sqrt (metricScalarAt E.outputMetric (S'.window z)) *
          Real.sqrt (E.outputMetric.inner (S'.window z) w w) := by
    intro w
    have h1 : curvDerivNormSq 1 E.outputMetric (S'.window z) ≤ S'.neck.scale ^ 3 * B :=
      (hjout 1 (by norm_num)).trans_eq (by ring)
    have hR0 : 0 ≤ metricScalarAt E.outputMetric (S'.window z) :=
      le_trans (by positivity) hRout
    have hCgC2 : Cg ≤ C2 := (le_max_right _ _).trans hC2
    refine (abs_mfderiv_metricScalarAt_le_of_scaled_jet E.outputMetric hq hc₀ _ h1 hRout
      w).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCgC2 hR0) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hgradG := abs_mfderiv_metricScalarAt_localPullMetric_scaleMetric_le E.outputMetric
    S'.window S'.window_isLocalDiffeomorph hq z hgradOut
  have key : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (localPullMetric (scaleMetric S'.neck.scale hq
      E.outputMetric) S'.window S'.window_isLocalDiffeomorph) ε Cw C2 z,
      W.capTubeHasNeckChart ε ∧ 2 * W.radius < L := by
    rw [← hg]
    have hgradG' : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt S'.witness.windowMetric) z v)| ≤
          C2 * metricScalarAt S'.witness.windowMetric z *
            Real.sqrt (metricScalarAt S'.witness.windowMetric z) *
            Real.sqrt (S'.witness.windowMetric.inner z v v) := by
      rw [hg]
      exact hgradG
    obtain ⟨W, hW, -⟩ := hwin S₀ 0 ⟨le_rfl, le_rfl⟩ S'.witness.windowMetric
      (fun i hi v => (hclose i (hi.trans hNm) v).trans_le hεe) z hz C2
      ((le_max_left _ _).trans hC2) hgradG'
    refine ⟨W, hW, ?_⟩
    have hQ1 : 1 ≤ metricScalarAt (S₀.val.metric 0) z.val :=
      S₀.val.one_le_scalar 0 (S₀.mem_domain_of_mem_Icc zero_lt_one ⟨le_rfl, le_rfl⟩) z.val
    have hlowz := (hlow' z).2
    rw [RicciRestriction.metricScalarAt_restrictOpen] at hlowz
    have hRS : 1 / 2 ≤ metricScalarAt S'.witness.windowMetric z := by
      linarith only [hlowz, hQ1]
    have hs : 1 / 2 ≤ Real.sqrt (metricScalarAt S'.witness.windowMetric z) := by
      have h := Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤
        metricScalarAt S'.witness.windowMetric z by linarith only [hRS])
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hr0 : 0 ≤ W.radius :=
      (inv_nonneg.mpr (Real.sqrt_nonneg _)).trans W.radius_lower
    have hup := W.radius_upper
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith only [hRS]))] at hup
    linarith only [mul_le_mul_of_nonneg_left hs hr0, hup, hLdef]
  obtain ⟨W, hW, hWr⟩ := key
  rw [hg] at hcpt
  have hinj : Function.Injective S'.window := S'.window_smooth.isEmbedding.injective
  have hscale : scaleMetric S'.neck.scale⁻¹ (inv_pos.mpr hq)
      (scaleMetric S'.neck.scale hq E.outputMetric) = E.outputMetric :=
    SmoothRiemannianMetric.ext_inner fun v w₁ w₂ => by
      simp only [scaleMetric_inner]
      field_simp
  have hC1' : Cw ≤ C1 := (le_max_left _ _).trans hC1
  rw [← hzS, ← hscale]
  exact ⟨((W.pushforwardOfInjectiveULift S'.window_isLocalDiffeomorph hinj hWr hcpt).scaleMetric
      S'.neck.scale⁻¹ (inv_pos.mpr hq)).enlargeConstants hC1' le_rfl,
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.scaleMetric S'.neck.scale⁻¹ (inv_pos.mpr hq)
      (hW.pushforwardOfInjectiveULift S'.window_isLocalDiffeomorph hinj hWr hcpt)).enlarge_constants
      hC1' le_rfl⟩

end MetricCutCapEvent.PresentedStaticCap

namespace GeometricCutoffRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.hcapW_of_standardClose {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (Cs Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 1 ≤ Cs ∧ 0 < εcap ∧
    ∀ {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters}
      (R : Surgery.Topology.GeometricCutoffRecord H i p), (∀ b, (R.static b).hasCanonicalWindow) →
      p.modelAccuracy ≤ εcap → Rcap ≤ p.modelRadius → mcap ≤ p.modelOrder →
      ∀ C1out C2out : ℝ, Cs ≤ C1out → Cs ≤ C2out →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ε C1out C2out
          ((R.static b).inclusion ((R.static b).witness.cap x)), W.capTubeHasNeckChart ε := by
  obtain ⟨Cs, Rcap, mcap, εcap, hCs, hεcap, hev⟩ :=
    EventData.MetricCutCapEvent.PresentedStaticCap.exists_capWitness_of_standardClose.{u} hε hε'
  exact ⟨Cs, Rcap, mcap, εcap, hCs, hεcap,
    fun R hcan hacc hrad hord C1out C2out h1 h2 b x =>
      hev (R.static b) (hcan b) hacc hrad hord C1out C2out h1 h2 x⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.stage_class_left_bad_canonical {ηout : ℝ} (hη : 0 < ηout) (hη' : ηout < 1 / 11) :
    ∃ (Cs Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 1 ≤ Cs ∧ 0 < εcap ∧
    ∀ {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters}
      (R : Surgery.Topology.GeometricCutoffRecord H i p), (∀ b, (R.static b).hasCanonicalWindow) →
      p.modelAccuracy ≤ εcap → Rcap ≤ p.modelRadius → mcap ≤ p.modelOrder →
      ∀ {ηfine C1 C2 m C1out C2out : ℝ} {k : ℕ} {Ctime : ℝ≥0},
      Cs ≤ C1out → Cs ≤ C2out → 2 * C1 ≤ C1out → 1000 * C2 ≤ C2out →
      ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2) →
      ∀ {y : (H.stageAt (H.stageTime i.succ)).Carrier},
      (∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier), HEq y q →
        (H.event i).RegularCrossing p' q →
        Nonempty ((H.event i).BufferedFootprintData p' q ηout C1 C2 m k)) →
      ¬ H.HasSpatialCanonicalTimeControl ηout C1out C2out Ctime (H.stageTime i.succ) y →
      LeftBadAt (fun v : Icc (0 : ℝ) H.horizon => (v : ℝ))
        (fun v z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v)
          ηfine C1 C2 z, W.capTubeHasNeckChart ηfine ∧ W.HasMargins m) (H.time i.succ) := by
  obtain ⟨Cs, Rcap, mcap, εcap, hCs, hεcap, hcapW⟩ := Surgery.Topology.GeometricCutoffRecord.hcapW_of_standardClose.{u} hη hη'
  exact ⟨Cs, Rcap, mcap, εcap, hCs, hεcap,
    fun R hcan hacc hrad hord _ _ _ _ _ _ _ _ hC1 hC2 h1 h2 hle _ hfoot hsel =>
      R.exists_left_witness_with_margins_bad_of_not_time_control h1 h2 hle
        (hcapW R hcan hacc hrad hord _ _ hC1 hC2) hfoot hsel⟩

end GeometricCutoffRecord

theorem eventually_params_of_lateWire {p : ℕ → Surgery.Topology.CutoffParameters} {Rcap εcap : ℝ}
    {mcap : ℕ} (hεcap : 0 < εcap)
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder) :
    ∀ᶠ n in atTop, (p n).modelAccuracy ≤ εcap ∧ Rcap ≤ (p n).modelRadius ∧
      mcap ≤ (p n).modelOrder := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / εcap)
  have hN0' : 1 < (N0 : ℝ) * εcap := (div_lt_iff₀ hεcap).mp hN0
  filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop mcap,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop Rcap] with n hn hm hR
  have hn' : (N0 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(hacc n).trans ?_, hR.trans (by linarith [hrad n]), hm.trans (by have := hord n; omega)⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem eventually_hcapW_of_lateWire {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ {Kh : ℕ → EventData.ObservedHistory.{u}} {p : ℕ → Surgery.Topology.CutoffParameters}
      {T₀ : ℕ → ℝ} (recordsK : ∀ n (i : Fin (Kh n).eventCount),
        T₀ n ≤ (Kh n).time i.succ → Surgery.Topology.GeometricCutoffRecord (Kh n) i (p n)),
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) →
      (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) →
      (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) →
      ∀ C1out C2out : ℝ, Cs ≤ C1out → Cs ≤ C2out →
      ∀ᶠ n in atTop, ∀ i hi (b : ((Kh n).event i).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Kh n).event i).outputMetric ε C1out C2out
          (((recordsK n i hi).static b).inclusion (((recordsK n i hi).static b).witness.cap x)),
          W.capTubeHasNeckChart ε := by
  obtain ⟨Cs, Rcap, mcap, εcap, hCs, hεcap, hcapW⟩ :=
    Surgery.Topology.GeometricCutoffRecord.hcapW_of_standardClose.{u} hε hε'
  refine ⟨Cs, hCs, fun recordsK hcan hacc hrad hord C1out C2out h1 h2 => ?_⟩
  filter_upwards [eventually_params_of_lateWire (Rcap := Rcap) (mcap := mcap) hεcap hacc
    hrad hord] with n hn
  intro i hi b x
  exact hcapW (recordsK n i hi) (hcan n i hi) hn.1 hn.2.1 hn.2.2 C1out C2out h1 h2 b x

theorem stage_class_left_bad_eventually_lateWire {ηout : ℝ} (hη : 0 < ηout)
    (hη' : ηout < 1 / 11) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ {Kh : ℕ → EventData.ObservedHistory.{u}} {p : ℕ → Surgery.Topology.CutoffParameters}
      {T₀ : ℕ → ℝ} (recordsK : ∀ n (i : Fin (Kh n).eventCount),
        T₀ n ≤ (Kh n).time i.succ → Surgery.Topology.GeometricCutoffRecord (Kh n) i (p n)),
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) →
      (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) →
      (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) →
      ∀ {i : ∀ n, Fin (Kh n).eventCount}, (∀ n, T₀ n ≤ (Kh n).time (i n).succ) →
      ∀ {ηfine C1 C2 m C1out C2out : ℝ} {k : ℕ} {Ctime : ℝ≥0},
      Cs ≤ C1out → Cs ≤ C2out → 2 * C1 ≤ C1out → 1000 * C2 ≤ C2out →
      ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2) →
      ∀ (y : ∀ n, ((Kh n).stageAt ((Kh n).stageTime (i n).succ)).Carrier),
      (∀ᶠ n in atTop, ∀ (p' : ((Kh n).stage (i n).castSucc).Carrier)
        (q : ((Kh n).stage (i n).succ).Carrier), HEq (y n) q →
        ((Kh n).event (i n)).RegularCrossing p' q →
        Nonempty (((Kh n).event (i n)).BufferedFootprintData p' q ηout C1 C2 m k)) →
      (∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl ηout C1out C2out Ctime
        ((Kh n).stageTime (i n).succ) (y n)) →
      ∀ᶠ n in atTop, LeftBadAt (fun v : Icc (0 : ℝ) (Kh n).horizon => (v : ℝ))
        (fun v z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage v) v)
          ηfine C1 C2 z, W.capTubeHasNeckChart ηfine ∧ W.HasMargins m)
        ((Kh n).time (i n).succ) := by
  obtain ⟨Cs, hCs, hev⟩ := eventually_hcapW_of_lateWire.{u} hη hη'
  refine ⟨Cs, hCs, fun recordsK hcan hacc hrad hord i hi _ _ _ _ _ _ _ _ hC1 hC2 h1 h2 hle y
    hfoot hsel => ?_⟩
  filter_upwards [hfoot, hev recordsK hcan hacc hrad hord _ _ hC1 hC2] with n hn hcapW
  exact (recordsK n (i n) (hi n)).exists_left_witness_with_margins_bad_of_not_time_control h1 h2 hle
    (hcapW (i n) (hi n)) hn (hsel n)

theorem hasCanonicalWindow_of_family {H : Surgery.Topology.RetainedCoreHistory.{u}} {p₀ p : Surgery.Topology.CutoffParameters}
    {δ₀ ρ₀ : ℝ} {records : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H.toHistory i p}
    (hrec : H.IsCanonicalCutoffRecordFamily p₀ δ₀ ρ₀ records) (i : Fin H.eventCount) :
    ∀ b, ((records i).static b).hasCanonicalWindow :=
  hrec.2.2.2.2.2.1 i

end DifferentialGeometry.RicciFlow.LongTime

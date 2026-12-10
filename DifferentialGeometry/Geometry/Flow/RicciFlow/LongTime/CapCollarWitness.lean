module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_collarWitness_of_standardClose {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (Cs Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 1 ≤ Cs ∧ 0 < εcap ∧
    DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Rcap ∧
    ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
      {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m →
      ∀ C1 C2 : ℝ, Cs ≤ C1 → Cs ≤ C2 →
      ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric ε C1 C2 (S.window x),
        W.capTubeHasNeckChart ε := by
  obtain ⟨ε₀', c₀, B, hε₀', hc₀, hB, hjet⟩ :=
    Surgery.Topology.exists_presentedStaticCap_window_curvature_bounds.{u}
  obtain ⟨S₀⟩ := standard_solution_nonempty
  obtain ⟨eta, heta, hlower⟩ :=
    exists_uniform_standard_metric_scalar_lower_comparison 0 le_rfl zero_lt_one
  obtain ⟨Cw, hCw, hM4⟩ := exists_window_cap_spatialCanonicalWitness_of_standard_close
    (r := DifferentialGeometry.Geometry.Neck.transitionEnd + 11) (Θ := 0) hε hε' zero_lt_one
  obtain ⟨Λ, hΛ, hplace⟩ := StandardSolution.exists_window_ball_placement (Θ := 0) zero_lt_one
  set L := 4 * Cw + 1 with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hΛL : 0 ≤ Λ * (L + 1) := by positivity
  obtain ⟨Dw, N, e, hrD, he, hwin⟩ := hM4 (Λ * (L + 1))
  set Cg : ℝ := (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt B / (c₀ * Real.sqrt c₀)
    with hCgdef
  have hTE : 0 < DifferentialGeometry.Geometry.Neck.transitionEnd := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  refine ⟨max Cw Cg, Dw + 1, max N 4, min (min e eta) ε₀', hCw.trans (le_max_left _ _),
    lt_min (lt_min he heta) hε₀', by linarith, ?_⟩
  intro P Q a s E fixed D ε₀ m b S hS hacc hrad hord C1 C2 hC1 hC2 x hx
  have hεe : ε₀ ≤ e := hacc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεeta : ε₀ ≤ eta := hacc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεjet : ε₀ ≤ ε₀' := hacc.trans (min_le_right _ _)
  have hNm : N ≤ m := (le_max_left _ _).trans hord
  have h4m : 4 ≤ m := (le_max_right _ _).trans hord
  have hDw0 : 0 < Dw := by linarith
  have hDwD : Dw ≤ D := by linarith
  have hsub : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw ≤ DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D :=
    fun _ hx => hx.trans_le (add_le_add hDwD (le_refl 1))
  set S' := S.restrictCanonicalWindow hS hDw0 hDwD (le_refl m) (le_refl ε₀) with hS'def
  let z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw := ⟨x.val, show ‖x.val‖ < Dw + 1 by linarith⟩
  have hz : ‖z.val‖ < DifferentialGeometry.Geometry.Neck.transitionEnd + 11 := by
    change ‖x.val‖ < _
    linarith
  have hzS : S'.window z = S.window x := by
    rw [hS'def, restrictCanonicalWindow_window]
  have hq : 0 < S'.neck.scale := S'.neck.scale_pos
  have hclose : ∀ i ≤ m, ∀ v : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw,
      metricDerivNorm i S'.witness.windowMetric
        ((S₀.val.metric 0).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dw)) v < ε₀ := by
    intro i hi v
    have hv : ‖v.val‖ < Dw + 1 := v.2
    have h := DerivativeNorm.Flat.metricDerivNorm_flat hsub S.witness.windowMetric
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
    have h1 : CurvatureOperator.Derivatives.curvDerivNormSq 1 E.outputMetric (S'.window z) ≤ S'.neck.scale ^ 3 * B :=
      (hjout 1 (by norm_num)).trans_eq (by ring)
    have hR0 : 0 ≤ metricScalarAt E.outputMetric (S'.window z) :=
      le_trans (by positivity) hRout
    have hCgC2 : Cg ≤ C2 := (le_max_right _ _).trans hC2
    refine (LongTime.abs_mfderiv_metricScalarAt_le_of_scaled_jet E.outputMetric hq hc₀ _ h1 hRout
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



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology

def capCollarCs (η : ℝ) : ℝ :=
  if h : 0 < η ∧ η < 1 / 11 then
    Classical.choose
      (EventData.MetricCutCapEvent.PresentedStaticCap.exists_collarWitness_of_standardClose.{u}
        h.1 h.2)
  else 1

theorem capCollarCs_spec {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 1 ≤ capCollarCs.{u} ε ∧ 0 < εcap ∧
    DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Rcap ∧
    ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
      {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m →
      ∀ C1 C2 : ℝ, capCollarCs.{u} ε ≤ C1 → capCollarCs.{u} ε ≤ C2 →
      ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric ε C1 C2 (S.window x),
        W.capTubeHasNeckChart ε := by
  unfold capCollarCs
  rw [dite_eq_left ⟨hε, hε'⟩]
  exact Classical.choose_spec
    (EventData.MetricCutCapEvent.PresentedStaticCap.exists_collarWitness_of_standardClose.{u} hε hε')

theorem capCollar_of_record {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 1 ≤ capCollarCs.{u} ε ∧ 0 < εcap ∧
    DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Rcap ∧
    ∀ {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
      (R : GeometricCutoffRecord H i p), (∀ b, (R.static b).hasCanonicalWindow) →
      p.modelAccuracy ≤ εcap → Rcap ≤ p.modelRadius → mcap ≤ p.modelOrder →
      ∀ C1 C2 : ℝ, capCollarCs.{u} ε ≤ C1 → capCollarCs.{u} ε ≤ C2 →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
        ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 ((R.static b).window x),
          W.capTubeHasNeckChart ε := by
  obtain ⟨Rcap, mcap, εcap, hCs, hεcap, hR, hev⟩ := capCollarCs_spec.{u} hε hε'
  exact ⟨Rcap, mcap, εcap, hCs, hεcap, hR,
    fun R hcan hacc hrad hord C1 C2 h1 h2 b x hx =>
      hev (R.static b) (hcan b) hacc hrad hord C1 C2 h1 h2 x hx⟩

end DifferentialGeometry.RicciFlow.LongTime

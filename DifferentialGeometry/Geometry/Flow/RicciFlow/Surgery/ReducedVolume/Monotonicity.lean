module

public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaInequality
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.InjectiveAreaInequality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Truncation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.HistoryExponential
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Measurability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.Monotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Analysis.Estimates.ENNReal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.WindowSolutionMap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.ParabolicBallRange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.VolumeDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.MinimizingDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBallForwardFlow
public import DifferentialGeometry.Geometry.Measure.LocalIsometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.DensityBound
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeGrowth
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section CoreEstimateSource


set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

variable {H : ObservedHistory.{u}}

private theorem regularizedDensity_historyLExp_le_of_scalar_lower
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {T B v C : ℝ}
    {p : (H.stage last).Carrier} (hv : 0 < v)
    (hfloor : ∀ j, ∀ τ ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j τ) x)
    (Z : H.historyLExpDomain hle T v p) (hZ : Z.1 ∈ H.historyMinDomain hle T B v p)
    (hC : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
        -C ≤ metricScalarAt (H.stageMetric j.val (T - s ^ 2))
          (H.historyLCurve hle T v p Z j s)) :
    H.regularizedDensity first last hle T B v p (H.historyLExp hle T v p Z) ≤
      ENNReal.ofReal (Real.exp (C * v ^ 2 / 3 - (3 / 2 : ℝ) * Real.log (v ^ 2) -
        (3 / 2 : ℝ) * Real.log (4 * Real.pi))) := by
  obtain ⟨α, hgeo, hinit, hac, -, hmin, -⟩ := hZ
  have hq : H.historyLExp hle T v p Z = α ⟨first, le_rfl, hle⟩ v := historyLExp_eq hv Z hgeo hinit
  have heq := eqOn_historyLCurve hv Z hgeo hinit
  have hT : T ∈ H.stageDomain last := by
    obtain ⟨lo, hlo, W, x, Zx, ha, -⟩ := hinit
    simpa [ha] using W.upper
  have hupper : T - 0 ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    rw [sq, mul_zero, sub_zero]
    exact ⟨H.time_le_of_mem_stageDomain hT, H.le_stageEndTime_of_mem_stageDomain hT⟩
  have hpiece : ∀ j : H.StageInterval first last,
      ((-(2 * C / 3) * (H.regularizedStageEnd T v j.val ^ 3 -
          H.regularizedStageStart T 0 j.val ^ 3) : ℝ) : WithTop ℝ) ≤
        H.stageRegularizedExtendedAction j.val T B (α j)
          (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) := by
    intro j
    have hbnd := H.regularizedStage_bounds le_rfl hv.le hupper hgeo.1 j
    have hBae : ∀ᵐ s ∂volume.restrict
        (Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)),
        -B ≤ metricScalarAt (H.stageMetric j.val (T - s ^ 2)) (α j s) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
        hfloor j.val _ (H.mapsTo_regularizedStage_Ioo T 0 v j.val hs) _
    have hCae : ∀ᵐ s ∂volume.restrict
        (Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)),
        -C ≤ metricScalarAt (H.stageMetric j.val (T - s ^ 2)) (α j s) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
        rw [← heq j (Ioo_subset_Icc_self hs)]
        exact hC j s hs
    rw [H.stageRegularizedExtendedAction_congr_scalar_lower_bound_of_absolutelyContinuousOnInterval
      j.val T B C 0 v (α j) (hac j) hBae hCae]
    have hint : ∫ s in Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
        -2 * C * s ^ 2 = -(2 * C / 3) * (H.regularizedStageEnd T v j.val ^ 3 -
          H.regularizedStageStart T 0 j.val ^ 3) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbnd.2.1,
        intervalIntegral.integral_const_mul, integral_pow]
      ring
    rw [← hint]
    exact DifferentialGeometry.Analysis.integral_lower_bound_le_lowerBoundedIntegral _ _ _
  have hsum : ((-(2 * C / 3) * v ^ 3 : ℝ) : WithTop ℝ) ≤
      H.regularizedExtendedAction first last T B 0 v α := by
    have hs := H.sum_regularizedStage_sub (fun x : ℝ => -(2 * C / 3) * x ^ 3) hle le_rfl hv.le
      hupper hgeo.1
    have hv3 : -(2 * C / 3) * v ^ 3 = ∑ j : H.StageInterval first last,
        -(2 * C / 3) * (H.regularizedStageEnd T v j.val ^ 3 -
          H.regularizedStageStart T 0 j.val ^ 3) := by
      rw [show -(2 * C / 3) * v ^ 3 = -(2 * C / 3) * v ^ 3 - -(2 * C / 3) * 0 ^ 3 by ring,
        ← hs]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hv3, WithTop.coe_sum]
    exact Finset.sum_le_sum fun j _ => hpiece j
  unfold regularizedDensity
  exact DifferentialGeometry.Analysis.Estimates.iSup₂_exp_neg_div_two_mul_le_exp_of_lower_bound
    (fun A : ℝ => A) hv (fun A hA => by
      have hcost : H.regularizedCost first last hle T B 0 v p (H.historyLExp hle T v p Z) ≤ A :=
        H.regularizedCost_le_of_competitor first last hle T B 0 v p _ hA
      rw [hq, ← hmin] at hcost
      exact WithTop.coe_le_coe.mp (hsum.trans hcost))

private theorem exists_mem_historyLExpDomain_eqOn_of_commonFlow
    {first last : Fin (H.eventCount + 1)} (hle : first ≤ last) {T v : ℝ} (hv : 0 < v)
    {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X]
    [T2Space X] [SigmaCompactSpace X] {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hl : first ≤ i.castSucc) (hh : i.succ ≤ last) (z : X),
      (H.event i).RegularCrossing (f ⟨i.castSucc, hl, i.castSucc_lt_succ.le.trans hh⟩ z)
        (f ⟨i.succ, hl.trans i.castSucc_lt_succ.le, hh⟩ z))
    (hupper : T ∈ H.stageDomain last) (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (hreg : ∀ s ∈ Icc 0 v, T - s ^ 2 ∈ D.regular)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
        S.metric (T - s ^ 2) = localPullMetric (H.stageMetric j.val (T - s ^ 2)) (f j) (hf j))
    {p : (H.stage last).Carrier} {x : X} (hx : f ⟨last, hle, le_rfl⟩ x = p)
    {Zx : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x} {Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p}
    (hZ : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (f ⟨last, hle, le_rfl⟩) x Zx = Z)
    (hdom : v ∈ lRegularizedDomain S D T x Zx) :
    ∃ hZd : Z ∈ H.historyLExpDomain hle T v p, ∀ j : H.StageInterval first last,
      EqOn (H.historyLCurve hle T v p ⟨Z, hZd⟩ j) (f j ∘ lRegularizedCurve S D T x Zx)
        (Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) := by
  let W : H.LWindow first last T :=
    { X := X, a := 0, b := v, nonneg := le_rfl, lt := hv, le := hle
      upper := by simpa using hupper
      lower := hlower, D := D, S := S, solution := hS, regular := hreg, f := f
      localDiffeomorph := hf, injective := hinj, crossing := hcross, metric := hmetric }
  have hgeoS := isLRegularizedGeodesicOn_lRegularizedCurve S hS T x Zx
  have hsub : Icc 0 v ⊆ lRegularizedDomain S D T x Zx := fun s hs =>
    lRegularizedDomain_segment S T x Zx hdom hs.1 hs.2
  have hβ : H.IsHistoryLGeodesicOn hle T v (fun j => f j ∘ lRegularizedCurve S D T x Zx) := by
    refine ⟨hlower, fun i hl hh => hcross i hl hh _, fun s hs => ⟨first, last, le_rfl, le_rfl, W,
      hs, le_rfl, lRegularizedCurve S D T x Zx, fun r hr => hgeoS r (hsub ⟨hr.1.le, hr.2.le⟩),
      fun j r _ => rfl⟩, ?_⟩
    have hd := (hgeoS v (hsub ⟨hv.le, le_rfl⟩)).2.1
    exact ((hf _).contMDiff.continuous.continuousAt.comp hd.continuousAt).continuousWithinAt
  have hinit : H.HasHistoryLInitialVector T (fun j => f j ∘ lRegularizedCurve S D T x Zx) p Z :=
    ⟨first, le_rfl, W, x, Zx, rfl, hx, hZ, hdom, fun _ _ _ => rfl⟩
  exact ⟨⟨_, hβ, hinit⟩, fun j => eqOn_historyLCurve hv ⟨Z, ⟨_, hβ, hinit⟩⟩ hβ hinit j⟩

private theorem exp_density_exponent_le {C v : ℝ} (hv : 0 < v) (hC : C * v ^ 2 / 3 ≤ 9) :
    Real.exp (C * v ^ 2 / 3 - (3 / 2 : ℝ) * Real.log (v ^ 2) -
        (3 / 2 : ℝ) * Real.log (4 * Real.pi)) ≤
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp 9 / v ^ 3 := by
  have h4 : 0 < 4 * Real.pi := by positivity
  have hv3 : v ^ 3 = Real.exp (3 * Real.log v) := by
    rw [show (3 : ℝ) * Real.log v = Real.log (v ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hv 3)]
  rw [Real.rpow_def_of_pos h4, hv3, ← Real.exp_add, ← Real.exp_sub, Real.log_pow]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [hC]

theorem exists_lintegral_image_historyMinDomain_core_le (R : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
      (p : (H.stageAt t).Carrier) (r B : ℝ), H.isParabolicallyRmControlledBall t p r →
      (t : ℝ) < H.stageEndTime (H.activeStage t) →
      (∀ j, ∀ τ ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
        -B ≤ metricScalarAt (H.stageMetric j τ) x) →
      ∀ (hle : H.activeStage (projIcc 0 H.horizon H.horizon_nonneg (t - (σ * r) ^ 2)) ≤
        H.activeStage t),
      ∫⁻ q in H.historyLExp hle t (σ * r) p '' (Subtype.val ⁻¹'
          (H.historyMinDomain hle t B (σ * r) p ∩
            {Z | Real.sqrt ((H.stageMetric (H.activeStage t) t).inner p Z Z) ≤ R})),
          H.regularizedDensity _ _ hle t B (σ * r) p q
          ∂riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (H.stage (H.activeStage (projIcc 0 H.horizon H.horizon_nonneg
              (t - (σ * r) ^ 2)))).Carrier (H.stageMetric _ (t - (σ * r) ^ 2)) ≤
        ENNReal.ofReal ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp 36 / (σ * r) ^ 3) *
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
            (H.stageMetric (H.activeStage t) t)
            (riemannianBallOf (H.stageMetric (H.activeStage t) t) p r) := by
  obtain ⟨σ₀, hσ₀, hσ₀1, hG6⟩ :=
    exists_pos_lRegularizedCurve_mem_ball_of_parabolic_rm_bound.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) R
  refine ⟨σ₀ / 2, by positivity, by linarith only [hσ₀1], ?_⟩
  intro H t p r B hball ht hfloor
  have hr : 0 < r := hball.1
  set v : ℝ := σ₀ / 2 * r with hvdef
  set first := H.activeStage (projIcc 0 H.horizon H.horizon_nonneg (t - v ^ 2))
  set last := H.activeStage t
  intro hle
  have hv : 0 < v := by positivity
  have hvr : v ≤ r / 2 := by
    rw [hvdef]
    linarith only [mul_le_mul_of_nonneg_right hσ₀1 hr.le]
  have hv2 : v ^ 2 < r ^ 2 := by nlinarith only [hv, hr, hvr]
  obtain ⟨a, hat, ha, t₁, htt₁, U, hU, f, hf, hinj, hcross, hfx, S, hS, hSmetric, hRm, hSt, pU,
    K, hpU, hKimg, hK, -, -⟩ :=
    H.exists_common_flow_past_time_of_parabolicallyRmControlledBall t p r hball ht
  subst hpU
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have ha0 : (0 : ℝ) ≤ t - r ^ 2 := ha ▸ a.2.1
  have hproj : ((projIcc 0 H.horizon H.horizon_nonneg (t - v ^ 2) : Icc (0 : ℝ) H.horizon) : ℝ) =
      t - v ^ 2 := by
    rw [projIcc_of_mem _ ⟨by linarith only [ha0, hv2],
      by linarith only [t.2.2, sq_nonneg v]⟩]
  have hlower : (t : ℝ) - v ^ 2 ∈ H.stageDomain first := by
    have h := H.activeStage_mem (projIcc 0 H.horizon H.horizon_nonneg (t - v ^ 2))
    rwa [hproj] at h
  have hupper : (t : ℝ) ∈ H.stageDomain last := H.activeStage_mem t
  have hupper0 : (t : ℝ) - 0 ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    rw [sq, mul_zero, sub_zero]
    exact ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  have haf : H.activeStage a ≤ first :=
    H.activeStage_mono (show (a : ℝ) ≤ _ by rw [hproj, ha]; linarith only [hv2])
  let f' : (j : H.StageInterval first last) → U → (H.stage j.val).Carrier :=
    fun j => f ⟨j.val, haf.trans j.2.1, j.2.2⟩
  have hf' : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f' j) := fun j => hf _
  have hinj' : ∀ j, Function.Injective (f' j) := fun j => hinj _
  have hcross' : ∀ (i : Fin H.eventCount) (hl : first ≤ i.castSucc) (hh : i.succ ≤ last) (z : U),
      (H.event i).RegularCrossing (f' ⟨i.castSucc, hl, i.castSucc_lt_succ.le.trans hh⟩ z)
        (f' ⟨i.succ, hl.trans i.castSucc_lt_succ.le, hh⟩ z) :=
    fun i hl hh z => hcross i (haf.trans hl) hh z
  have hreg : ∀ s ∈ Icc 0 v, (t : ℝ) - s ^ 2 ∈
      (Analysis.TimeInterval.RealTimeInterval.closed a.val t₁ ((show (a : ℝ) ≤ t from hat).trans htt₁.le)).regular :=
    fun s hs => show (t : ℝ) - s ^ 2 ∈ Ioo (a : ℝ) t₁ from
      ⟨by rw [ha]; linarith only [hv2, pow_le_pow_left₀ hs.1 hs.2 2],
        by linarith only [htt₁, sq_nonneg s]⟩
  have hsbound : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart t 0 j.val) (H.regularizedStageEnd t v j.val),
        0 < s ∧ s < v := fun j s hs => by
    have hb := H.regularizedStage_bounds le_rfl hv.le hupper0 hlower j
    exact ⟨hb.1.trans_lt hs.1, hs.2.trans_le hb.2.2⟩
  have hmetric' : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart t 0 j.val) (H.regularizedStageEnd t v j.val),
        S.metric (t - s ^ 2) =
          localPullMetric (H.stageMetric j.val (t - s ^ 2)) (f' j) (hf' j) := fun j s hs => by
    obtain ⟨hs0, hsv⟩ := hsbound j s hs
    exact hSmetric ⟨j.val, haf.trans j.2.1, j.2.2⟩ (t - s ^ 2)
      ⟨by rw [ha]; linarith only [hv2, pow_le_pow_left₀ hs0.le hsv.le 2],
        by linarith only [htt₁, sq_nonneg s]⟩
      (H.mapsTo_regularizedStage_Ioo t 0 v j.val hs)
  have hfv : f' ⟨last, hle, le_rfl⟩ = Subtype.val := funext hfx
  have hZ : ∀ Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel pU,
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (f' ⟨last, hle, le_rfl⟩) pU Z = Z := fun Z => by
    rw [hfv]
    exact mfderiv_subtype_val_apply (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) U pU Z
  have hregG6 : Ioo ((t : ℝ) - (r / 2) ^ 2) (t : ℝ) ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed a.val t₁ ((show (a : ℝ) ≤ t from hat).trans htt₁.le)).regular :=
    fun s hs => show s ∈ Ioo (a : ℝ) t₁ from
      ⟨by rw [ha]; nlinarith only [pow_pos hr 2, hs.1], hs.2.trans htt₁⟩
  have htreg : (t : ℝ) ∈
      (Analysis.TimeInterval.RealTimeInterval.closed a.val t₁ ((show (a : ℝ) ≤ t from hat).trans htt₁.le)).regular :=
    show (t : ℝ) ∈ Ioo (a : ℝ) t₁ from ⟨by rw [ha]; linarith only [pow_pos hr 2], htt₁⟩
  have hcpt : IsCompact {y : U | riemannianEDistOf (S.metric t) pU y ≤
      ENNReal.ofReal (r / 2 / 2)} := by
    refine hK.of_isClosed_subset
      (isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ pU) continuous_const) ?_
    intro y hy
    have hd : riemannianEDistOf (H.stageMetric last t) (pU : (H.stageAt t).Carrier) y ≤
        ENNReal.ofReal (r / 2) := by
      calc _ ≤ riemannianEDistOf ((H.stageMetric last t).restrictOpen U) pU y :=
            riemannianEDistOf_le_restrictOpen _ U pU y
        _ = riemannianEDistOf (S.metric t) pU y := by rw [hSt]
        _ ≤ ENNReal.ofReal (r / 2 / 2) := hy
        _ ≤ ENNReal.ofReal (r / 2) := ENNReal.ofReal_le_ofReal (by linarith only [hr])
    have hmem : (y : (H.stageAt t).Carrier) ∈ Subtype.val '' K := by
      rw [hKimg]
      exact hd
    obtain ⟨k, hk, hky⟩ := hmem
    exact (Subtype.ext hky : k = y) ▸ hk
  have hRmG6 : ∀ τ ∈ Icc ((t : ℝ) - (r / 2) ^ 2) (t : ℝ), ∀ y : U,
      riemannianEDistOf (S.metric t) pU y < ENNReal.ofReal (r / 2) →
        (r / 2) ^ 4 * Noncollapsing.FlowMetricBall.rmNormSq S τ y ≤ 1 := by
    intro τ hτ y _
    have h := hRm τ ⟨by rw [ha]; nlinarith only [pow_pos hr 2, hτ.1], hτ.2⟩ y
    have hn := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (S.metric τ) y 4 (S.rm04 τ y)
    unfold Noncollapsing.FlowMetricBall.rmNormSq
    have he : (r / 2) ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric τ) y 4 (S.rm04 τ y) =
        (r ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric τ) y 4 (S.rm04 τ y)) / 16 := by
      ring
    rw [he]
    linarith only [h, mul_nonneg (pow_nonneg hr.le 4) hn]
  have hfin : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  set C : ℝ := (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 / r ^ 2 with hCdef
  have hCv : C * v ^ 2 / 3 ≤ 9 := by
    have : C * v ^ 2 ≤ 9 := by
      rw [hCdef, hfin, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hv2]
    linarith only [this]
  set c : ℝ≥0∞ := ENNReal.ofReal ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp 9 / v ^ 3) with hc
  have hpt : ∀ q ∈ H.historyLExp hle t v (pU : (H.stageAt t).Carrier) '' (Subtype.val ⁻¹'
      (H.historyMinDomain hle t B v (pU : (H.stageAt t).Carrier) ∩
        {Z | Real.sqrt ((H.stageMetric last t).inner (pU : (H.stageAt t).Carrier) Z Z) ≤ R})),
      H.regularizedDensity _ _ hle t B v (pU : (H.stageAt t).Carrier) q ≤ c ∧
        q ∈ f' ⟨first, le_rfl, hle⟩ '' univ := by
    rintro _ ⟨⟨Z, hZd0⟩, ⟨hZm, hZR⟩, rfl⟩
    have hZR' : (S.metric t).inner pU Z Z ≤ R ^ 2 := by
      rw [hSt]
      have h0 := metric_inner_self_nonneg (H.stageMetric last t) (pU : (H.stageAt t).Carrier) Z
      calc ((H.stageMetric last t).restrictOpen U).inner pU Z Z
          = (H.stageMetric last t).inner (pU : (H.stageAt t).Carrier) Z Z := rfl
        _ = Real.sqrt ((H.stageMetric last t).inner (pU : (H.stageAt t).Carrier) Z Z) ^ 2 :=
            (Real.sq_sqrt h0).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hZR 2
    have hdom : v ∈ lRegularizedDomain S
        (Analysis.TimeInterval.RealTimeInterval.closed a.val t₁ ((show (a : ℝ) ≤ t from hat).trans htt₁.le)) t pU Z := by
      have h := (hG6 S hS t (r / 2) pU (by positivity) hregG6 htreg hcpt hRmG6 Z hZR').1
      rwa [show σ₀ * (r / 2) = v by rw [hvdef]; ring] at h
    obtain ⟨hZd, heqOn⟩ := exists_mem_historyLExpDomain_eqOn_of_commonFlow hle hv S hS f' hf'
      hinj' hcross' hupper hlower hreg hmetric' (hfx pU) (hZ Z) hdom
    have hEnd : H.regularizedStageEnd t v first = v :=
      H.regularizedStageEnd_eq_of_mem_stageDomain hv.le hlower
    have hb := H.regularizedStage_bounds le_rfl hv.le hupper0 hlower ⟨first, le_rfl, hle⟩
    have himg := heqOn ⟨first, le_rfl, hle⟩ ⟨hb.2.1.trans_eq hEnd, hEnd.ge⟩
    refine ⟨?_, ⟨lRegularizedCurve S (Analysis.TimeInterval.RealTimeInterval.closed a.val t₁ ((show (a : ℝ) ≤ t from hat).trans htt₁.le)) t pU Z v, mem_univ _, ?_⟩⟩
    · refine (regularizedDensity_historyLExp_le_of_scalar_lower hv hfloor ⟨Z, hZd0⟩ hZm
        (C := C) fun j s hs => ?_).trans ?_
      · obtain ⟨hs0, hsv⟩ := hsbound j s hs
        have hj := heqOn j (Ioo_subset_Icc_self hs)
        rw [hj, Function.comp_apply,
          ← metricScalarAt_localPull (H.stageMetric j.val (t - s ^ 2)) (f' j) (hf' j),
          ← hmetric' j s hs]
        have hbound := scalar_abs_le_div_sq_of_rm_bound (S.metric (t - s ^ 2))
          (lRegularizedCurve S (Analysis.TimeInterval.RealTimeInterval.closed a.val t₁ ((show (a : ℝ) ≤ t from hat).trans htt₁.le)) t pU Z s) hr.ne'
          (hRm (t - s ^ 2)
            ⟨by rw [ha]; linarith only [hv2, pow_le_pow_left₀ hs0.le hsv.le 2],
              by linarith only [sq_nonneg s]⟩ _)
        exact (abs_le.mp hbound).1
      · exact ENNReal.ofReal_le_ofReal (exp_density_exponent_le hv hCv)
    · exact himg.symm
  have hslab : Icc ((t : ℝ) - r ^ 2) (t : ℝ) ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed a.val t₁ ((show (a : ℝ) ≤ t from hat).trans htt₁.le)).carrier :=
    fun s hs => show s ∈ Icc (a : ℝ) t₁ from ⟨by rw [ha]; exact hs.1, hs.2.trans htt₁.le⟩
  have hreg8 : Ioo ((t : ℝ) - r ^ 2) (t : ℝ) ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed a.val t₁ ((show (a : ℝ) ≤ t from hat).trans htt₁.le)).regular :=
    fun s hs => show s ∈ Ioo (a : ℝ) t₁ from ⟨by rw [ha]; exact hs.1, hs.2.trans htt₁⟩
  have hvol8 := Noncollapsing.riemannianVolumeMeasure_le_exp_cube_mul_of_parabolic_rmNormSq_le hS hr hslab
    hreg8 MeasurableSet.univ (fun u hu y _ => hRm u ⟨by rw [ha]; exact hu.1, hu.2⟩ y)
    (subset_refl univ) (s := (t : ℝ) - v ^ 2)
    ⟨by linarith only [hv2], by linarith only [sq_nonneg v]⟩
    ⟨by linarith only [sq_nonneg r], le_rfl⟩
  have hmet : ∀ (x : U) (w₁ w₂ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      (S.metric ((t : ℝ) - v ^ 2)).inner x w₁ w₂ =
        (H.stageMetric first ((t : ℝ) - v ^ 2)).inner (f' ⟨first, le_rfl, hle⟩ x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (f' ⟨first, le_rfl, hle⟩) x w₁)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (f' ⟨first, le_rfl, hle⟩) x w₂) := by
    intro x w₁ w₂
    rw [hSmetric ⟨first, haf, hle⟩ ((t : ℝ) - v ^ 2)
      ⟨by rw [ha]; linarith only [hv2], by linarith only [htt₁, sq_nonneg v]⟩ hlower,
      localPullMetric_inner]
  have hiso := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (S.metric ((t : ℝ) - v ^ 2)) (H.stageMetric first ((t : ℝ) - v ^ 2))
    (f' ⟨first, le_rfl, hle⟩) (hf' _) (hinj' _) hmet MeasurableSet.univ
  have hball : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel U (S.metric t) univ =
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier (H.stageMetric last t)
        (riemannianBallOf (H.stageMetric last t) (pU : (H.stageAt t).Carrier) r) := by
    have h : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel U ((H.stageMetric last t).restrictOpen U)
        (Subtype.val ⁻¹' (U : Set (H.stageAt t).Carrier)) =
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier (H.stageMetric last t) U :=
      Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset _ U
        U.isOpen.measurableSet subset_rfl
    rw [Subtype.coe_preimage_self] at h
    rw [hSt, h, hU]
  calc _ ≤ c * riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage first).Carrier
          (H.stageMetric first ((t : ℝ) - v ^ 2))
          (H.historyLExp hle t v (pU : (H.stageAt t).Carrier) '' (Subtype.val ⁻¹'
            (H.historyMinDomain hle t B v (pU : (H.stageAt t).Carrier) ∩
              {Z | Real.sqrt ((H.stageMetric last t).inner (pU : (H.stageAt t).Carrier) Z Z) ≤
                R}))) :=
        Analysis.Integration.Measure.setLIntegral_le_mul_measure_of_forall_le _ fun q hq => (hpt q hq).1
    _ ≤ c * riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage first).Carrier
          (H.stageMetric first ((t : ℝ) - v ^ 2)) (f' ⟨first, le_rfl, hle⟩ '' univ) :=
        mul_le_mul' le_rfl (measure_mono fun q hq => (hpt q hq).2)
    _ = c * riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel U (S.metric ((t : ℝ) - v ^ 2)) univ := by
        rw [hiso]
    _ ≤ c * (ENNReal.ofReal (Real.exp ((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 3)) *
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel U (S.metric t) univ) :=
        mul_le_mul' le_rfl hvol8
    _ = _ := by
        rw [hball, ← mul_assoc, hc, ← ENNReal.ofReal_mul (by positivity), hfin]
        congr 2
        rw [show Real.exp 36 = Real.exp 9 * Real.exp ((3 : ℝ) ^ 3) by
          rw [← Real.exp_add]; norm_num]
        ring

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

end CoreEstimateSource

section VolumeGrowthSource


noncomputable section

open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.ReducedVolume
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}

private local instance : MeasurableSpace P.Carrier := borel P.Carrier
private local instance : BorelSpace P.Carrier := ⟨rfl⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.antitoneOn_exp_mul_volume
    (G : P.ClosedSlab a b) (K : ℝ)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.metric t) x) :
    AntitoneOn
      (fun t : ℝ => Real.exp (-K * t) *
        (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.metric t) univ).toReal)
      (Icc a b) := by
  have hcontV := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.continuousOn_volume G.flow G.equation
  apply DifferentialGeometry.Analysis.Integration.Measure.Family.antitoneOn_exp_mul_volume_of_scalar_lower_bound
    (mu := fun t =>
      riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.metric t))
    (V := fun t =>
      (riemannianVolumeMeasure (𝓡 3) P.Carrier
        (G.flow.metric t) univ).toReal)
    (s := fun t x => metricScalarAt (G.flow.metric t) x)
    (convex_Icc a b) hcontV
  · intro t ht
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (G.flow.metric t)
  · intro t ht
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def]
  · intro t ht
    have hti : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    have hreg : t ∈ (Analysis.TimeInterval.RealTimeInterval.closed a b G.lt.le).regular :=
      ⟨hti.1, hti.2⟩
    exact G.flow.hasDerivAt_volume G.equation hreg
  · intro t ht
    have hti : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    exact hscalar t ⟨hti.1.le, hti.2.le⟩
  · intro t ht
    let : IsFiniteMeasure
        (riemannianVolumeMeasure (𝓡 3) P.Carrier
          (G.flow.metric t)) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
        (G.flow.metric t)
    exact (metricScalar_smooth (G.flow.metric t)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.exp_mul_volume_le_endpoint
    (G : P.ClosedSlab a b) (K : ℝ)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.metric t) x) :
    ∀ t ∈ Icc a b,
      Real.exp (-K * t) *
          (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.metric t) univ).toReal ≤
        Real.exp (-K * a) *
          (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.metric a) univ).toReal := by
  intro t ht
  exact G.antitoneOn_exp_mul_volume K hscalar ⟨le_rfl, G.lt.le⟩ ⟨ht.1, ht.2⟩ ht.1

end DifferentialGeometry.RicciFlow.Surgery.ReducedVolume
end

end VolumeGrowthSource

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.ReducedVolume
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature (metricScalarAt)

universe u

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

private local instance : MeasurableSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace

private local instance : BorelSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := ⟨rfl⟩

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {first last k : Fin (H.eventCount + 1)} {T B v₁ v₂ : ℝ}
  {p : (H.stage last).Carrier}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.lintegral_image_historyMinDomain_le_of_lt {hle : first ≤ last} (hkl : k ≤ last)
    (hfk : first ≤ k)
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hT : T ∈ Ico (H.time last) (H.stageEndTime last)) (hv₁ : 0 < v₁) (h12 : v₁ < v₂)
    (hk : T - v₁ ^ 2 ∈ H.stageDomain k) :
    ∫⁻ q in H.historyLExp hle T v₂ p '' (Subtype.val ⁻¹' H.historyMinDomain hle T B v₂ p),
        H.regularizedDensity first last hle T B v₂ p q
        ∂riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage first).Carrier
          (H.stageMetric first (T - v₂ ^ 2)) ≤
      ∫⁻ q in H.regularMinimizerEndpoints k last hkl T B v₁ p,
        H.regularizedDensity k last hkl T B v₁ p q
        ∂riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage k).Carrier (H.stageMetric k (T - v₁ ^ 2)) := by
  classical
  have hv₂ : 0 < v₂ := hv₁.trans h12
  set K : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := H.historyMinDomain hle T B v₂ p with hKdef
  rcases K.eq_empty_or_nonempty with hK0 | ⟨Z₀, hZ₀⟩
  · have : Subtype.val ⁻¹' H.historyMinDomain hle T B v₂ p =
        (∅ : Set (H.historyLExpDomain hle T v₂ p)) := by
      ext Z
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hZ
      exact (hK0 ▸ hZ : Z.1 ∈ (∅ : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
    rw [this, image_empty, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  have hZ₀d : Z₀ ∈ H.historyLExpDomain hle T v₂ p :=
    EventData.ObservedHistory.historyMinDomain_subset_historyLExpDomain hZ₀
  have hZ₀₁ : Z₀ ∈ H.historyLExpDomain hkl T v₁ p :=
    EventData.ObservedHistory.mem_historyLExpDomain_of_le hfk hkl hv₁ h12.le hk hZ₀d
  obtain ⟨U₂, hU₂, hKU₂, hU₂d, ⟨f₂, hf₂, hf₂eq⟩, -⟩ :=
    EventData.ObservedHistory.exists_isOpen_superset_historyMinDomain_subset_historyLExpDomain (hle := hle) (p := p)
      hv₂ hT hfloor (H.historyLExp hle T v₂ p ⟨Z₀, hZ₀d⟩)
  obtain ⟨U₁, hU₁, hKU₁, hU₁d, ⟨f₁, hf₁, hf₁eq⟩, -⟩ :=
    EventData.ObservedHistory.exists_isOpen_superset_historyMinDomain_subset_historyLExpDomain (hle := hkl) (p := p)
      hv₁ hT hfloor (H.historyLExp hkl T v₁ p ⟨Z₀, hZ₀₁⟩)
  have hKK₁ : K ⊆ H.historyMinDomain hkl T B v₁ p :=
    EventData.ObservedHistory.historyMinDomain_subset_of_le hfloor hkl hv₁ h12.le hk
  have hKm : @MeasurableSet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) K :=
    EventData.ObservedHistory.measurableSet_historyMinDomain hv₂ hT hfloor
  have himg₂ : H.historyLExp hle T v₂ p '' (Subtype.val ⁻¹' K) = f₂ '' K := by
    ext q
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact ⟨Z.1, hZ, hf₂eq Z.1 Z.2⟩
    · rintro ⟨Z, hZ, rfl⟩
      exact ⟨⟨Z, EventData.ObservedHistory.historyMinDomain_subset_historyLExpDomain hZ⟩, hZ,
        (hf₂eq Z (EventData.ObservedHistory.historyMinDomain_subset_historyLExpDomain hZ)).symm⟩
  have himg₁ : f₁ '' K ⊆ H.regularMinimizerEndpoints k last hkl T B v₁ p := by
    rintro _ ⟨Z, hZ, rfl⟩
    have hZd := hU₁d (hKU₁ (hKK₁ hZ))
    rw [hf₁eq Z hZd]
    exact (EventData.ObservedHistory.image_historyMinDomain_subset_of_le hfloor hkl hv₁ h12.le hk
      ⟨⟨Z, hZd⟩, hZ, rfl⟩).1
  have hinj : InjOn f₁ K := by
    intro Z hZ Z' hZ' hEq
    have hZd := hU₁d (hKU₁ (hKK₁ hZ))
    have hZd' := hU₁d (hKU₁ (hKK₁ hZ'))
    rw [hf₁eq Z hZd, hf₁eq Z' hZd'] at hEq
    exact congrArg Subtype.val
      (EventData.ObservedHistory.injOn_historyLExp_of_lt_of_mem_Ico hkl hfloor hT hv₁ h12 hk hZ hZ' hEq)
  have hpt : ∀ Z ∈ K,
      ENNReal.ofReal (Analysis.Integration.Measure.Parametric.paramDensity (H.stageMetric first (T - v₂ ^ 2)) f₂ Z) *
          H.regularizedDensity first last hle T B v₂ p (f₂ Z) ≤
        ENNReal.ofReal (Analysis.Integration.Measure.Parametric.paramDensity (H.stageMetric k (T - v₁ ^ 2)) f₁ Z) *
          H.regularizedDensity k last hkl T B v₁ p (f₁ Z) := by
    intro Z hZ
    have hZd₂ : Z ∈ H.historyLExpDomain hle T v₂ p := hU₂d (hKU₂ hZ)
    have hZ₁m : Z ∈ H.historyMinDomain hkl T B v₁ p := hKK₁ hZ
    have hZd₁ : Z ∈ H.historyLExpDomain hkl T v₁ p :=
      EventData.ObservedHistory.mem_historyLExpDomain_of_le hfk hkl hv₁ h12.le hk hZd₂
    have hJ₂ : Analysis.Integration.Measure.Parametric.paramDensity (H.stageMetric first (T - v₂ ^ 2)) f₂ Z =
        H.historyLJacobianDensity hle T v₂ p ⟨Z, hZd₂⟩ ⟨first, le_rfl, hle⟩ v₂ := by
      refine EventData.ObservedHistory.paramDensity_eq_historyLJacobianDensity_of_eventuallyEq (Z₀ := ⟨Z, hZd₂⟩)
        ⟨first, le_rfl, hle⟩ v₂ ?_
      filter_upwards [hU₂.mem_nhds (hKU₂ hZ)] with W hW
      rw [hf₂eq W (hU₂d hW), EventData.ObservedHistory.historyLCurveMap_of_mem _ _ (hU₂d hW)]
      rfl
    have hJ₁ : Analysis.Integration.Measure.Parametric.paramDensity (H.stageMetric k (T - v₁ ^ 2)) f₁ Z =
        H.historyLJacobianDensity hkl T v₁ p ⟨Z, hZd₁⟩ ⟨k, le_rfl, hkl⟩ v₁ := by
      refine EventData.ObservedHistory.paramDensity_eq_historyLJacobianDensity_of_eventuallyEq (Z₀ := ⟨Z, hZd₁⟩)
        ⟨k, le_rfl, hkl⟩ v₁ ?_
      filter_upwards [hU₁.mem_nhds (hKU₁ hZ₁m)] with W hW
      rw [hf₁eq W (hU₁d hW), EventData.ObservedHistory.historyLCurveMap_of_mem _ _ (hU₁d hW)]
      rfl
    have hsrc := H.historyLSourceDensity_pos (T := T) (p := p)
    have e₂ := EventData.ObservedHistory.ofReal_historyReducedJacobian_eq hfloor hv₂ (Z₀ := ⟨Z, hZd₂⟩) hZ
    have e₁ := EventData.ObservedHistory.ofReal_historyReducedJacobian_eq hfloor hv₁ (Z₀ := ⟨Z, hZd₁⟩) hZ₁m
    have hmono := EventData.ObservedHistory.historyReducedJacobian_le_of_le hfloor hfk hkl hv₁ h12.le hk
      ⟨Z, hZd₂⟩ hZ
    have key (J s : ℝ) (hs : 0 < s) (d : ℝ≥0∞) :
        ENNReal.ofReal J * d = ENNReal.ofReal s * (ENNReal.ofReal (J / s) * d) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']
    rw [hJ₂, hJ₁, hf₂eq Z hZd₂, hf₁eq Z hZd₁,
      key (H.historyLJacobianDensity hle T v₂ p ⟨Z, hZd₂⟩ ⟨first, le_rfl, hle⟩ v₂) _ hsrc,
      key (H.historyLJacobianDensity hkl T v₁ p ⟨Z, hZd₁⟩ ⟨k, le_rfl, hkl⟩ v₁) _ hsrc, ← e₂, ← e₁]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hmono)
  rw [himg₂]
  calc _ ≤ ∫⁻ Z in K, ENNReal.ofReal (Analysis.Integration.Measure.Parametric.paramDensity (H.stageMetric first (T - v₂ ^ 2)) f₂ Z) *
          H.regularizedDensity first last hle T B v₂ p (f₂ Z) ∂(Analysis.Integration.Measure.Chart.modelHaar (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :=
        Analysis.Integration.Measure.Parametric.lintegral_image_le_lintegral_paramDensity_mul _ hU₂ hKm hKU₂ hf₂ _
    _ ≤ ∫⁻ Z in K, ENNReal.ofReal (Analysis.Integration.Measure.Parametric.paramDensity (H.stageMetric k (T - v₁ ^ 2)) f₁ Z) *
          H.regularizedDensity k last hkl T B v₁ p (f₁ Z) ∂(Analysis.Integration.Measure.Chart.modelHaar (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :=
        setLIntegral_mono' hKm hpt
    _ ≤ ∫⁻ q in f₁ '' K, H.regularizedDensity k last hkl T B v₁ p q
          ∂riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage k).Carrier
            (H.stageMetric k (T - v₁ ^ 2)) :=
        Analysis.Integration.Measure.Parametric.lintegral_paramDensity_mul_le_lintegral_image _ hU₁ hKm
          (fun Z hZ => hKU₁ (hKK₁ hZ)) hf₁ hinj _
    _ ≤ _ := lintegral_mono_set himg₁

end ObservedHistory

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable (H : Surgery.Topology.RetainedCoreHistory.{u})

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.reducedVolume_le_of_lt_of_mem_Ico (k : Fin (H.eventCount + 1)) (p : (H.stage k).Carrier)
    {T v₁ v₂ : ℝ} (hT : T ∈ Ico (H.toHistory.time k) (H.toHistory.stageEndTime k))
    (hTk : T ∈ H.toHistory.stageDomain k) (hv₁ : 0 < v₁) (h12 : v₁ < v₂) (hv₂T : v₂ ^ 2 ≤ T) :
    H.reducedVolume k p T v₂ ≤ H.reducedVolume k p T v₁ := by
  obtain ⟨b, hb⟩ := H.exists_reducedVolume_eq_lintegral_image_historyMinDomain_of_mem_Ico
  obtain ⟨b', -, hfl⟩ := H.exists_stageMetric_scalar_lower_bound
  obtain ⟨b'', hb''⟩ := H.exists_reducedVolume_eq_lintegral
  set B₀ := max b (max b' b'')
  have hfloor : ∀ j, ∀ t ∈ H.toHistory.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.toHistory.stageMetric j t) x := fun j t ht x =>
    (neg_le_neg (le_max_of_le_right (le_max_left _ _))).trans (hfl j t ht x)
  have hTI := H.mem_Icc_zero_horizon_of_mem_stageDomain hTk
  have hv₂ : 0 < v₂ := hv₁.trans h12
  have hmem (v : ℝ) (hv : 0 ≤ v) (hvT : v ^ 2 ≤ T) :
      T - v ^ 2 ∈ H.toHistory.stageDomain
        (H.toHistory.activeStage (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2))) := by
    have h := H.toHistory.activeStage_mem (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2))
    have hv' : ((projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2) : ℝ)) = T - v ^ 2 := by
      rw [projIcc_of_mem _ ⟨by linarith, by linarith [hTI.2, sq_nonneg v]⟩]
    rwa [hv'] at h
  have hv₁T : v₁ ^ 2 ≤ T := (pow_le_pow_left₀ hv₁.le h12.le 2).trans hv₂T
  have hT0 : T - (0 : ℝ) ^ 2 ∈ H.toHistory.stageDomain k := by simpa using hTk
  have hle₂ := EventData.ObservedHistory.first_le_of_mem_stageDomain le_rfl hv₂.le
    (hmem v₂ hv₂.le hv₂T) hT0
  have hle₁ := EventData.ObservedHistory.first_le_of_mem_stageDomain le_rfl hv₁.le
    (hmem v₁ hv₁.le hv₁T) hT0
  have hfk := EventData.ObservedHistory.first_le_of_mem_stageDomain hv₁.le h12.le
    (hmem v₂ hv₂.le hv₂T) (hmem v₁ hv₁.le hv₁T)
  rw [hb B₀ (le_max_left _ _) k p T v₂ hle₂ hv₂ hT,
    hb'' B₀ ((le_max_right _ _).trans (le_max_right _ _)) k p T v₁ hle₁]
  exact EventData.ObservedHistory.lintegral_image_historyMinDomain_le_of_lt hle₁ hfk hfloor hT hv₁ h12
    (hmem v₁ hv₁.le hv₁T)

end RetainedCoreHistory

theorem historyReducedVolumeMonotone_holds :
    Noncollapsing.HistoryReducedVolumeMonotone.{u} := by
  intro H k p T v₁ v₂ hT hv₁ h12 hv₂T
  rcases h12.eq_or_lt with rfl | h12
  · exact le_rfl
  obtain ⟨T', hT', G, hG, hagree⟩ := H.exists_extendHorizon_gt
  have hTle : T ≤ H.horizon := (H.mem_Icc_zero_horizon_of_mem_stageDomain hT).2
  rw [← H.reducedVolume_extendHorizon hT'.le G hG hagree k p hTle,
    ← H.reducedVolume_extendHorizon hT'.le G hG hagree k p hTle]
  exact (H.extendHorizon T' hT'.le G hG).reducedVolume_le_of_lt_of_mem_Ico k p
    (H.mem_Ico_extendHorizon_of_mem_stageDomain hT' G hG hT)
    (H.stageDomain_extendHorizon hT'.le G hG k hT) hv₁ h12 hv₂T

end DifferentialGeometry.RicciFlow.Surgery.ReducedVolume

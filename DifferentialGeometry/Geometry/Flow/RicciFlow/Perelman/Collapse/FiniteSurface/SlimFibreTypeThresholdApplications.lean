module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingFactorCompactness
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimFibreTypeSequence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChartApplications
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChart
public import DifferentialGeometry.Geometry.Collapse.SlimFibreChartCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SlimFibreChartApplications
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LConsMergeNoncompact
public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric WithLp Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u w

theorem slimChart_zeroLevel_sphere_or_torus_threshold {Δ σ : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1 / 100) (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ →
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g),
        ManifoldOrientation (𝓡 3) M 3 → ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < β⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p β⁻¹, Comparison.SectionalBoundedBelowAt g y (-β ^ 2)) →
        ∀ (Y : Type w) [MetricSpace Y] (y₀ : Y)
          (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β),
        (∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ) →
        ∀ c : Collapse.SlimChart g hEnorm Δ σ α,
          ConnectedSpace {x // x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = 0} ∧
          (Nonempty ({x // x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = 0} ≃ₜ
              Metric.sphere (0 : E3) 1) ∨
            Nonempty ({x // x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = 0} ≃ₜ
              (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_or,
    not_nonempty_iff] at hcon
  have hK4 : 4 ≤ K := by omega
  choose β hβ0 hβlt M iMet iCh iMan iSig iT2 iCo iCon iRB iRM iCRB g hEnorm o p hvol hcurv hsec
    Y iY y₀ α hD c hneg using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hβ : Tendsto β atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => (hβ0 n).le)
      (Eventually.of_forall fun n => (hβlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b) :=
    fun n => DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment (g n) (hEnorm n)
  have hball : ∀ n R, riemannianBallOf (g n) (p n) R = ball (p n) R :=
    fun n R => DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm (g n) (hEnorm n) (p n) R
  have hL : Tendsto (fun n => (β n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hβ, Eventually.of_forall hβ0⟩).inv_tendsto_nhdsGT_zero
  have hη : Tendsto (fun n => β n ^ 2) atTop (𝓝 0) := by
    simpa using hβ.pow 2
  obtain ⟨φ, hφ, N, mN, cN, _hMN, G, q, j, oN, _hprop, _hconn, _hRiem, -, hbase, hexh, hconv, hdist,
      hcov, -, -, hsecG, W, mW, w, _hWp, -, e, -, hU⟩ :=
    Compactness.CheegerGromov.Finite.exists_lcons_merge_noncompact_oriented K hK4 hr hv A g hmetric p o
      (Eventually.of_forall fun n => by rw [hball]; exact hvol n)
      (fun R hR => by
        filter_upwards [hL.eventually (eventually_gt_atTop R)] with n hn k hk y hy
        rw [hball] at hy
        exact hcurv n R hR hn k hk y hy)
      hη hL (Eventually.of_forall fun n y hy => by rw [hball] at hy; exact hsec n y hy) α hβ
  let _ := mN
  let _ := cN
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  let _ := mW
  have _ : Nonempty W := ⟨w⟩
  have hpt : ∀ i, j i q = p (φ i) := fun i => (hbase i).2
  have hU' : ∀ C : Set N, IsCompact C →
      TendstoUniformlyOn (fun i x => ((α (φ i)).toFun (j i x)).fst) (fun x => (e x).fst) atTop C :=
    fun C hC => hU C hC.isBounded
  have hβφ : Tendsto (fun i => β (φ i)) atTop (𝓝 0) := hβ.comp hφ.tendsto_atTop
  have _ : CompactSpace W := DifferentialGeometry.Geometry.Metric.Approximation.compactSpace_splitting_factor_of_limit q
    (fun i => (j i : N → M (φ i))) (fun i => p (φ i)) hpt hdist (fun i => α (φ i)) hβφ
    (fun i => hD (φ i)) e hU'
  have hDW : ∀ a b : W, dist a b ≤ 10 ^ 3 * Δ := DifferentialGeometry.Geometry.Metric.Approximation.splitting_factor_dist_le_of_limit q
    (fun i => (j i : N → M (φ i))) (fun i => p (φ i)) hpt hdist (fun i => α (φ i)) hβφ
    (fun i => hD (φ i)) e hU'
  have hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M (φ i)) '' ball q b := by
    intro a b ha hab
    filter_upwards [hcov a b ha hab] with i hi
    rw [hpt i]
    exact hi
  obtain ⟨S, mS, cS, iS, -, hconnS, -, htype, hev⟩ :=
    exists_sphere_or_torus_eventually_slimChart_zeroLevel (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK4)
      (Collapse.finiteMetricReindex K hK4 G) (Collapse.finiteMetricReindex_enorm K hK4 G)
      (fun x v w => hsecG x v w) oN (fun i => g (φ i)) (fun i => hEnorm (φ i))
      (fun i => hmetric (φ i)) (by omega : 2 ≤ K) q j hexh
      (fun x L hL hLt => (hconv x L hL hLt).mono_order (by omega)) hdist hcover e hΔ hσ hσ1 hDW
      (fun i => α (φ i)) (fun i => c (φ i)) hpt hU'
  obtain ⟨i, ⟨ψ⟩⟩ := hev.exists
  have hconnZ := ψ.connectedSpace_iff.mpr hconnS
  have hni := hneg (φ i) hconnZ
  rcases htype with hs | ht
  · obtain ⟨d⟩ := hs
    exact hni.1.false (ψ.trans d.toHomeomorph)
  · obtain ⟨d⟩ := ht
    exact hni.2.false (ψ.trans d.toHomeomorph)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric WithLp Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u w

theorem exists_slimChart_connected_zeroLevel_sphere_or_torus_threshold {Δ σ : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 100)
    (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ →
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g),
        ManifoldOrientation (𝓡 3) M 3 → ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < β⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p β⁻¹, Comparison.SectionalBoundedBelowAt g y (-β ^ 2)) →
        ∀ (Y : Type w) [MetricSpace Y] (y₀ : Y)
          (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β),
        (∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ) →
        Nonempty (Collapse.SlimZeroLevelChart g hEnorm Δ σ α) ∧
          ∀ c : Collapse.SlimChart g hEnorm Δ σ α, ∃ P : Collapse.SlimZeroLevelChart g hEnorm Δ σ α, P.toSlimChart = c := by
  obtain ⟨β₁, hβ₁, hchart⟩ := Collapse.exists_slimChart.{0, 0, u, w} hΔ hσ hσ1
  obtain ⟨β₂, hβ₂, htype⟩ := slimChart_zeroLevel_sphere_or_torus_threshold.{u, w} hΔ hσ hσ1 K hK
    hr hv A
  refine ⟨min β₁ β₂, lt_min hβ₁ hβ₂, ?_⟩
  intro β hβ hβ₀ M _ _ _ _ _ _ _ _ _ _ g hEnorm o p hvol hcurv hsec Y _ y₀ α hD
  have hevery : ∀ c : Collapse.SlimChart g hEnorm Δ σ α, ∃ P : Collapse.SlimZeroLevelChart g hEnorm Δ σ α,
      P.toSlimChart = c := by
    intro c
    obtain ⟨hconn, hty⟩ := htype β hβ (hβ₀.trans_le (min_le_right _ _)) M g hEnorm o p hvol
      hcurv hsec Y y₀ α hD c
    exact ⟨{ c with zeroLevel_connected := hconn, zeroLevel_type := hty }, rfl⟩
  obtain ⟨c⟩ := hchart β hβ (hβ₀.trans_le (min_le_left _ _)) E3 E3 𝓘(ℝ, E3) M g hEnorm Y p y₀
    α hD hsec
  obtain ⟨P, -⟩ := hevery c
  exact ⟨⟨P⟩, hevery⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

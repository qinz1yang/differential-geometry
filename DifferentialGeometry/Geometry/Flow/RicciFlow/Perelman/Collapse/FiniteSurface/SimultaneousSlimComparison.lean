module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SlimFibreDiffeomorphApplications
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SlimFibreTypeThresholdApplications
public import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeCoordinates
public import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeSlabs
public import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeCollarsWithUniformScaleThresholds
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import Mathlib.Topology.VectorBundle.Riemannian

open DifferentialGeometry.Topology.FiberBundle

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "P2" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.SlimProductModel.instMetricN Collapse.SlimProductModel.instChartedN
  Collapse.SlimProductModel.instManifoldN Collapse.SlimProductModel.instProperN Collapse.SlimProductModel.instConnectedN
  Collapse.SlimProductModel.instBundleN Collapse.SlimProductModel.instRiemannianN Collapse.SlimProductModel.instMetricW
  Collapse.SlimProductModel.instCompactW

attribute [local instance] Collapse.SlimSurfaceFactor.instMetricS Collapse.SlimSurfaceFactor.instChartedS
  Collapse.SlimSurfaceFactor.instManifoldS Collapse.SlimSurfaceFactor.instBundleS Collapse.SlimSurfaceFactor.instRiemannianS

theorem slimCentre_comparison_upgrade_threshold {Δ σs : ℝ} (hΔ1 : 1 ≤ Δ) (hσs : 0 < σs)
    (hσs1 : σs ≤ 1 / 100) (K : ℕ) (hK : 5 ≤ K) {v : ℝ} (hv : 0 < v) (𝒜 : ℝ → ℝ) {εm : ℝ}
    (hεm : 0 < εm) (Rm : ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β₁ : ℝ, 0 < β₁ → β₁ < β₀ →
      ∀ (X : Type u) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)),
        ManifoldOrientation (𝓡 3) X 3 →
      ∀ (ρ : X → ℝ) (hρpos : ∀ p, 0 < ρ p) (j : X) (a : ℝ), 4 * β₁⁻¹ + 4 < a →
        (0 < v ∧ v ≤ (DifferentialGeometry.Geometry.Measure.ballVolume (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j 1).toReal ∧
          (∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j (a / 4),
            Comparison.SectionalBoundedBelowAt (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) y
              (-((a / 4) ^ 2)⁻¹)) ∧
          ∀ R, 0 < R → 2 * R + 2 < a → ∀ k ≤ K,
            ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j R,
              curvatureDerivativeNorm (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) k y ≤ 𝒜 R) →
        (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
          (∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ) ∧
          ∃ αs : @KleinerLottApprox X (WithLp 2 (ℝ × Z))
              (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) _ j
              (WithLp.toLp 2 ((0 : ℝ), z)) β₁,
          let hMc : CompleteSpace X := complete_of_compact
          letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          let : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
            Bundle.instIsContinuousRiemannianBundle
              ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
          letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
            Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI : CompleteSpace X :=
            (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
          let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
            scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g
          have hnR : IsMetricNorm (I :=
            𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
          ∃ c : Collapse.SlimChart gR hnR Δ σs αs,
            @ball X mX.toPseudoMetricSpace j (2 * (Δ * ρ j)) ⊆
              (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set X) ∩
                {x | c.cutoff x = 1} ∧
            (∀ x ∈ @ball X mX.toPseudoMetricSpace j (2 * (Δ * ρ j)),
              |c.coord x| < 3 * Δ) ∧
            tsupport c.cutoff ⊆ (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set X) ∧
            tsupport c.cutoff ⊆
              @ball X mX.toPseudoMetricSpace j (2000000 * (Δ * ρ j))) →
      ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
        (∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ) ∧
        ∃ αs : @KleinerLottApprox X (WithLp 2 (ℝ × Z))
            (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) _ j
            (WithLp.toLp 2 ((0 : ℝ), z)) β₁,
        let hMc : CompleteSpace X := complete_of_compact
        letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
        letI := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
        let : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle
            ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
        letI : CompleteSpace X :=
          (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g
        have hnR : IsMetricNorm (I :=
          𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
        ∃ c : Collapse.SlimChart gR hnR Δ σs αs,
          @ball X mX.toPseudoMetricSpace j (2 * (Δ * ρ j)) ⊆
            (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
              c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set X) ∩
              {x | c.cutoff x = 1} ∧
          (∀ x ∈ @ball X mX.toPseudoMetricSpace j (2 * (Δ * ρ j)),
            |c.coord x| < 3 * Δ) ∧
          tsupport c.cutoff ⊆ (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
              c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set X) ∧
          tsupport c.cutoff ⊆
            @ball X mX.toPseudoMetricSpace j (2000000 * (Δ * ρ j)) ∧
          (∃ P : Collapse.SlimZeroLevelChart gR hnR Δ σs αs, P.toSlimChart = c) ∧
          ∃ P : Collapse.SlimProductModel c K,
            closedBall P.q Rm ⊆ P.j.source ∧
            (∀ x y : P.N, (|(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x P.q ≤ Rm) →
              (|(P.e y).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist y P.q ≤ Rm) →
              |dist (P.j x) (P.j y) - dist x y| < εm) ∧
            (∃ (S : Finset P.N) (L : P.N → Set E3),
              (∀ x ∈ S, IsCompact (L x) ∧ L x ⊆ (extChartAt 𝓘(ℝ, E3) x).target ∧
                (extChartAt 𝓘(ℝ, E3) x).symm '' L x ⊆ P.j.source ∧
                ∀ k ≤ K - 1, ∀ y ∈ L x, mapDerivNorm k
                  (pullbackMetricCoefficients gR
                    ((P.j : P.N → X) ∘ (extChartAt 𝓘(ℝ, E3) x).symm))
                  (chartCoeff P.G x) y ≤ εm) ∧
              ∀ x : P.N, (|(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x P.q ≤ Rm) →
                ∃ x' ∈ S, x ∈ (extChartAt 𝓘(ℝ, E3) x').source ∧
                  extChartAt 𝓘(ℝ, E3) x' x ∈ interior (L x')) ∧
            ∃ Q : Collapse.SlimSurfaceFactor P,
              let f := realSlabMap (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ)
              let z₀ : BallTrivialization.normedBallOpens (F := ℝ) (905 * 10 ^ 3 * Δ) :=
                ⟨0, zero_mem_normedBallOpens (by positivity)⟩
              let _ := regularFiberChartedSpace f z₀
                (contMDiff_realSlabMap isOpen_ball
                  (c.contMDiffOn_coord.mono
                    (ball_subset_closedBall.trans c.closedBall_subset_domain)) _)
                (fun x _ ↦ surjective_mfderiv_realSlabMap isOpen_ball
                  (c.contMDiffOn_coord.mono
                    (ball_subset_closedBall.trans c.closedBall_subset_domain))
                  c.regular x)
              Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓡 2⟯ Q.S) ∧
              (Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
                Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯
                  (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) := by
  obtain ⟨βf, hβf, hfib⟩ := exists_slimChart_connected_zeroLevel_sphere_or_torus_threshold.{u, 0} hΔ1 hσs hσs1 K hK one_pos hv 𝒜
  obtain ⟨βm, hβm, hmod⟩ := slimChart_zeroFibre_smooth_type_threshold.{u, 0} hΔ1 hσs hσs1 K hK
    one_pos hv 𝒜 hεm Rm
  refine ⟨min βf βm, lt_min hβf hβm,
    fun β₁ hβ1 hβ1b X mX _ _ _ g hmetric o ρ hρpos j a hαβ hdata hslim => ?_⟩
  have hβf1 : β₁ < βf := hβ1b.trans_le (min_le_left _ _)
  have hβm1 : β₁ < βm := hβ1b.trans_le (min_le_right _ _)
  obtain ⟨Z, mZ, z, hD, αs, c, hc1, hc2, hc3, hc4⟩ := hslim
  obtain ⟨-, hvol0, hsec0, hder0⟩ := hdata
  have hconn0 : ConnectedSpace X := connectedSpace_of_aligned_metric g hmetric j
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
  let bR := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle
      ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
  let kR : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
  let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
    scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
  have hconn : ConnectedSpace X := hconn0
  have : IsManifold 𝓘(ℝ, E3) 1 X := IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have hT2 : T2Space (TangentBundle 𝓘(ℝ, E3) X) := inferInstance
  have hmeq : Collapse.normalizedCenterMetric g (ρ j) (hρpos j) = gR := by
    have key : ∀ (c d : ℝ) (hc : 0 < c) (hd : 0 < d), c = d →
        scaleMetric c hc g = scaleMetric d hd g := by
      rintro c d hc hd rfl
      rfl
    exact key _ _ _ _ (inv_pow (ρ j) 2).symm
  have hball : ∀ r, riemannianBallOf gR j r = ball j r := fun r =>
    DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm gR hnR j r
  have hβinv : 0 < β₁⁻¹ := inv_pos.mpr hβ1
  have hvol : ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) X gR (ball j 1) := by
    rw [hmeq] at hvol0
    rw [← hball 1]
    exact (ENNReal.ofReal_le_ofReal hvol0).trans ENNReal.ofReal_toReal_le
  have hsec : ∀ y ∈ ball j β₁⁻¹, Comparison.SectionalBoundedBelowAt gR y (-β₁ ^ 2) := by
    intro y hy
    have hq : β₁⁻¹ ≤ a / 4 := by linarith
    have hy' : y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j (a / 4) := by
      rw [hmeq, hball]
      exact _root_.Metric.ball_subset_ball hq hy
    have hs := hsec0 y hy'
    rw [hmeq] at hs
    refine hs.mono ?_
    rw [neg_le_neg_iff, ← inv_pow]
    have hα4 : 0 < a / 4 := hβinv.trans_le hq
    have hinv : (a / 4)⁻¹ ≤ β₁ := by
      rw [inv_le_comm₀ hα4 hβ1]
      exact hq
    exact pow_le_pow_left₀ (inv_pos.mpr hα4).le hinv 2
  have hcurv : ∀ R, 0 < R → R < β₁⁻¹ → ∀ k ≤ K, ∀ y ∈ ball j R, CurvatureOperator.Derivatives.curvDerivNorm k gR y ≤ 𝒜 R := by
    intro R hR hRβ k hk y hy
    have hy' : y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j R := by
      rw [hmeq, hball]
      exact hy
    have hd := hder0 R hR (by linarith) k hk y hy'
    rw [hmeq, curvatureDerivativeNorm_eq_curvDerivNorm] at hd
    exact hd
  obtain ⟨-, hP⟩ := hfib β₁ hβ1 hβf1 X gR hnR o j hvol hcurv hsec Z z αs hD
  exact ⟨Z, mZ, z, hD, αs, c, hc1, hc2, hc3, hc4, hP c,
    hmod β₁ hβ1 hβm1 X gR hnR o j hvol hcurv hsec Z z αs hD c⟩

theorem eventually_simultaneous_slim_cover_with_sphere_or_torus_comparison
    {σs : ℝ} (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (K : ℕ) (hK : 5 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, ∀ hβ₂pos : 0 < β₂, β₂ ≤ β₀ → β₂ < 1 / 100 → ∀ hΔβ₂ : 100 / β₂ < Δ, Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ Collapse.threeSplittingExclusionThreshold.{u, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ →
      ∀ εm Rm : ℝ, 0 < εm → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ Collapse.threeSplittingExclusionThreshold.{u, 0} →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∃ εz δ' Λ' : ℝ, 0 < εz ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T V : ℝ, 0 < T → 20 * Λ' ≤ T → T ≤ V →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          CurvatureRadius.curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * Comparison.Volume.firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (Comparison.Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
        (∀ i, ManifoldOrientation (𝓡 3) (X i) 3) →
      ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ρ ∧ LipschitzWith (Real.toNNReal Λ) ρ ∧
        (∀ p, Comparison.Volume.firstVolumeScale (g i) p w / 2 < ρ p ∧
          ρ p < 2 * Comparison.Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        (∀ p : X i,
          0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
          w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
            (DifferentialGeometry.Geometry.Measure.ballVolume (Collapse.normalizedCenterMetric (g i) (ρ p) (hρpos p)) p 1).toReal ∧
          (∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric (g i) (ρ p) (hρpos p)) p (α i / 4),
            Comparison.SectionalBoundedBelowAt (Collapse.normalizedCenterMetric (g i) (ρ p) (hρpos p)) y
              (-((α i / 4) ^ 2)⁻¹)) ∧
          ∀ R, 0 < R → 2 * R + 2 < α i → ∀ k ≤ K,
            ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric (g i) (ρ p) (hρpos p)) p R,
              curvatureDerivativeNorm (Collapse.normalizedCenterMetric (g i) (ρ p) (hρpos p)) k y ≤
                (2 : ℝ) ^ (K + 2) * A (2 * R + 2) (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        ∃ Js : Set (X i), Js.Finite ∧
          Js ⊆ {p | p ∈ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingStratum.{u, 0} ρ hρpos β 1 ∧
              (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
                Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
                Nonempty (@KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))} ∧
          Js.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3)) ∧
          (∀ p ∈ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingStratum.{u, 0} ρ hρpos β 1,
              (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
                Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
                Nonempty (@KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
            ∃ j ∈ Js, ball p (Δ * ρ p) ⊆ ball j (2 * (Δ * ρ j))) ∧
          (∀ x : X i, ((Js ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
            modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
              modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) ∧
          (∀ j ∈ Js, ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
            (∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ) ∧
            ∃ αs : @KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) _ j
                (WithLp.toLp 2 ((0 : ℝ), z)) (β 1),
            let hMc : CompleteSpace (X i) := complete_of_compact
            letI := (mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
            letI := Collapse.radialScaledBundle (g i) (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
            let : IsContinuousRiemannianBundle E3 (fun x : X i => TangentSpace 𝓘(ℝ, E3) x) :=
              Bundle.instIsContinuousRiemannianBundle
                ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) (g i)).toContinuousRiemannianMetric)
            letI : IsRiemannianManifold 𝓘(ℝ, E3) (X i) :=
              Collapse.radialScaledManifold (m := mX i) (g i) (hmetric i) (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
            letI : CompleteSpace (X i) :=
              ((mX i).rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
            let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) (X i) :=
              scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) (g i)
            have hnR : IsMetricNorm (I :=
              𝓘(ℝ, E3)) (M := X i) gR := isMetricNorm_of_riemannianBundle gR
            ∃ c : Collapse.SlimChart gR hnR Δ σs αs,
              @ball (X i) (mX i).toPseudoMetricSpace j (2 * (Δ * ρ j)) ⊆
                (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                  c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set (X i)) ∩
                  {x | c.cutoff x = 1} ∧
              (∀ x ∈ @ball (X i) (mX i).toPseudoMetricSpace j (2 * (Δ * ρ j)),
                |c.coord x| < 3 * Δ) ∧
              tsupport c.cutoff ⊆ (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                  c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set (X i)) ∧
              tsupport c.cutoff ⊆
                @ball (X i) (mX i).toPseudoMetricSpace j (2000000 * (Δ * ρ j)) ∧
              (∃ P : Collapse.SlimZeroLevelChart gR hnR Δ σs αs, P.toSlimChart = c) ∧
              ∃ P : Collapse.SlimProductModel c K,
                closedBall P.q Rm ⊆ P.j.source ∧
                (∀ x y : P.N, (|(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x P.q ≤ Rm) →
                  (|(P.e y).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist y P.q ≤ Rm) →
                  |dist (P.j x) (P.j y) - dist x y| < εm) ∧
                (∃ (S : Finset P.N) (L : P.N → Set E3),
                  (∀ x ∈ S, IsCompact (L x) ∧ L x ⊆ (extChartAt 𝓘(ℝ, E3) x).target ∧
                    (extChartAt 𝓘(ℝ, E3) x).symm '' L x ⊆ P.j.source ∧
                    ∀ k ≤ K - 1, ∀ y ∈ L x, mapDerivNorm k
                      (pullbackMetricCoefficients gR
                        ((P.j : P.N → X i) ∘ (extChartAt 𝓘(ℝ, E3) x).symm))
                      (chartCoeff P.G x) y ≤ εm) ∧
                  ∀ x : P.N, (|(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x P.q ≤ Rm) →
                    ∃ x' ∈ S, x ∈ (extChartAt 𝓘(ℝ, E3) x').source ∧
                      extChartAt 𝓘(ℝ, E3) x' x ∈ interior (L x')) ∧
                ∃ Q : Collapse.SlimSurfaceFactor P,
                  let f := realSlabMap (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                    c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ)
                  let z₀ : BallTrivialization.normedBallOpens (F := ℝ) (905 * 10 ^ 3 * Δ) :=
                    ⟨0, zero_mem_normedBallOpens (mul_pos (by norm_num)
                      ((div_pos (by norm_num) hβ₂pos).trans hΔβ₂))⟩
                  let _ := regularFiberChartedSpace f z₀
                    (contMDiff_realSlabMap isOpen_ball
                      (c.contMDiffOn_coord.mono
                        (ball_subset_closedBall.trans c.closedBall_subset_domain)) _)
                    (fun x _ ↦ surjective_mfderiv_realSlabMap isOpen_ball
                      (c.contMDiffOn_coord.mono
                        (ball_subset_closedBall.trans c.closedBall_subset_domain))
                      c.regular x)
                  Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓡 2⟯ Q.S) ∧
                  (Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
                    Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯
                      (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))))) ∧
        ∃ Je : Set (X i), Je.Finite ∧
        (∀ j ∈ Je, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) j Δ b s) ∧
        (∀ a : X i, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ b s →
          ∃ j ∈ Je, dist a j < Δ * ρ j) ∧
        ∃ F : X i → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
          ∀ p ∈ Je, ∃ f : X i → ℝ, f p = 0 ∧
            (let hMc : CompleteSpace (X i) := complete_of_compact
            letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            letI := Collapse.radialScaledBundle (g i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            let : IsContinuousRiemannianBundle E3 (fun x : X i => TangentSpace 𝓘(ℝ, E3) x) :=
              Bundle.instIsContinuousRiemannianBundle
                ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)).toContinuousRiemannianMetric)
            letI : IsRiemannianManifold 𝓘(ℝ, E3) (X i) :=
              Collapse.radialScaledManifold (m := mX i) (g i) (hmetric i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            letI : CompleteSpace (X i) :=
              ((mX i).rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hMc
            let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) (X i) :=
              scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)
            ∃ O : Set (X i), IsOpen O ∧ closedBall p (100 * Δ) ⊆ O ∧
              ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ f O ∧
              ball p (3 * Δ) ⊆ DifferentialGeometry.Geometry.Metric.Approximation.edgeDiskDomain p Δ (fun x => f x.val)
                (fun x => F x / ρ p) (fun x => ρ x / ρ p) ∧
              EqOn ((Subtype.val : ball p (100 * Δ) → X i).extend
                (fun x => edgeCoordinateProfile (f x.val / Δ) *
                  edgeHeightProfile (F x.val / ρ p / (Δ * (ρ x.val / ρ p)))) 0) 1
                (ball p (3 * Δ)) ∧
              (∀ x ∈ ball p (100 * Δ), ∃ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 ∧
                1 - b - σc < mvfderiv (I := 𝓘(ℝ, E3)) f x w) ∧
              ∀ x ∈ ball p (100 * Δ), |f x| ≤ 10 * Δ → Δ / 10 ≤ F x / ρ p / (ρ x / ρ p) →
                F x / ρ p / (ρ x / ρ p) ≤ 10 * Δ →
                ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
                  (edgeReferenceCoordinates ![f, fun z => F z / ρ p / (ρ z / ρ p)])
                  (ball x (300 * (ρ x / ρ p))) ∧
                ∀ y ∈ ball x (100 * (ρ x / ρ p)), Function.Surjective (mvfderiv (I := 𝓘(ℝ, E3))
                  (edgeReferenceCoordinates ![f, fun z => F z / ρ p / (ρ z / ρ p)]) y)) := by
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hI : 0 < ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((Real.continuous_sinh.pow 2).intervalIntegrable _ _) (fun x hx => ?_) zero_lt_one
    exact pow_pos (Real.sinh_pos_iff.mpr hx.1) 2
  refine Exists.elim
    (Collapse.eventually_simultaneous_local_cover_with_regular_edge_slabs_and_curvature_modulus.{0, 0, u}
      (E := E3) (H := E3) (I := 𝓘(ℝ, E3)) hdim hσs hσs1 K A hA)
    fun a₂ H => ⟨a₂, H.1, fun γ hγ hγ1 => ?_⟩
  refine Exists.elim (H.2 γ hγ hγ1) fun β₀ H =>
    ⟨β₀, H.1, H.2.1, fun βc γc hβc hβγ hγc hγc1 => ?_⟩
  refine Exists.elim (H.2.2 βc γc hβc hβγ hγc hγc1) fun σ₀ H => ⟨σ₀, H.1, ?_⟩
  refine Exists.elim H.2 fun Δ₀ H =>
    ⟨Δ₀, H.1, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => ?_⟩
  have hΔ1 : 1 ≤ Δ := by
    have h100 : 100 < 100 / β₂ := (lt_div_iff₀ hβ₂).mpr (by linarith)
    linarith
  refine Exists.elim (H.2 β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ) fun τ₀ H => ⟨τ₀, H.1, ?_⟩
  refine Exists.elim H.2 fun bc₀ H => ⟨bc₀, H.1, fun σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ
    hττ₀ hθ s b' s' hs hssmall hsb' hss' hb'd hs'd hb'e hs'e => ?_⟩
  refine Exists.elim (H.2 σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs hssmall
    hsb' hss' hb'd hs'd hb'e hs'e) fun a₀ H => Exists.elim H fun b₁ H =>
    ⟨a₀, b₁, H.1, H.2.1, fun σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend => ?_⟩
  refine Exists.elim (H.2.2 σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend) fun w₀ H =>
    ⟨w₀, H.1, fun w hw hww hwc b hb hbs hbc hbb₁ hsource εm Rm hεm => ?_⟩
  have hv : 0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) :=
    div_pos (div_pos hw (mul_pos two_pos
      (pow_pos (add_pos zero_lt_one (mul_pos two_pos (inv_pos.mpr hΛ))) 3)))
      (mul_pos (by norm_num) hI)
  refine Exists.elim (slimCentre_comparison_upgrade_threshold hΔ1 hσs hσs1 K hK hv
    (fun R => 2 ^ (K + 2) * A (2 * R + 2) (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) hεm Rm) fun βm Hm => ?_
  refine Exists.elim (H.2 w hw hww hwc b hb hbs hbc hbb₁ hsource) fun b₀ H =>
    ⟨min b₀ βm, lt_min H.1 Hm.1, fun β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone => ?_⟩
  refine Exists.elim (H.2 β hβ2 hβ1 (hβ1b.trans_le (min_le_left _ _)) hβone hβ3 ζ hβζ hζone)
    fun εz H => Exists.elim H fun δ' H => Exists.elim H fun Λ' H => ⟨εz, δ', Λ', H.1, H.2.1,
      H.2.2.1, fun T V hT hTΛ hTV X mX _ _ _ g hmetric α hα hstand hder o => ?_⟩
  refine (hα.eventually_gt_atTop (4 * (β 1)⁻¹ + 4)).mp
    ((H.2.2.2 T V hT hTΛ hTV X g hmetric α hα hstand hder).mono fun i hi hαβ => ?_)
  exact Exists.elim hi fun ρ hi => Exists.elim hi fun hρpos hi =>
    ⟨ρ, hρpos, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, Exists.elim hi.2.2.2.2 fun Js hJ =>
      ⟨Js, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hJ.2.2.2.2.1, fun j hj =>
        Hm.2 (β 1) hβ1 (hβ1b.trans_le (min_le_right _ _)) (X i) (g i) (hmetric i) (o i) ρ hρpos j
          (α i) hαβ (hi.2.2.2.1 j) (hJ.2.2.2.2.2.1 j hj), hJ.2.2.2.2.2.2⟩⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

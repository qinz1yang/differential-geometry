module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Collapse.AnnularAdaptedCoordinates
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimSurfaceFactor
public import DifferentialGeometry.Geometry.Collapse.SlimFibreChart
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
public import DifferentialGeometry.Topology.Manifold.AddCircle
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "P2" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] SlimProductModel.instMetricN SlimProductModel.instChartedN
  SlimProductModel.instManifoldN SlimProductModel.instProperN SlimProductModel.instConnectedN
  SlimProductModel.instBundleN SlimProductModel.instRiemannianN SlimProductModel.instMetricW
  SlimProductModel.instCompactW

attribute [local instance] SlimSurfaceFactor.instMetricS SlimSurfaceFactor.instChartedS
  SlimSurfaceFactor.instManifoldS SlimSurfaceFactor.instBundleS SlimSurfaceFactor.instRiemannianS

local instance nezero_finrank_euclideanThree_apps_CH13CLOSE2 : NeZero (Module.finrank ℝ E3) :=
  ⟨by rw [finrank_euclideanSpace_fin]; decide⟩

theorem slimCentre_zeroFibre_smooth_type_of_comparison {Δ σs : ℝ} (hΔ1 : 1 ≤ Δ) (K : ℕ)
    {εm Rm β₁ : ℝ} (X : Type u) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρpos : ∀ p, 0 < ρ p) (j : X) :
      (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
        (∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ) ∧
        ∃ αs : @KleinerLottApprox X (WithLp 2 (ℝ × Z))
            (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) _ j
            (WithLp.toLp 2 ((0 : ℝ), z)) β₁,
        let hMc : CompleteSpace X := complete_of_compact
        letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
        letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
        letI : CompleteSpace X :=
          (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g
        have hnR : IsMetricNorm (I :=
          𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
        ∃ c : SlimChart gR hnR Δ σs αs,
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
          (∃ P : SlimZeroLevelChart gR hnR Δ σs αs, P.toSlimChart = c) ∧
          ∃ P : SlimProductModel c K,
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
              ∃ Q : SlimSurfaceFactor P,
                let f := realSlabMap (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                  c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ)
                let z₀ : lineBallOpens (905 * 10 ^ 3 * Δ) :=
                  ⟨0, zero_mem_lineBallOpens (by positivity)⟩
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
                    (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))))) →
      ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
        ∃ αs : @KleinerLottApprox X (WithLp 2 (ℝ × Z))
            (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) _ j
            (WithLp.toLp 2 ((0 : ℝ), z)) β₁,
        let hMc : CompleteSpace X := complete_of_compact
        letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
        letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
        letI : CompleteSpace X :=
          (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g
        have hnR : IsMetricNorm (I :=
          𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
        ∃ c : SlimChart gR hnR Δ σs αs,
          let f := realSlabMap (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
            c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ)
          let z₀ : lineBallOpens (905 * 10 ^ 3 * Δ) :=
            ⟨0, zero_mem_lineBallOpens (by positivity)⟩
          let _ := regularFiberChartedSpace f z₀
            (contMDiff_realSlabMap isOpen_ball
              (c.contMDiffOn_coord.mono
                (ball_subset_closedBall.trans c.closedBall_subset_domain)) _)
            (fun x _ ↦ surjective_mfderiv_realSlabMap isOpen_ball
              (c.contMDiffOn_coord.mono
                (ball_subset_closedBall.trans c.closedBall_subset_domain))
              c.regular x)
          Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
            Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯
              (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) := by
  intro h
  obtain ⟨Z, h₁⟩ := h
  obtain ⟨mZ, h₂⟩ := h₁
  obtain ⟨z, h₃⟩ := h₂
  obtain ⟨αs, h₄⟩ := h₃.2
  obtain ⟨c, h₅⟩ := h₄
  obtain ⟨_, h₆⟩ := h₅.2.2.2.2.2
  obtain ⟨_, h₇⟩ := h₆.2.2.2
  exact ⟨Z, mZ, z, αs, c, h₇.2⟩

end DifferentialGeometry.Geometry.Collapse

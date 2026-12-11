module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelEmbedding
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingFactorCompactness
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimProductModel
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.BufferComparison
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LConsMergeNoncompact
public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Metric.Splitting.CompactCylinder
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelProjectionGeometry
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrierNoncompact
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimSurfaceFactor
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingRegularity
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
import all DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelEmbedding
import all DifferentialGeometry.Geometry.Metric.Approximation.SplittingFactorCompactness
import all DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
import all DifferentialGeometry.Geometry.Collapse.LocalExport.SlimProductModel
import all DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.BufferComparison
import all DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LConsMergeNoncompact
import all DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
import all DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
import all DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
import all DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
import all DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
import all DifferentialGeometry.Geometry.Metric.Splitting.CompactCylinder
import all DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
import all DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelProjectionGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.ClosedSurfaceType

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

attribute [local instance] Collapse.SlimProductModel.instMetricN Collapse.SlimProductModel.instChartedN
  Collapse.SlimProductModel.instManifoldN Collapse.SlimProductModel.instProperN Collapse.SlimProductModel.instConnectedN
  Collapse.SlimProductModel.instBundleN Collapse.SlimProductModel.instRiemannianN Collapse.SlimProductModel.instMetricW
  Collapse.SlimProductModel.instCompactW

attribute [local instance] Collapse.SlimSurfaceFactor.instMetricS Collapse.SlimSurfaceFactor.instChartedS
  Collapse.SlimSurfaceFactor.instManifoldS Collapse.SlimSurfaceFactor.instBundleS Collapse.SlimSurfaceFactor.instRiemannianS

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u w

section Deterministic

variable {M : Type*} [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]

theorem _root_.DifferentialGeometry.Geometry.Collapse.SlimSurfaceFactor.sphere_or_flat_torus {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : IsMetricNorm g} {Δ σ : ℝ} {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β} {c : Collapse.SlimChart g hEnorm Δ σ α}
    {K : ℕ} (hK : 3 ≤ K) {P : Collapse.SlimProductModel c K} (Q : Collapse.SlimSurfaceFactor P) :
    Nonempty (Q.S ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
      (Nonempty (Q.S ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ∧
        ∀ (x : Q.S) (v w : TangentSpace (𝓡 2) x), Q.κ.sectionalCurvature x v w = 0) := by
  have _ := Q.compactSpace
  have _ := Q.connectedSpace
  exact finiteSurface_sphere_or_flat_torus Q.orientation
    (by exact_mod_cast (show 2 ≤ K - 1 by omega)) Q.κ Q.sectional_nonneg

end Deterministic

theorem slimChart_model_surface_threshold {Δ σ : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1 / 100) (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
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
        ∀ c : Collapse.SlimChart g hEnorm Δ σ α, ∃ P : Collapse.SlimProductModel c K,
          closedBall P.q R ⊆ P.j.source ∧
          (∀ x y : P.N, (|(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x P.q ≤ R) →
            (|(P.e y).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist y P.q ≤ R) →
            |dist (P.j x) (P.j y) - dist x y| < ε) ∧
          ∃ Q : Collapse.SlimSurfaceFactor P,
            Nonempty (Q.S ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
              (Nonempty (Q.S ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯
                  (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ∧
                ∀ (x : Q.S) (v w : TangentSpace (𝓡 2) x), Q.κ.sectionalCurvature x v w = 0) := by
  obtain ⟨β₀, hβ₀, h⟩ := Collapse.slimChart_model_comparison_threshold.{u, w} hΔ hσ hσ1 K hK hr hv A hε R
  refine ⟨β₀, hβ₀, fun β hβ hββ₀ M _ _ _ _ _ _ _ _ _ _ g hEnorm o p hvol hcurv hsec Y _ y₀ α hD c =>
    ?_⟩
  obtain ⟨P, ⟨oN, -⟩, hsrc, hdist, -⟩ := h β hβ hββ₀ M g hEnorm o p hvol hcurv hsec Y y₀ α hD c
  obtain ⟨Q⟩ := Collapse.nonempty_slimSurfaceFactor (by omega) P oN
  exact ⟨P, hsrc, hdist, Q, Q.sphere_or_flat_torus (by omega)⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

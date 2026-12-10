module

public import DifferentialGeometry.Geometry.Collapse.EdgeDiskCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeDiskCollar
public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeProductModel
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.BufferComparison
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Comparison.Splitting.ThreeManifold
public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LConsMergeNoncompact
public import DifferentialGeometry.Analysis.Calculus.Threshold
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Geometry.Collapse.EdgeCollarGeometry

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold WithLp
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

attribute [local instance] Collapse.EdgeProductModel.instMetricN Collapse.EdgeProductModel.instChartedN
  Collapse.EdgeProductModel.instManifoldN Collapse.EdgeProductModel.instProperN Collapse.EdgeProductModel.instConnectedN
  Collapse.EdgeProductModel.instBundleN Collapse.EdgeProductModel.instRiemannianN Collapse.EdgeProductModel.instMetricS
  Collapse.EdgeProductModel.instChartedS Collapse.EdgeProductModel.instManifoldS Collapse.EdgeProductModel.instBundleS
  Collapse.EdgeProductModel.instRiemannianS Collapse.EdgeChart.instY

theorem exists_edgeDiskCollar_comparison_threshold {Δ σ ε μ τ : ℝ} {Λ : ℝ≥0} (hΔ : 1 ≤ Δ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 10 ^ 10) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10 ^ 8) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1 / 10 ^ 8) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 30)
    (hΛ : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ →
      ∀ (M : Type) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g),
        ∀ o : ManifoldOrientation (𝓡 3) M 3, ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p b⁻¹, Comparison.SectionalBoundedBelowAt g y (-b ^ 2)) →
        ∀ (γ β : ℝ) (E : Set M) (ρ F : M → ℝ) (c : Collapse.EdgeChart g hEnorm Δ σ μ b γ β E ρ F)
          (OF : Set M), c.center = p → c.Qn p = 0 →
        (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
          |dist (c.Qn x) (c.Qn y) - dist x y| ≤ τ * Δ) →
        (∀ x ∈ ball p (200 * Δ), 0 ≤ (c.Qn x).snd) →
        (∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
          ∃ x ∈ ball p (200 * Δ), dist (c.Qn x) z ≤ τ * Δ) →
        IsClosed E →
        (∀ a ∈ E ∩ ball p (190 * Δ), (c.Qn a).snd ≤ τ * Δ) →
        (∀ t : ℝ, |t| ≤ 100 * Δ →
          ∃ a ∈ E ∩ ball p (190 * Δ), dist (c.Qn a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ) →
        (∀ x, |F x - infDist x E| < μ * Δ) →
        IsOpen OF →
        closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ} ⊆ OF →
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F OF →
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ},
          ∀ u ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g E y,
            Real.sqrt (g.inner y (gradFun g F y + u) (gradFun g F y + u)) < ε) →
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ},
          Real.sqrt (g.inner y (gradFun g (fun z => F z / ρ z) y - gradFun g F y)
            (gradFun g (fun z => F z / ρ z) y - gradFun g F y)) ≤ 100 * Δ * Λ) →
        (∀ x ∈ ball p (20 * Δ), infDist x E < 41 / 4 * Δ →
          ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (Collapse.edgeRowHeight Δ F ρ) x) →
        LipschitzWith Λ ρ → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ρ (ball p (100 * Δ)) →
        ∃ P : Collapse.EdgeDiskCollarModel g hEnorm Δ σ μ b γ β E ρ F, P.toEdgeChart = c ∧
        ∃ Z : Collapse.EdgeProductModel c K,
          (∃ oN : ManifoldOrientation (𝓡 3) Z.N 3, ∀ (x : Z.N) (hx : x ∈ Z.j.source),
            Orientation.map (Fin 3)
              ((Z.j.isLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (K : ℕ∞ω) hx).mfderivToContinuousLinearEquiv
                (by exact_mod_cast (show K ≠ 0 by omega))).toLinearEquiv (oN.orientation x) =
              o.orientation (Z.j x)) ∧
          closedBall (Z.Θ (0, Z.s₀)) R ⊆ Z.j.source ∧
          (∀ x ∈ closedBall (Z.Θ (0, Z.s₀)) R, ∀ y ∈ closedBall (Z.Θ (0, Z.s₀)) R,
            |dist (Z.j x) (Z.j y) - dist x y| < δ) ∧
          (∀ x ∈ closedBall (Z.Θ (0, Z.s₀)) R,
            |(c.split.toFun (Z.j x)).fst - (Z.Θ.symm x).1| < δ) ∧
          ∃ (T : Finset Z.N) (L : Z.N → Set E3),
            (∀ x ∈ T, IsCompact (L x) ∧ L x ⊆ (extChartAt 𝓘(ℝ, E3) x).target ∧
              (extChartAt 𝓘(ℝ, E3) x).symm '' L x ⊆ Z.j.source ∧
              ∀ k ≤ K - 1, ∀ y ∈ L x, Calculus.MapConvergence.mapDerivNorm k
                (pullbackMetricCoefficients g ((Z.j : Z.N → M) ∘ (extChartAt 𝓘(ℝ, E3) x).symm))
                (DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing.chartCoeff Z.G x) y ≤ δ) ∧
            ∀ x ∈ closedBall (Z.Θ (0, Z.s₀)) R, ∃ x' ∈ T, x ∈ (extChartAt 𝓘(ℝ, E3) x').source ∧
              extChartAt 𝓘(ℝ, E3) x' x ∈ interior (L x') := by
  obtain ⟨bd₀, hbd₀, hpk⟩ := exists_edgeDiskCollar_threshold hΔ hσ hσ1 hε hε1 hμ hμ1 hτ hτ1 hΛ K hK
    hr hv A
  obtain ⟨bc₀, hbc₀, hcm⟩ := Collapse.edgeChart_productModel_threshold hΔ hμ1 hτ hτ1 hΛ K hK hr hv A hδ R
  refine ⟨min bd₀ bc₀, lt_min hbd₀ hbc₀, fun b hb hbb M _ _ _ _ _ _ _ _ _ _ g hEnorm o p hvol hcurv
    hsec γ β E ρ F c OF hcp hQp hQdist hheight hQcover hEc hborder hbordercover hF hOF hCO hFs hFgrad
    hquot hHs hρL hρs => ?_⟩
  obtain ⟨P, hP⟩ := hpk b hb (hbb.trans_le (min_le_left _ _)) M g hEnorm o p hvol hcurv hsec γ β E ρ
    F c OF hcp hQp hQdist hheight hQcover hEc hborder hbordercover hF hOF hCO hFs hFgrad hquot hHs
    hρL hρs
  exact ⟨P, hP, hcm b hb (hbb.trans_le (min_le_right _ _)) M g hEnorm o p hvol hcurv hsec σ γ β E ρ
    F c hcp hQp hQdist hheight hborder hbordercover hF hρL⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

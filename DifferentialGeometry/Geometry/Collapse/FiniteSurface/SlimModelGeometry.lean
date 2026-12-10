module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingFactorCompactness
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimProductModel
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.BufferComparison
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LConsMergeNoncompact
public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelProjectionGeometry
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
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelEmbedding
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Geometry.Metric.Splitting.CompactCylinder

public section

set_option autoImplicit false

noncomputable section

section

open Bundle Set Filter Metric WithLp Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] SlimProductModel.instMetricN SlimProductModel.instChartedN
  SlimProductModel.instManifoldN SlimProductModel.instProperN SlimProductModel.instConnectedN
  SlimProductModel.instBundleN SlimProductModel.instRiemannianN SlimProductModel.instMetricW
  SlimProductModel.instCompactW

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u w

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem SlimProductModel.dist_lt_of_abs_coord_le {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm g} {Δ σ : ℝ} {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β} {c : SlimChart g hEnorm Δ σ α}
    {K : ℕ} (P : SlimProductModel c K) (hΔ : 0 < Δ)
    (hcmp : ∀ x y : P.N, |(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) →
      |(P.e y).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) → |dist (P.j x) (P.j y) - dist x y| < Δ / 100)
    {y : M} (hy : y ∈ ball p (10 ^ 6 * Δ)) (hη : |c.coord y| ≤ 8 * 10 ^ 5 * Δ) :
    dist p y < 81 / 100 * (10 ^ 6 * Δ) := by
  obtain ⟨x, hxt, rfl⟩ := P.fibres y hy (by linarith only [hη, hΔ])
  have hxb : |(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) := by linarith only [hxt, hΔ]
  have hqb : |(P.e P.q).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) := by rw [P.t_q, abs_zero]; positivity
  have hval := (P.cylinder x hxb).2.1
  have hd := hcmp P.q x hqb hxb
  rw [P.j_q] at hd
  have htx : |(P.e x).fst| < 8 * 10 ^ 5 * Δ + 2 * (Δ / 100) := by
    have := abs_sub_abs_le_abs_sub (P.e x).fst (c.coord (P.j x))
    rw [abs_sub_comm] at this
    linarith only [this, hval, hη]
  have hsq := WithLp.prod_dist_sq_eq_add_sq (P.e P.q) (P.e x)
  have hW := P.factor_dist (P.e P.q).snd (P.e x).snd
  have hfst : dist (P.e P.q).fst (P.e x).fst = |(P.e x).fst| := by
    rw [Real.dist_eq, P.t_q, zero_sub, abs_neg]
  rw [hfst, P.e.dist_eq] at hsq
  have hqx : dist P.q x ≤ |(P.e x).fst| + 10 ^ 3 * Δ := by
    have h0 := dist_nonneg (x := P.q) (y := x)
    have h1 := abs_nonneg (P.e x).fst
    have h2 := dist_nonneg (x := (P.e P.q).snd) (y := (P.e x).snd)
    nlinarith only [hsq, hW, h0, h1, h2, hΔ]
  have := (abs_lt.mp hd).2
  linarith only [this, hqx, htx, hΔ]

end Deterministic

theorem slimChart_plateau_dist_lt_threshold {Δ σ : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ)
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
        ∀ c : SlimChart g hEnorm Δ σ α, ∃ P : SlimProductModel c K,
          (∀ x y : P.N, |(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) →
            |(P.e y).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) → |dist (P.j x) (P.j y) - dist x y| < Δ / 100) ∧
          ∀ y ∈ ball p (10 ^ 6 * Δ), |c.coord y| ≤ 8 * 10 ^ 5 * Δ →
            dist p y < 81 / 100 * (10 ^ 6 * Δ) := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  obtain ⟨β₀, hβ₀, h⟩ := slimChart_model_comparison_threshold.{u, w} hΔ hσ hσ1 K hK hr hv A
    (show 0 < Δ / 100 by positivity) 0
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ hββ₀ M _ _ _ _ _ _ _ _ _ _ g hEnorm o p hvol hcurv hsec Y _ y₀ α hD c
  obtain ⟨P, -, -, hdist, -⟩ := h β hβ hββ₀ M g hEnorm o p hvol hcurv hsec Y y₀ α hD c
  have hcmp : ∀ x y : P.N, |(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) →
      |(P.e y).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) → |dist (P.j x) (P.j y) - dist x y| < Δ / 100 :=
    fun x y hx hy => hdist x y (Or.inl hx) (Or.inl hy)
  refine ⟨P, hcmp, ?_⟩
  intro y hy hη
  exact P.dist_lt_of_abs_coord_le hΔ0 hcmp hy hη

end DifferentialGeometry.Geometry.Collapse

end

section

open Set Filter Function Metric Bundle WithLp
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [ProperSpace N] [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)] [∀ i, IsRiemannianManifold I (M i)]
  [∀ i, CompleteSpace (M i)]
  [∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]
  {W : Type*} [MetricSpace W]

theorem eventually_interpolation_preimage_subset_compact [CompactSpace W]
    {r : ℕ∞} (hr : 2 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (hEnorm : ∀ i, IsMetricNorm (g i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {K : ℕ} (hK : 2 ≤ K) (q : N) (j : ∀ i, PartialDiffeomorph I I N (M i) K)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
      Analysis.Calculus.MapConvergence.MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i) ((j i : N → M i) ∘ (extChartAt I x).symm))
        (chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M i) '' ball q b)
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {Δ σ : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 100)
    (hD : ∀ a b : W, dist a b ≤ 10 ^ 3 * Δ)
    {Y : ℕ → Type*} [∀ i, MetricSpace (Y i)] {p : ∀ i, M i} {y₀ : ∀ i, Y i} {β : ℕ → ℝ}
    (α : ∀ i, KleinerLottApprox (p i) (WithLp.toLp 2 ((0 : ℝ), y₀ i)) (β i))
    (c : ∀ i, SlimChart (g i) (hEnorm i) Δ σ (α i)) (hpt : ∀ i, j i q = p i)
    (hU : ∀ C' : Set N, IsCompact C' →
      TendstoUniformlyOn (fun i x => ((α i).toFun (j i x)).fst) (fun x => (Φ x).fst) atTop C') :
    IsCompact {x : N | |(Φ x).fst| ≤ 9 / 10 * (10 ^ 6 * Δ) + 3 * (Δ / 100)} ∧
      {x : N | |(Φ x).fst| ≤ 9 / 10 * (10 ^ 6 * Δ) + 3 * (Δ / 100)} ⊆
        {x : N | |(Φ x).fst| < 95 / 100 * (10 ^ 6 * Δ)} ∧
      ∀ᶠ i in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, |(Φ x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) →
        |(1 - u) * (Φ x).fst + u * (c i).coord (j i x)| ≤ 9 / 10 * (10 ^ 6 * Δ) →
        x ∈ {x : N | |(Φ x).fst| ≤ 9 / 10 * (10 ^ 6 * Δ) + 3 * (Δ / 100)} := by
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨V, -, -, hev⟩ := eventually_slimChart_model_embedding hr G hGnorm g hEnorm hmetric hK q j
    hexh hconv hdist hcover Φ hΔ hσ hσ1 hD α c hpt hU
  refine ⟨isCompact_splitting_cylinder Φ _, fun x hx => ?_, ?_⟩
  · change |(Φ x).fst| ≤ _ at hx
    change |(Φ x).fst| < _
    linarith
  · filter_upwards [hev] with i hi u hu x hx hFa
    have h := ((hi.1 x hx).2.2.2 u hu).2 hFa
    change |(Φ x).fst| ≤ _
    linarith

end DifferentialGeometry.Geometry.Collapse

end

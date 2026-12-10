module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceFlowScalarCurvatureRate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceFlowPotential
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceScalarRate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceGaugeLimitRoundMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceFlowMaximalTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.EquivariantRoundMetricLimit
public import DifferentialGeometry.Geometry.Metric.SurfaceModelChange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.EquivariantRoundMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceTracelessHessianDerivativeDecay

public section

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open Bundle Filter Topology Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem a5_decay_of_iii [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 2) {Tm : ℝ} (hTm : 0 < Tm)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 Tm hTm)) (hscal : ∀ x, 0 < S.scalar 0 x)
    (hmax : isMaximalAtTerminalTime (I := I) S 0 Tm)
    (hiii : ∀ (f : ℝ → C^∞⟮I, M; ℝ⟯)
      (_ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2)
        (Ioo 0 Tm ×ˢ univ))
      (_ : ∀ t ∈ Ioo 0 Tm, ∀ x,
        ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
      (a : ℝ → ℝ) (_ : ∀ t ∈ Ioo 0 Tm, ∀ x, HasDerivAt (fun s => f s x)
        (S.scalar t x + f t x / (flowExtinctionTime S - t) + a t) t)
      (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
      (_ : ∀ t ∈ Ioo 0 Tm, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
      (t₀ C₀ c : ℝ) (_ : t₀ ∈ Ioo 0 Tm) (_ : 0 < c)
      (_ : ∀ t ∈ Ico t₀ Tm, ∀ x,
        (flowExtinctionTime S - t) ^ 2 * normSq0S (S.metric t) x 2 (Mf t x) ≤
          C₀ * (flowExtinctionTime S - t) ^ c)
      (_ : ∀ q : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₀ Tm, ∀ x,
        normSq0S (S.metric t) x (4 + q)
            (iterCov (S.metric t) 4 (metricRm04 (S.metric t)) q x) ≤
          B * (flowExtinctionTime S - t) ^ (-(2 + q : ℝ))),
      ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ Tm, ∀ x,
        (flowExtinctionTime S - t) ^ (2 + q) *
            normSq0S (S.metric t) x (2 + q) (iterCov (S.metric t) 2 (Mf t) q x) ≤
          C * (flowExtinctionTime S - t) ^ γ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico 0 Tm, ∀ x,
      |S.scalar t x * (2 * (Tm - t)) - 2| ≤ C * (Tm - t) ^ δ :=
  a5_decay hdim hTm S hS hscal hmax (surfaceFlow_exists_potential_family hdim S hS hscal) hiii
    (fun f hf hfeq Mf hM _ ht₀ hdecay ψ hψ0 hψ hψc hψd _ hc hlow =>
      surfaceFlow_gauge_limit_round hdim S hS hscal
        (surfaceFlow_maximal_time_eq hdim hTm S hS hscal hmax) f hf hfeq Mf hM ht₀ hdecay ψ hψ0
        hψ hψc hψd hc hlow)

end DifferentialGeometry.Geometry

end

end

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2

theorem surfaceFlow_scalar_curvature_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 2) {Tm : ℝ} (hTm : 0 < Tm)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 Tm hTm)) (hscal : ∀ x, 0 < S.scalar 0 x)
    (hmax : isMaximalAtTerminalTime (I := I) S 0 Tm) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico 0 Tm, ∀ x,
      |S.scalar t x * (2 * (Tm - t)) - 2| ≤ C * (Tm - t) ^ δ :=
  a5_decay_of_iii hdim hTm S hS hscal hmax
    (fun f hf hfeq _ hft Mf hM _ _ _ ht₀ hc hdecay hshi =>
      surfaceFlow_tracelessHess_derivative_decay hdim S hS hscal f hf hfeq hft Mf hM ht₀ hc
        hdecay hshi)

theorem exists_isometryInvariant_roundMetric {N : Type*} [TopologicalSpace N]
    [ChartedSpace MM2 N] [IsManifold 𝓘(ℝ, MM2) ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N]
    (h : SmoothRiemannianMetric 𝓘(ℝ, MM2) N) (hscal : ∀ y, 0 < metricScalarAt h y) :
    ∃ h₁ : SmoothRiemannianMetric 𝓘(ℝ, MM2) N,
      (∀ (y : N) (X Y : TangentSpace 𝓘(ℝ, MM2) y),
        metricRm04StandardAt h₁ y X Y Y X =
          1 * (h₁.inner y X X * h₁.inner y Y Y - h₁.inner y X Y * h₁.inner y X Y)) ∧
      ∀ φ : N ≃ₘ⟮𝓘(ℝ, MM2), 𝓘(ℝ, MM2)⟯ N,
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h φ = h → DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h₁ φ = h₁ :=
  exists_isometryInvariant_roundMetric_of_a5
    (fun hTm S hS hscal hmax =>
      surfaceFlow_ha5_of_scalar_rate finrank_euclideanSpace_fin hTm S hS hscal
        (surfaceFlow_scalar_curvature_rate finrank_euclideanSpace_fin hTm S hS hscal hmax))
    h hscal

end DifferentialGeometry.Geometry

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Flow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceFlowExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceNormalizedScalarUpperBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.EquivariantRoundMetricLimit
public import DifferentialGeometry.Geometry.Metric.SurfaceModelChange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.EquivariantRoundMetric

public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

theorem surfaceFlow_maximal_time_eq (hdim : Module.finrank ℝ E = 2) {Tm : ℝ} (hTm : 0 < Tm)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 Tm hTm))
    (hscal : ∀ x, 0 < S.scalar 0 x) (hmax : isMaximalAtTerminalTime (I := I) S 0 Tm) :
    Tm = surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0) := by
  set Tst := surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0)
  have hle : Tm ≤ Tst := surfaceFlow_le_extinctionTime hTm S hS hdim hscal
  refine le_antisymm hle (not_lt.mp fun hlt => hmax ?_)
  obtain ⟨C, hC⟩ := surfaceFlow_normalized_scalar_upper hdim S hS hscal
  have hgap : 0 < Tst - Tm := sub_pos.mpr hlt
  refine surfaceFlow_extendsPastEndpoint_of_scalar_bounded hdim hTm S hS
    ⟨C / (2 * (Tst - Tm)), fun t ht x => ?_⟩
  have hpos : 0 < S.scalar t x := surfaceFlow_scalar_pos S hS hscal ht x
  have hmono : 2 * (Tst - Tm) ≤ 2 * (Tst - t) := by linarith [ht.2]
  rw [abs_of_pos hpos, le_div_iff₀ (by positivity)]
  calc S.scalar t x * (2 * (Tst - Tm)) ≤ S.scalar t x * (2 * (Tst - t)) :=
        mul_le_mul_of_nonneg_left hmono hpos.le
    _ ≤ C := hC t ht x

theorem exists_maximal_surfaceFlow (hdim : Module.finrank ℝ E = 2)
    (g0 : SmoothRiemannianMetric I M) (hscal : ∀ x, 0 < metricScalarAt g0 x) :
    ∃ Tm : ℝ, ∃ P : FlowTo (I := I) (M := M) g0 Tm,
      isMaximalAtTerminalTime (I := I) P.S 0 Tm ∧
        Tm = surfaceArea g0 / totalScalarCurvature g0 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hscalP : ∀ {T : ℝ} (P : FlowTo (I := I) (M := M) g0 T), ∀ x, 0 < P.S.scalar 0 x := by
    intro T P x
    change 0 < metricScalarAt (P.S.metric 0) x
    rw [P.start]
    exact hscal x
  have hbdd : BddAbove {T : ℝ | Nonempty (FlowTo (I := I) (M := M) g0 T)} := by
    refine ⟨surfaceArea g0 / totalScalarCurvature g0, fun T hT => ?_⟩
    obtain ⟨P⟩ := hT
    have h := surfaceFlow_le_extinctionTime P.time_pos P.S P.isSolution hdim (hscalP P)
    rwa [P.start] at h
  obtain ⟨Tm, P, hmax⟩ := exists_maximal_flowTo_of_bddAbove (I := I) g0 hbdd
  refine ⟨Tm, P, hmax, ?_⟩
  have h := surfaceFlow_maximal_time_eq hdim P.time_pos P.S P.isSolution (hscalP P) hmax
  rwa [P.start] at h

end DifferentialGeometry.Geometry

section SurfaceUniformization

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace MM2 N] [IsManifold 𝓘(ℝ, MM2) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

theorem exists_isometryInvariant_roundMetric_of_a5
    (ha5 : ∀ {Tm : ℝ} (hTm : 0 < Tm)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := surfaceModel) (M := N)),
      IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 Tm hTm) → (∀ x, 0 < S.scalar 0 x) →
      isMaximalAtTerminalTime (I := surfaceModel) S 0 Tm →
      (∃ t₀ < Tm, (∀ q : ℕ, ∃ C : ℝ, ∀ t (ht : t ∈ Ico t₀ Tm), ∀ z,
          metricCovDerivNorm q
            (scaleMetric (1 / (2 * (Tm - t))) ((fun hlt => one_div_pos.mpr (mul_pos two_pos (sub_pos.mpr hlt))) ht.2)
              (S.metric t)) (S.metric 0) z ≤ C) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ t (ht : t ∈ Ico t₀ Tm), ∀ x (v : TangentSpace surfaceModel x),
          c * (S.metric 0).inner x v v ≤
            (scaleMetric (1 / (2 * (Tm - t))) ((fun hlt => one_div_pos.mpr (mul_pos two_pos (sub_pos.mpr hlt))) ht.2)
              (S.metric t)).inner x v v) ∧
      ∃ t₀ < Tm, ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico t₀ Tm, ∀ x,
        |S.scalar t x * (2 * (Tm - t)) - 2| ≤ C * (Tm - t) ^ δ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, MM2) N) (hscal : ∀ y, 0 < metricScalarAt h y) :
    ∃ h₁ : SmoothRiemannianMetric 𝓘(ℝ, MM2) N,
      (∀ (y : N) (X Y : TangentSpace 𝓘(ℝ, MM2) y),
        metricRm04StandardAt h₁ y X Y Y X =
          1 * (h₁.inner y X X * h₁.inner y Y Y - h₁.inner y X Y * h₁.inner y X Y)) ∧
      ∀ φ : N ≃ₘ⟮𝓘(ℝ, MM2), 𝓘(ℝ, MM2)⟯ N,
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h φ = h → DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h₁ φ = h₁ := by
  have hdim : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ E2) := ⟨by rw [hdim]; norm_num⟩
  have : NeZero (Module.finrank ℝ MM2) := ⟨by simp⟩
  have hscal' : ∀ x, 0 < metricScalarAt
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h (toSurfaceModel N).symm) x := fun x =>
    lt_of_lt_of_eq (hscal x) (toSurfaceModel_scalar h x).symm
  obtain ⟨Tm, P, hmax, -⟩ := exists_maximal_surfaceFlow (I := surfaceModel) hdim _ hscal'
  have hscalP : ∀ x, 0 < P.S.scalar 0 x := by
    intro x
    change 0 < metricScalarAt (P.S.metric 0) x
    rw [P.start]
    exact hscal' x
  obtain ⟨hfixed, hdecay⟩ := ha5 P.time_pos P.S P.isSolution hscalP hmax
  obtain ⟨τ, hlim', hτ0, hτT, hconv', hround'⟩ :=
    surfaceFlow_limit_round_of_a5 hdim P.time_pos P.S hfixed hdecay
  let Φ := toSurfaceModel N
  let g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, MM2) N := fun t =>
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (P.S.metric t) Φ
  have hinner : ∀ t x (u v : TangentSpace 𝓘(ℝ, MM2) x), (g t).inner x u v =
      (P.S.metric t).inner (Φ x) (mfderiv 𝓘(ℝ, MM2) surfaceModel Φ x u)
        (mfderiv 𝓘(ℝ, MM2) surfaceModel Φ x v) := fun t x u v =>
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner _ _ x u v
  have hg0 : g 0 = h := by
    change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (P.S.metric 0) Φ = h
    rw [P.start]
    exact pullback_toSurfaceModel_metric h
  have hjoint' := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun t => P.S.metric t) (Ico 0 Tm) P.joint
  have hjoint := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on g (Ico 0 Tm)
    (fun x₀ i j => DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback (fun t => P.S.metric t)
      (Ico 0 Tm) hjoint' g Φ Φ.contMDiff (fun t _ x u v => hinner t x u v) x₀ i j)
  have hpde : ∀ t ∈ Ico 0 Tm, ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, MM2) x),
      HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w)
        (Ici 0) t := by
    intro t ht x v w
    have hp := P.pde t ht (Φ x) (mfderiv 𝓘(ℝ, MM2) surfaceModel Φ x v)
      (mfderiv 𝓘(ℝ, MM2) surfaceModel Φ x w)
    have hric : ricciTensor (g t) x v w = ricciTensor (P.S.metric t) (Φ x)
        (mfderiv 𝓘(ℝ, MM2) surfaceModel Φ x v) (mfderiv 𝓘(ℝ, MM2) surfaceModel Φ x w) :=
      DifferentialGeometry.Geometry.Metric.Convergence.Naturality.ricciTensor_cross _ Φ x v w
    rw [hric]
    simp only [hinner]
    exact hp
  let hlim := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross hlim' Φ
  have hconv : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, MM2) x),
      Tendsto (fun k => 1 / (2 * (Tm - τ k)) * (g (τ k)).inner x v w) atTop
        (𝓝 (hlim.inner x v w)) := by
    intro x v w
    simp only [hinner, hlim, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact hconv' (Φ x) _ _
  have hround : ∀ (y : N) (X Y : TangentSpace 𝓘(ℝ, MM2) y),
      metricRm04StandardAt hlim y X Y Y X =
        1 * (hlim.inner y X X * hlim.inner y Y Y - hlim.inner y X Y * hlim.inner y X Y) := by
    intro y X Y
    rw [metricRm04Standard_pullbackCross, hround']
    simp only [hlim, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  exact exists_isometryInvariant_roundMetric_of_rescaled_limit h P.time_pos g hg0 hjoint hpde
    τ hτ0 hτT _ hlim hconv hround

end DifferentialGeometry.Geometry

end
end SurfaceUniformization

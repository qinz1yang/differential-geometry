module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialLocalCurvatureDerivativeBound
public import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWindowVolume
public import DifferentialGeometry.Geometry.Neck.StandardCapWindowRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowMetricGeometry
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic

public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

theorem initial_curvature_norm_le_of_metric_bound
    {D : ℝ}
    (L : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D))
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (StaticCap.standardCapWindow D))
    (hzero : L.metric 0 = g₀) (j : ℕ) (x : StaticCap.standardCapWindow D) {C : ℝ}
    (hb : Real.sqrt (normSq0S g₀ x (4 + j) (Convergence.CovariantDerivative.iterCov g₀ 4 (metricRm04 g₀) j x)) ≤ C) :
    nablaKRm04NormSqIntrinsic L j 0 x ≤ C ^ 2 := by
  rw [← DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq,hzero]
  unfold curvDerivNormSq
  rw [curvCovDeriv_normSq_eq]
  exact (Real.sqrt_le_iff).mp hb |>.2

theorem exists_uniform_window_flow_curvature_derivative_bound_of_local_curvature_bounded_horizon
    (N : ℕ) (ρ T K : ℝ) (hρ : 0 < ρ) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
        {m : ℕ} {ζ : ℝ} (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      ζ ≤ 1/2 → N+2 ≤ m → ρ < D →
      ∀ (J : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
        IsSolutionOn L J → L.metric 0 = w.windowMetric →
        (∀ (p : StaticCap.standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × StaticCap.standardCapWindow D =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (L.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ ρ →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ j ≤ N, ∀ t ∈ Icc 0 θ, ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ ρ/32 →
          nablaKRm04NormSqIntrinsic L j t x ≤ B := by
  classical
  choose A hA hinit using exists_uniform_window_curvature_derivative_bounds
  obtain ⟨B,hB,hbound⟩ :=
    exists_uniform_initial_curvature_derivative_bound_on_compact_ball_of_open_regular_interval
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) N T (ρ/4) K (by positivity) (fun j => (A j)^2)
    (fun _ _ _ => sq_nonneg _)
  refine ⟨B,hB,?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A₀ hA₀ D m ζ w hζ hm hρD
    J θ hθ hθT hslab hreg L hL hzero hgram hcurv j hj t ht x hx
  obtain ⟨p,hp,hcompact,hcapture,hinner⟩ :=
    CanonicalStaticInsertionWitness.exists_window_intrinsic_ball_control w hζ hρ hρD
  have hcompactL : IsCompact {y : StaticCap.standardCapWindow D |
      riemannianEDistOf (L.metric 0) p y ≤ ENNReal.ofReal (ρ/4)} := by
    rwa [hzero]
  have houter (y : StaticCap.standardCapWindow D)
      (hy : riemannianEDistOf (L.metric 0) p y ≤ ENNReal.ofReal (ρ/4)) :
      ‖y.val‖ ≤ ρ := by
    rw [hzero] at hy
    exact hcapture hy
  apply hbound (StaticCap.standardCapWindow D) J L θ hθ hθT hL hslab hreg hgram p hcompactL
    (fun s hs y hy => hcurv s hs y (houter y hy))
    (fun k hk hkN y hy => initial_curvature_norm_le_of_metric_bound L w.windowMetric
      hzero k y (hinit k w hζ (by omega) y ((houter y hy).trans_lt hρD))) j hj t ht x
  rw [hzero]
  have hb := hinner x hx
  simpa only [div_div,show (4:ℝ)*2=8 by norm_num] using hb

end DifferentialGeometry.RicciFlow.Surgery.StandardCap

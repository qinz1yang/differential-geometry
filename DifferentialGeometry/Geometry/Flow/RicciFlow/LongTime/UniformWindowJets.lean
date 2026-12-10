module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.LocalWindowCurvatureHorizon
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section


set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

section Ball

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
  {m : ℕ} {ε : ℝ}

theorem window_intrinsic_ball_isCompact_and_subset_norm
    (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε)
    (heps : ε ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (c : StaticCap.standardCapWindow D)
    (hc : ‖c.val‖ + ρ < D) :
    IsCompact {y : StaticCap.standardCapWindow D |
      riemannianEDistOf w.windowMetric c y ≤ ENNReal.ofReal (ρ / 4)} ∧
      {y : StaticCap.standardCapWindow D |
        riemannianEDistOf w.windowMetric c y ≤ ENNReal.ofReal (ρ / 4)} ⊆
        {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ ‖c.val‖ + ρ} := by
  have hid : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (@id (StaticCap.standardCapWindow D)) :=
    (Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel (StaticCap.standardCapWindow D) ∞).isLocalDiffeomorph
  have hnorm (x : StaticCap.standardCapWindow D)
      (hx : x.val ∈ riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric c.val ρ) :
      ‖x.val‖ ≤ ‖c.val‖ + ρ := by
    have h1 := StandardCap.radial_difference_le_edist c.val x.val
    have h2 : riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric c.val x.val ≤ ENNReal.ofReal ρ := hx
    have h3 := (ENNReal.ofReal_le_ofReal_iff hρ.le).mp (h1.trans h2)
    have h4 := (abs_le.mp h3).2
    linarith
  have hcpt : IsCompact (riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric c.val ρ) :=
    StandardCap.isCompact_metric_closedBall c.val ρ.toNNReal
  have hsource : riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric c.val ρ ⊆ StaticCap.standardCapWindow D := by
    intro x hx
    have hh := hnorm ⟨x, by
      change ‖x‖ < D + 1
      have hx' : ‖x‖ ≤ ‖c.val‖ + ρ := by
        have h1 := StandardCap.radial_difference_le_edist c.val x
        have h2 : riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric c.val x ≤ ENNReal.ofReal ρ := hx
        have h3 := (ENNReal.ofReal_le_ofReal_iff hρ.le).mp (h1.trans h2)
        have h4 := (abs_le.mp h3).2
        linarith
      linarith⟩ hx
    change ‖x‖ < D + 1
    linarith
  have hlow (x : StaticCap.standardCapWindow D)
      (hx : x.val ∈ riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric c.val ρ)
      (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
      DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤ (2 : ℝ)^2 * w.windowMetric.inner (id x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel id x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel id x v) := by
    rw [mfderiv_id]
    change DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤ 2^2 * w.windowMetric.inner x v v
    have hb := (w.window_inner_bounds heps ((hnorm x hx).trans_lt hc) v).1
    rw [standardCapMetric_eq_metric, SmoothRiemannianMetric.restrictOpen_inner] at hb
    have hn := metric_inner_self_nonneg w.windowMetric x v
    nlinarith
  have hcap := DifferentialGeometry.Geometry.Comparison.ball_subset_image_of_metric_lower_on_opens w.windowMetric DifferentialGeometry.Geometry.Neck.metric
    (StaticCap.standardCapWindow D) id hid injective_id c hρ (by norm_num : (0 : ℝ) < 2)
    hcpt hsource hlow
  refine ⟨?_, ?_⟩
  · exact DifferentialGeometry.Geometry.Comparison.isCompact_riemannianClosedBallOf_of_metric_lower_on_opens w.windowMetric
      DifferentialGeometry.Geometry.Neck.metric (StaticCap.standardCapWindow D) id hid injective_id c hρ
      (by norm_num : (0 : ℝ) < 2) (by linarith : ρ / 4 < ρ / 2) hcpt hsource hlow
  · intro y hy
    have hy' : y ∈ riemannianBallOf w.windowMetric (id c) (ρ / 2) :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ρ / 2)).mpr
        (by linarith))
    obtain ⟨z, hz, hzy⟩ := hcap hy'
    change z = y at hzy
    subst y
    exact hnorm z hz

end Ball

section Jets

theorem window_flow_curvature_derivative_bound_local (N : ℕ) (T K : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
        {m : ℕ} {ζ : ℝ} (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      ζ ≤ 1/2 → N+2 ≤ m →
      ∀ (J : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
        IsSolutionOn L J → L.metric 0 = w.windowMetric →
        (∀ (p : StaticCap.standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × StaticCap.standardCapWindow D =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (L.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet)) →
        ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ + 4 < D →
        (∀ t ∈ Icc 0 θ, ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ ‖x.val‖ + 4 →
          nablaKRm04NormSqIntrinsic L 0 t y ≤ K) →
        ∀ j ≤ N, ∀ t ∈ Icc 0 θ, nablaKRm04NormSqIntrinsic L j t x ≤ B := by
  classical
  choose A hA hinit using Surgery.StandardCap.exists_uniform_window_curvature_derivative_bounds
  obtain ⟨B,hB,hbound⟩ :=
    exists_uniform_initial_curvature_derivative_bound_on_compact_ball_of_open_regular_interval
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) N T (4/4) K (by norm_num) (fun j => (A j)^2)
    (fun _ _ _ => sq_nonneg _)
  refine ⟨B,hB,?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A₀ hA₀ D m ζ w hζ hm
    J θ hθ hθT hslab hreg L hL hzero hgram x hxD hcurv j hj t ht
  obtain ⟨hcompact, hsub⟩ := window_intrinsic_ball_isCompact_and_subset_norm w hζ (ρ := 4)
    (by norm_num) x hxD
  have hcompactL : IsCompact {y : StaticCap.standardCapWindow D |
      riemannianEDistOf (L.metric 0) x y ≤ ENNReal.ofReal (4/4)} := by
    rwa [hzero]
  have houter (y : StaticCap.standardCapWindow D)
      (hy : riemannianEDistOf (L.metric 0) x y ≤ ENNReal.ofReal (4/4)) :
      ‖y.val‖ ≤ ‖x.val‖ + 4 := by
    rw [hzero] at hy
    exact hsub hy
  apply hbound (StaticCap.standardCapWindow D) J L θ hθ hθT hL hslab hreg hgram x hcompactL
    (fun s hs y hy => hcurv s hs y (houter y hy))
    (fun k hk hkN y hy => Surgery.StandardCap.initial_curvature_norm_le_of_metric_bound L w.windowMetric
      hzero k y (hinit k w hζ (by omega) y ((houter y hy).trans_lt hxD))) j hj t ht x
  rw [riemannianEDistOf_self]
  exact zero_le
end Jets

end DifferentialGeometry.RicciFlow.LongTime

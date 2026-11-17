module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingEnclosure
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
public import DifferentialGeometry.Geometry.Metric.Splitting.Distance
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingFrame
public import DifferentialGeometry.Geometry.Metric.BallConnected
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric WithLp
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.ExactSplitting

namespace DifferentialGeometry.Geometry

section L2

variable {Y : Type*} [MetricSpace Y]

theorem abs_fst_sub_le_dist_withLp (u v : WithLp 2 (ℝ × Y)) : |u.fst - v.fst| ≤ dist u v := by
  simpa only [Real.dist_eq] using WithLp.dist_fst_le u v

end L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_unit_lt_mvfderiv_of_rank_one (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β L T σ r : ℝ}
    (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β) {η : M → ℝ}
    (h19 : ∀ x ∈ ball p L, ∀ x' ∈ ball p T, L < dist x x' →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x x') = x' →
      |mvfderiv (I := I) η x w - ((α.toFun x').fst - (α.toFun x).fst) / dist x x'| < σ)
    (hrL : r ≤ L) (hL3 : 3 * β < L) (hT : r + 2 * L + 3 * β < T)
    (hβ : r + 2 * L + 2 * β < β⁻¹) {x : M} (hx : x ∈ ball p r) :
    ∃ w : TangentSpace I x, g.inner x w w = 1 ∧
      (2 * L - 2 * β) / (2 * L + 3 * β) - σ < mvfderiv (I := I) η x w := by
  have hβ0 := α.error_pos
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_ball.mp hx).le
  have hxβ : x ∈ ball p β⁻¹ := _root_.Metric.ball_subset_ball (by linarith) hx
  set y : WithLp 2 (ℝ × Y) :=
    WithLp.toLp 2 ((α.toFun x).fst + 2 * L, (α.toFun x).snd) with hy
  have hyx : dist y (α.toFun x) ≤ 2 * L := by
    have h := dist_withLp_le_sqrt (u := y) (v := α.toFun x) (c := 2 * L) (D := 0)
      (by simp [hy, abs_of_pos (show 0 < 2 * L by linarith)]) (by simp [hy])
    rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)] at h
  have hxq : dist (α.toFun x) (WithLp.toLp 2 ((0 : ℝ), y₀)) ≤ dist x p + β := by
    have := α.radial_error x hxβ
    have := (abs_le.mp this).2
    linarith
  have hyq : dist y (WithLp.toLp 2 ((0 : ℝ), y₀)) < β⁻¹ - β := by
    have := dist_triangle y (α.toFun x) (WithLp.toLp 2 ((0 : ℝ), y₀))
    have := mem_ball.mp hx
    linarith
  obtain ⟨x', hx'β, hyx'⟩ := α.coverage_witness y hyq
  have hdistort := abs_le.mp (α.distortion x hxβ x' hx'β)
  have hfst : |y.fst - (α.toFun x').fst| ≤ dist y (α.toFun x') := abs_fst_sub_le_dist_withLp _ _
  have hyfst : y.fst = (α.toFun x).fst + 2 * L := by simp [hy]
  rw [hyfst] at hfst
  have hnum : 2 * L - 2 * β ≤ (α.toFun x').fst - (α.toFun x).fst := by
    linarith [(abs_le.mp (hfst.trans hyx'.le)).2]
  have hαα : dist (α.toFun x) (α.toFun x') ≤ 2 * L + 2 * β := by
    have := dist_triangle (α.toFun x) y (α.toFun x')
    rw [dist_comm] at hyx
    linarith
  have hαα' : 2 * L - 2 * β ≤ dist (α.toFun x) (α.toFun x') := by
    have := abs_fst_sub_le_dist_withLp (α.toFun x') (α.toFun x)
    rw [dist_comm] at this
    linarith [le_abs_self ((α.toFun x').fst - (α.toFun x).fst)]
  have hdup : dist x x' ≤ 2 * L + 3 * β := by linarith [hdistort.2]
  have hdlo : L < dist x x' := by linarith [hdistort.1]
  have hx'T : x' ∈ ball p T := by
    rw [mem_ball]
    have := dist_triangle x' x p
    rw [dist_comm x' x] at this
    linarith [mem_ball.mp hx]
  have hdpos : 0 < dist x x' := by linarith
  obtain ⟨w, hw, hwend⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm x x'
    (by rw [DifferentialGeometry.Geometry.Collapse.riemannianEDist_toReal_eq_dist_of_isRiemannian]; exact hdpos)
  rw [DifferentialGeometry.Geometry.Collapse.riemannianEDist_toReal_eq_dist_of_isRiemannian] at hwend
  have h := h19 x (_root_.Metric.ball_subset_ball hrL hx) x' hx'T hdlo w hw hwend
  refine ⟨w, hw, ?_⟩
  have hratio : (2 * L - 2 * β) / (2 * L + 3 * β) ≤
      ((α.toFun x').fst - (α.toFun x).fst) / dist x x' := by
    calc (2 * L - 2 * β) / (2 * L + 3 * β) ≤ (2 * L - 2 * β) / dist x x' := by
          gcongr
          linarith
      _ ≤ ((α.toFun x').fst - (α.toFun x).fst) / dist x x' := by gcongr
  linarith [(abs_lt.mp h).1]

section Splitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [CompleteSpace N] {r : ℕ∞} {W : Type*} [MetricSpace W]

theorem mvfderiv_splitting_fst_vertical
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {ℓ : ℝ} (hℓ : 0 < ℓ) (V : ∀ x : N, TangentSpace I x)
    (hVdir : ∀ x, G.finiteMinimizingDirectionsTo
      {Φ.symm (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))} x = {V x}) (x : N) :
    mvfderiv I (fun y => (Φ y).fst) x (V x) = 1 := by
  obtain ⟨w, hw1, hdw, hline⟩ := exists_unit_line_expMap_forall G hr hnorm Φ x
    (u := (1 : ℝ)) (by simp)
  have hmem : (w : TangentSpace I x) ∈ G.finiteMinimizingDirectionsTo
      {Φ.symm (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))} x := by
    refine ⟨hw1, ?_⟩
    rw [infDist_singleton, DifferentialGeometry.Geometry.Collapse.dist_splitting_shift Φ x hℓ.le]
    erw [hline ℓ hℓ.le]
    rw [smul_eq_mul, mul_one]
    exact mem_singleton _
  rw [hVdir x] at hmem
  have hwV : (w : TangentSpace I x) = V x := hmem
  rw [← hwV]
  exact hdw

end Splitting

end DifferentialGeometry.Geometry

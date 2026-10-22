import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SoulNormalFlowMap
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CurvatureScale
import DifferentialGeometry.Geometry.Collapse.RescaledLimits.PointedLimit
import DifferentialGeometry.Geometry.Metric.Pullback.TransportedCarrier
import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectionalCarrier
import DifferentialGeometry.Geometry.Thurston.Atlas

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

section Soul

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_soul_strict_outward_tube_of_finrank_three [NoncompactSpace M]
    (hdim3 : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex g S ∧ relBoundary I S = ∅ ∧
      maxSliceDim I S ≤ 2 ∧
      ∀ q : M, q ∉ S → ∃ v : TangentSpace I q, g.inner q v v = 1 ∧
        ∀ u : TangentSpace I q, g.inner q u u = 1 →
          intrinsicGeodesic g hEnorm q u (infDist q S) ∈ S → g.inner q v u < 0 := by
  obtain ⟨S, hconv, hB, hSne, hScomp, -, hdim, hstrict, -⟩ :=
    exists_soul_strict_outward_tube g hEnorm hsec p
  exact ⟨S, hSne, hScomp, hconv, hB, by omega, hstrict⟩

theorem exists_soul_normalFlow_calibrated [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
      let _ := embeddedSliceChartedSpace hS
      let a := normalBundlePrebundle g hEnorm hconv hB
      let _ := a.totalSpaceTopology
      let _ := a.toFiberBundle
      let _ := a.toVectorBundle
      ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
          (normalBundleFiber g S) ≃ₘ⟮
            (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
              𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
        (∀ s : S, e ⟨s, 0⟩ = s.1) ∧
        ∀ z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
            (normalBundleFiber g S),
          Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) ≤ ℓ →
            infDist (e z) S = Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1) := by
  obtain ⟨S, hconv, hB, -, -, -, -, -, V, ϕ, ℓ, hℓ, A₂, -, -, -, -, -, -, -, htube, e, -,
    hezero, hinner, -⟩ := exists_soul_normalFlow_map_data g hEnorm hsec p
  refine ⟨S, hconv, hB, ℓ, hℓ, e, hezero, fun z hz => ?_⟩
  obtain ⟨ε, hℓε, Φ, hsource, -, hΦ, hradius⟩ := htube
  have hzs : z ∈ Φ.source := by
    rw [hsource]
    exact lt_of_le_of_lt hz hℓε
  rw [hinner z hz, ← hΦ]
  exact (hradius z hzs).symm

end Soul

section Scale

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (TangentBundle I (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

theorem exists_pointed_limit_of_vanishing_ball_lower_bounds
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {L ε : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hε0 : ∀ i, 0 ≤ ε i)
    (hε : Tendsto ε atTop (𝓝 0))
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-ε i)) :
    ∃ (Y : Type) (m : MetricSpace Y),
      letI := m
      ∃ (q : Y) (φ : ℕ → ℕ), StrictMono φ ∧ CompleteSpace Y ∧ ProperSpace Y ∧
        @PointedGHConverges (fun i => X (φ i))
          (fun i => (mX (φ i)).rescale (1 : ℝ)⁻¹ (inv_pos.mpr one_pos)) Y m
          (fun i => p (φ i)) q ∧
        fourPointComparison 0 (univ : Set Y) := by
  obtain ⟨Hs, hHs, -, hball⟩ := exists_curvature_scale_of_ball_lower_bounds g p hL hε0 hε hsec
  obtain ⟨Y, m, q, φ, hφ, hY, hYp, hconv, -, hfour, -⟩ :=
    exists_rescaled_pointed_limit_of_sectional_buffer (ρ := fun _ => 1) (L := Hs) g hmetric p
      (fun _ => one_pos) hHs (fun i y hy => by
        simp only [mul_one] at hy ⊢
        exact hball i y hy)
  exact ⟨Y, m, q, φ, hφ, hY, hYp, hconv, hfour⟩

end Scale

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Topology

section Carrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ E HX} [IX.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

theorem TransportedCarrier.exists_smooth_sectional_nonneg (hdim : Module.finrank ℝ E = 3)
    {r : ℕ∞} (F : X ≃ₘ^r⟮IX, I⟯ N) (hr : 3 ≤ r) {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _))
    (hsec : ∀ (x : N) (v w : TangentSpace I x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric IX (TransportedCarrier F.toHomeomorph),
      Riemannian.SectionalBoundedBelow h 0 := by
  have hmr : (2 : WithTop ℕ∞) + 1 ≤ (r : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr hr
  exact MetricSmoothing.exists_smooth_sectional_nonneg_of_finite_metric_of_boundarylessManifold
    hdim le_rfl (TransportedCarrier.metric F g hn hmr)
    (TransportedCarrier.metric_sectionalCurvature_nonneg F g hn hmr hr le_rfl hn hsec)

end Carrier

section Classification

universe v

end Classification

end DifferentialGeometry.Geometry

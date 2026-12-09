module

public import DifferentialGeometry.Geometry.Comparison.BallCurvatureScale
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism

public section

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

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.Scalar
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Smoothness

public section

noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem isSolutionOn_of_joint_metric
    (D : Analysis.TimeInterval.RealTimeInterval) (hD : UniqueDiffOn ℝ D.carrier)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.carrier ×ˢ (Set.univ : Set M)))
    (hflow : ∀ t ∈ D.regular, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (I := I) (g t) x v w) D.carrier t) :
    IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) D := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hgram := DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn g D.carrier hg
  apply isSolutionOn_of_reg g (DifferentialGeometry.Geometry.Metric.Family.metricFamilySmoothOn_of_contMDiffOn D g hg)
  · intro t ht x v w
    exact (hflow t ht x v w).hasDerivAt (D.regular_mem_nhds ht)
  · exact DifferentialGeometry.Geometry.Curvature.scalarCont_of_joint g D.carrier hgram
  · exact scalarTime_of_joint g D.carrier hD hgram
  · exact (DifferentialGeometry.Geometry.Curvature.continuousOn_ricci_riemann_scalar_of_chartGram
      g D.carrier hgram).1
  · exact DifferentialGeometry.Geometry.Curvature.rm04Cont_of_joint g D.carrier hgram

end DifferentialGeometry.RicciFlow

end

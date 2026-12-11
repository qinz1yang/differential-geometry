module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Descent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ProductLine

public section

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (ModelProd H ℝ) N]
    [IsManifold (I.prod 𝓘(ℝ, ℝ)) ∞ N] [T2Space N]

theorem isSolutionOn_quotientProduct [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (f : M × ℝ → N)
    (hf : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ f)
    (hsurj : Function.Surjective f) (c : ℝ) (hc : 0 < c)
    (hD : UniqueDiffOn ℝ D.carrier) (hcarrier : D.carrier ⊆ D.regular)
    (hcompat : ∀ t : ℝ,
      metricFiberCompatible ((S.metric t).prod
        (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (c ^ 2) (pow_pos hc 2)
          (DifferentialGeometry.euclideanMetric (E := ℝ)))) f hf) :
    IsSolutionOn ({ metric := (fun t : ℝ =>
      descendedMetric ((S.metric t).prod
        (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (c ^ 2) (pow_pos hc 2)
          (DifferentialGeometry.euclideanMetric (E := ℝ)))) f hf hsurj (hcompat t)) } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I.prod 𝓘(ℝ, ℝ)) (M := N)) D := by
  let T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, ℝ)) (M := ℝ) :=
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (c ^ 2)
      (pow_pos hc 2) (DifferentialGeometry.euclideanMetric (E := ℝ)))
  let P : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) := S.prod T
  have hP : IsSolutionOn P D :=
    isSolutionOn_prod_scaleMetric_euclideanMetric S hS (c ^ 2) (pow_pos hc 2)
  have hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ)))
      ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (M × ℝ) => (⟨p.2, (P.metric p.1).inner p.2⟩ :
        TotalSpace ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)
          (fun x => TangentSpace (I.prod 𝓘(ℝ, ℝ)) x →L[ℝ]
            TangentSpace (I.prod 𝓘(ℝ, ℝ)) x →L[ℝ] ℝ)))
      (D.carrier ×ˢ univ) := by
    intro p hp
    exact (hP.smoothMetric.metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds (hcarrier hp.1))).contMDiffWithinAt
  exact isSolutionOn_descendedMetric P hP f hf hsurj hD hjoint hcompat

end DifferentialGeometry.RicciFlow

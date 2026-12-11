module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Manifold DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem continuous_ricci_inner_of_smooth_metricFamily
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn S D) {J : Set ℝ}
    (hJ : J ⊆ D.carrier) :
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle I M =>
      ricciTensor (S.metric q.1.1) q.2.proj q.2.2 q.2.2) ∧
    Continuous (fun q : {r : ℝ // r ∈ J} × TangentBundle I M =>
      (S.metric q.1.1).inner q.2.proj q.2.2 q.2.2) := by
  refine ⟨?_, ?_⟩
  · have hric := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M) hS.ricciCont hJ
    have h := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamily_quadCont (I := I) (M := M) hric
    refine h.congr (fun q => ?_)
    have hv : (fun _ : Fin 2 => q.2.2) = vec2 q.2.2 q.2.2 := by
      funext i
      simp [vec2]
    have h1 : tensorQuadraticForm (I := I) (M := M) (S.ricci q.1.1 q.2.proj) q.2.2 =
        S.ricciAt q.1.1 q.2.proj (vec2 q.2.2 q.2.2) := by
      unfold tensorQuadraticForm
      rw [hv]
      rfl
    rw [h1]
    exact metricRicciAt_apply_eq_ricciTensor (S.metric q.1.1) q.2.proj q.2.2 q.2.2
  · exact DifferentialGeometry.Geometry.Metric.Family.metricTimeBundleQuad_cont_of_metricFamilySmoothOn (I := I) (M := M)
      (D := D) (K := J) _ hS.smoothMetric hJ

end DifferentialGeometry.RicciFlow

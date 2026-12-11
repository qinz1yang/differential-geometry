module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonScalarCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructure

public section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact RealizedFiniteHorn.metricSpace
  RealizedFiniteHorn.charted RealizedFiniteHorn.smooth RealizedFiniteHorn.sigmaCompact
  DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ambientMetric

theorem RealizedFiniteHorn.scalar_tendsto {X : Compactness.Foundations.FlowSequence.{u}}
    (H : RealizedFiniteHorn X) (x : H.space) :
    Tendsto (fun i => metricScalarAt ((X.term (H.subseq i)).S.metric 0) (H.maps i x))
      atTop (nhds (metricScalarAt H.metric x)) := by
  let _ : LocallyCompactSpace H.space := ChartedSpace.locallyCompactSpace ThreeSpace H.space
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨U, hUK, hUopen, hxU⟩ := mem_nhds_iff.1 hxK
  let V : TopologicalSpace.Opens H.space := ⟨U, hUopen⟩
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.tendsto_metricScalarAt_of_comparisons (fun _ => H.metric)
    (fun i _ => (X.term (H.subseq i)).S.metric 0) H.maps V
    (s := 0) (times := {0}) (by simp) (order := 2) le_rfl hxU
  · filter_upwards [H.convergence K hK 2 1 one_pos] with i hi
    exact hUK.trans hi.1
  · intro δ hδ
    filter_upwards [H.convergence K hK 2 δ hδ] with i hi
    exact hi.2.map fun C => C.mono hUK le_rfl le_rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

theorem RealizedFiniteHorn.exists_center_scalar_threshold
    {X : Compactness.Foundations.FlowSequence.{u}} (H : RealizedFiniteHorn X) (x : ℕ → H.space)
    (hQ : ∀ n, 0 < metricScalarAt H.metric (x n)) (error : ℕ → ℝ)
    (herror : ∀ n, 0 < error n) :
    ∃ threshold : ℕ → ℕ, ∀ n j, threshold n ≤ j →
      |metricScalarAt ((X.term (H.subseq j)).S.metric 0) (H.maps j (x n)) /
        metricScalarAt H.metric (x n) - 1| < error n := by
  have hconv (n : ℕ) : Tendsto
      (fun j => metricScalarAt ((X.term (H.subseq j)).S.metric 0) (H.maps j (x n)) /
        metricScalarAt H.metric (x n)) atTop (𝓝 1) := by
    simpa only [div_self (hQ n).ne'] using (H.scalar_tendsto (x n)).div_const
      (metricScalarAt H.metric (x n))
  have hbound : ∀ n, ∃ threshold : ℕ, ∀ j, threshold ≤ j →
      |metricScalarAt ((X.term (H.subseq j)).S.metric 0) (H.maps j (x n)) /
        metricScalarAt H.metric (x n) - 1| < error n := by
    intro n
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hconv n) (error n) (herror n)
    exact ⟨N, fun j hj => by simpa only [Real.dist_eq] using hN j hj⟩
  choose threshold hthreshold using hbound
  exact ⟨threshold, hthreshold⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.VariableIntervals
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Compactness.Limits


open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def ConvergesOn {X : Foundations.FlowSequence.{u}} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (D : Analysis.TimeInterval.RealTimeInterval) : Prop :=
  ∀ K : Set P.M, IsCompact K → ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D.carrier →
    ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in Filter.atTop,
      Set.Icc a b ⊆ (X.interval (f i)).carrier ∧
      K ⊆ (F.partialDiffeomorph i).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => S.metric s)
        (fun s => (X.term (f i)).S.metric s) (F.partialDiffeomorph i)
        K (Set.Icc a b) order eps)

theorem convergesOn_of_eventually_metricComparisonOn {X : Foundations.FlowSequence.{u}}
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.atTime 0) P f)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M))
    (hwindow : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D.carrier →
      ∀ᶠ i in Filter.atTop, Set.Icc a b ⊆ (X.interval (f i)).carrier)
    (hcomparison : ∀ K : Set P.M, IsCompact K → ∀ a b : ℝ, a ≤ b →
      Set.Icc a b ⊆ D.carrier → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps →
        ∀ᶠ i in Filter.atTop,
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => S.metric s)
            (fun s => (X.term (f i)).S.metric s) (F.partialDiffeomorph i)
            K (Set.Icc a b) order eps)) :
    ConvergesOn F S D := by
  intro K hK a b hab hsub order eps heps
  obtain ⟨k₀, hk₀⟩ := F.source_subset hK
  filter_upwards [hwindow a b hab hsub,
    hcomparison K hK a b hab hsub order eps heps,
    Filter.eventually_ge_atTop k₀] with i hw hc hi
  exact ⟨hw, hk₀ i hi, hc⟩

end DifferentialGeometry.RicciFlow.Compactness.Limits

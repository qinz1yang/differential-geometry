module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.VariableIntervals
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.CheegerGromovCompactness

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def ConvergesOn {X : FlowSequence.{u}} {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    {D : RealTimeInterval} (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) D) : Prop :=
  ∀ K : Set P.M, IsCompact K → ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D.carrier →
    ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in Filter.atTop,
      Set.Icc a b ⊆ (X.interval (f i)).carrier ∧
      K ⊆ (F.partialDiffeomorph i).source ∧
      Nonempty (Geometry.Metric.Comparison.MetricComparisonOn (fun s => S.base.metric s)
        (fun s => (X.term (f i)).S.base.metric s) (F.partialDiffeomorph i)
        K (Set.Icc a b) order eps)

theorem convergesOn_of_eventually_metricComparisonOn {X : FlowSequence.{u}}
    {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel) (X.atTime 0) P f)
    {D : RealTimeInterval} (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) D)
    (hwindow : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D.carrier →
      ∀ᶠ i in Filter.atTop, Set.Icc a b ⊆ (X.interval (f i)).carrier)
    (hcomparison : ∀ K : Set P.M, IsCompact K → ∀ a b : ℝ, a ≤ b →
      Set.Icc a b ⊆ D.carrier → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps →
        ∀ᶠ i in Filter.atTop,
          Nonempty (Geometry.Metric.Comparison.MetricComparisonOn (fun s => S.base.metric s)
            (fun s => (X.term (f i)).S.base.metric s) (F.partialDiffeomorph i)
            K (Set.Icc a b) order eps)) :
    ConvergesOn F S := by
  intro K hK a b hab hsub order eps heps
  obtain ⟨k₀, hk₀⟩ := F.source_subset hK
  filter_upwards [hwindow a b hab hsub,
    hcomparison K hK a b hab hsub order eps heps,
    Filter.eventually_ge_atTop k₀] with i hw hc hi
  exact ⟨hw, hk₀ i hi, hc⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

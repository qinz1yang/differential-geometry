module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowMetricExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageLift

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem canonicalWitness_transport {S S' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (hS : S = S')
    {m : S.Metric} {m' : S'.Metric} (hm : HEq m m') {c ε C1 C2 : ℝ}
    (h : ∀ x : S.Carrier, c < metricScalarAt m x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness m ε C1 C2 x, W.capTubeHasNeckChart ε) :
    ∀ x : S'.Carrier, c < metricScalarAt m' x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness m' ε C1 C2 x, W.capTubeHasNeckChart ε := by
  subst hS
  obtain rfl := eq_of_heq hm
  exact h

theorem historyCanonicalSupply_of_canonical {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ)
    (h : CanonicalSupply F ρ ε C1 C2) : HistoryCanonicalSupply F ρ ε C1 C2 := by
  intro n t x hx
  exact canonicalWitness_transport (DifferentialGeometry.RicciFlow.LongTime.postStage_eq_stageAt_tower F n t)
    (DifferentialGeometry.RicciFlow.LongTime.postMetric_heq_stageMetric_tower F n t) (h t t.2.1) x hx

theorem canonicalSupply_iff_history {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 : ℝ} :
    CanonicalSupply F ρ ε C1 C2 ↔ HistoryCanonicalSupply F ρ ε C1 C2 :=
  ⟨historyCanonicalSupply_of_canonical F ρ ε C1 C2,
    canonicalSupply_of_history F ρ ε C1 C2⟩

end DifferentialGeometry.RicciFlow.LongTime

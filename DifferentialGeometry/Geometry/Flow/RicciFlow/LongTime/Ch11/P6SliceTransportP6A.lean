import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SurgerySuppliesC11S
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PostStageGeneralST
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalTimeControlPointSelection

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Set
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem canonicalWitness_transport_P6A {S S' : OrientedThreeStage.{u}} (hS : S = S')
    {m : S.Metric} {m' : S'.Metric} (hm : HEq m m') {c ε C1 C2 : ℝ}
    (h : ∀ x : S.Carrier, c < metricScalarAt m x →
      ∃ W : SpatialCanonicalWitness m ε C1 C2 x, W.capTubeHasNeckChart ε) :
    ∀ x : S'.Carrier, c < metricScalarAt m' x →
      ∃ W : SpatialCanonicalWitness m' ε C1 C2 x, W.capTubeHasNeckChart ε := by
  subst hS
  obtain rfl := eq_of_heq hm
  exact h

theorem historyCanonicalSupply_of_canonical_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ)
    (h : CanonicalSupply_C11S F ρ ε C1 C2) : HistoryCanonicalSupply_C11S F ρ ε C1 C2 := by
  intro n t x hx
  exact canonicalWitness_transport_P6A (DifferentialGeometry.RicciFlow.LongTime.postStage_eq_stageAt_tower_ST F n t)
    (DifferentialGeometry.RicciFlow.LongTime.postMetric_heq_stageMetric_tower_ST F n t) (h t t.2.1) x hx

theorem canonicalSupply_iff_history_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 : ℝ} :
    CanonicalSupply_C11S F ρ ε C1 C2 ↔ HistoryCanonicalSupply_C11S F ρ ε C1 C2 :=
  ⟨historyCanonicalSupply_of_canonical_P6A F ρ ε C1 C2,
    canonicalSupply_of_history_C11S F ρ ε C1 C2⟩

end DifferentialGeometry.RicciFlow.LongTime

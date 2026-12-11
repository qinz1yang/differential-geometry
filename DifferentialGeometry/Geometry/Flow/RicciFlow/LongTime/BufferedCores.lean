module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistentHyperbolicCores

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

structure BufferedPersistentCores
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    extends PersistentHyperbolicCores F K where
  buffer_domain :
    ∀ i t, start ≤ t →
      riemannianBallOf (model i).metric (model i).basepoint
        (2 * (accuracy t)⁻¹) ⊆ domain i t
  buffer_error :
    ∀ i t (ht : start ≤ t),
      let h := (model i).metric
      let error := fun p : (model i).Carrier =>
        ((continuousMultilinearCurryFin1 ℝ
            (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
          ((t⁻¹ : ℝ) •
              localPullInner (postMetric F.observation t)
                (map i t ht) p
            - h.inner p)).uncurryLeft
      ∀ k : ℕ, k ≤ max K ⌈(accuracy t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf h (model i).basepoint
          (2 * (accuracy t)⁻¹),
          tensor0SFiberNorm h p (2 + k)
            (iteratedMetricCovariantDerivative h 2 error k p)
              < accuracy t

def BufferedPersistentCores.toCores
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    (B : BufferedPersistentCores F K) :
    PersistentHyperbolicCores F K :=
  B.toPersistentHyperbolicCores

theorem eventually_accuracy_inv_large {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K) (N : ℝ) :
    ∃ T₀ : ℝ, B.start ≤ T₀ ∧ ∀ t, T₀ ≤ t → N ≤ (B.accuracy t)⁻¹ := by
  obtain ⟨T, hT⟩ := B.accuracy_decay (1 / (max N 1)) (by positivity)
  refine ⟨max B.start T, le_max_left _ _, fun t ht => ?_⟩
  have h1 := hT t ((le_max_right _ _).trans ht)
  have hp := B.accuracy_pos t ((le_max_left _ _).trans ht)
  have hm : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have : max N 1 < (B.accuracy t)⁻¹ := by
    rw [lt_inv_comm₀ hm hp]
    simpa [one_div] using h1
  exact (le_max_left _ _).trans this.le

end DifferentialGeometry.RicciFlow.LongTime

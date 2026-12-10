module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Hyperbolic.Stability

public section

set_option autoImplicit false
noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeHyperbolicModel

universe u v

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem endCount_form
    (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) {η : ℝ} (hη : 0 < η) :
    letI : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
    letI : PseudoMetricSpace H.Carrier := H.metric.toPseudoMetricSpace
    letI : MetricSpace H.Carrier := MetricSpace.ofT0PseudoMetricSpace H.Carrier
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
      ∀ (H' : FiniteVolumeHyperbolicModel.{v}),
        DifferentialGeometry.Topology.Ends.endCount H.Carrier ≤ DifferentialGeometry.Topology.Ends.endCount H'.Carrier →
        ∀ (Ω : Set H.Carrier) (f : Ω → H'.Carrier),
          isMetricApproximationOnBall f H.metric H'.metric o ξ⁻¹ (n + 1) ξ →
          letI : TopologicalSpace.MetrizableSpace H'.Carrier :=
            Manifold.metrizableSpace (𝓡 3) H'.Carrier
          letI : PseudoMetricSpace H'.Carrier := H'.metric.toPseudoMetricSpace
          letI : MetricSpace H'.Carrier := MetricSpace.ofT0PseudoMetricSpace H'.Carrier
          ∃ e : H.Carrier ≃ᵢ H'.Carrier,
            sSup ((fun p : Ω => dist (e p) (f p)) ''
              (Subtype.val ⁻¹' Metric.closedBall o η⁻¹)) < η := by
  let _ : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
  let _ : PseudoMetricSpace H.Carrier := H.metric.toPseudoMetricSpace
  let _ : MetricSpace H.Carrier := MetricSpace.ofT0PseudoMetricSpace H.Carrier
  obtain ⟨ξ, hξ, n, hn, hr, hclose⟩ :=
    hyperbolic_stability_of_cusp_count_le.{u, v} H.metric H.complete H.finite_volume
      (curvature_identity H) o hη
  refine ⟨ξ, hξ, n, hn, hr, ?_⟩
  intro H' hends Ω f hf
  exact hclose H'.Carrier H'.metric H'.complete H'.finite_volume
    (curvature_identity H') hends Ω f hf

end DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeHyperbolicModel

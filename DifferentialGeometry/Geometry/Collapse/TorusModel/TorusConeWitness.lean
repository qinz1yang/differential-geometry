module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusConeAtScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set _root_.Metric DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

theorem torusMetric_radialConeWitness (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {f D : ℝ} (hf0 : 0 < f)
    (hf : ∀ i, f ≤ Λ.L i) (hD : Metric.diam (univ : Set (DifferentialGeometry.FlatTorus.Tor Λ)) ≤ D) (K : ℕ)
    {Λ' w ε e T V δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e) (he1 : e < 1 / 40)
    (hδ : 0 < δ) (hδ2 : δ < radialSmoothingConeError (ε / 4)) (hT : 0 < T) (hTV : T ≤ V)
    (hV : 4 * T * D ≤ δ ^ 2 * f * V) :
    radialConeWitness (DifferentialGeometry.FlatTorus.torMetric Λ) K Λ' w ε e T V δ := by
  intro p r hr _
  by_cases hsmall : T * r ≤ δ * (f / 4)
  · exact ⟨T, ⟨le_rfl, hTV⟩, hT, torAtSmall Λ hf0 hf K hε hε1 he he1 hδ hδ2 p hr hT hsmall⟩
  · have hVpos : 0 < V := hT.trans_le hTV
    have hlt : δ * (f / 4) < T * r := not_le.mp hsmall
    have hDle : D ≤ δ * (V * r) := by
      have h1 : δ ^ 2 * f * V < 4 * T * (δ * (V * r)) := by
        have h2 : δ * f < 4 * (T * r) := by linarith
        have h3 : 0 < δ * V := mul_pos hδ hVpos
        nlinarith
      have h4 : 4 * T * D < 4 * T * (δ * (V * r)) := lt_of_le_of_lt hV h1
      have h5 : 0 < 4 * T := by positivity
      exact (mul_lt_mul_iff_right₀ h5 |>.mp h4).le
    exact ⟨V, ⟨hTV, le_rfl⟩, hVpos,
      torAtBig Λ K hε hε1 he he1 hδ hδ2 p hr hVpos (hD.trans hDle)⟩

end DifferentialGeometry.Geometry.Collapse

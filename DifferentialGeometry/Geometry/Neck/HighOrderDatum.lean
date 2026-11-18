module

public import DifferentialGeometry.Geometry.Neck.OrderReduction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {δ : ℝ}

theorem exists_highOrder_of_heq_lowerOrder {x x' : M} {j K : ℕ} (hx : x = x')
    (Dh : normalizedDatum g x δ K) (hjK : j ≤ K) (d : normalizedDatum g x' δ j)
    (hd : HEq d (Dh.lowerOrder hjK)) :
    ∃ dH : normalizedDatum g x' δ K, dH.map = d.map ∧ dH.retainedSide = d.retainedSide := by
  subst hx
  cases eq_of_heq hd
  exact ⟨Dh, rfl, rfl⟩

end DifferentialGeometry.Geometry.Neck.normalizedDatum

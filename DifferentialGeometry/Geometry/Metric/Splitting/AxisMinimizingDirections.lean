module

public import DifferentialGeometry.Geometry.Comparison.Splitting.AxisDirections

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric Manifold
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Metric.Splitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem expMap_axisDirection_of_mem_finiteMinimizingDirectionsTo {N W : Type} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [CompleteSpace N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [MetricSpace W] {r : ℕ∞}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((r : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _)) (hr : 2 ≤ r)
    (hGnorm : ∀ (x : N) (w : TangentSpace 𝓘(ℝ, E3) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) (z₀ : W) (x : N) (v : TangentSpace 𝓘(ℝ, E3) x)
    (hv : v ∈ G.finiteMinimizingDirectionsTo (e ⁻¹' {p | p.snd = z₀}) x) :
    G.expMap (⟨x, infDist x (e ⁻¹' {p | p.snd = z₀}) • v⟩ : TangentBundle 𝓘(ℝ, E3) N) =
      e.symm (WithLp.toLp 2 ((e x).fst, z₀)) := by
  have hfst := expMap_axisDirection_fst_eq G hr hGnorm e z₀ x v hv
    (infDist x (e ⁻¹' {p | p.snd = z₀})) ⟨infDist_nonneg, le_rfl⟩
  have hsnd : (e (G.expMap (⟨x, infDist x (e ⁻¹' {p | p.snd = z₀}) • v⟩ :
      TangentBundle 𝓘(ℝ, E3) N))).snd = z₀ := hv.2
  apply e.injective
  rw [e.apply_symm_apply]
  exact congrArg (WithLp.toLp 2) (Prod.ext hfst hsnd)

end DifferentialGeometry.Geometry.Metric.Splitting

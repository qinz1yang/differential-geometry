module

public import DifferentialGeometry.Geometry.Metric.Splitting.ProductDistance

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Splitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E H M F Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace Y] [NeZero (Module.finrank ℝ E)] {r : ℕ∞}

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ, F)) IZ

theorem splittingProductMetric_dist_eq
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := splittingFactorChartedSpace g hr hnorm e
    letI := splittingFactor_isManifold_one g hr hnorm e
    letI : RiemannianBundle (TangentSpace IP : F × {x : M // (e x).fst = 0} → Type _) :=
      ⟨(splittingProductMetric g hr hnorm e).toRiemannianMetric⟩
    ∀ p q : F × {x : M // (e x).fst = 0},
      (riemannianEDist IP p q).toReal = Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2) := by
  let _ := splittingFactorChartedSpace g hr hnorm e
  let _ := splittingFactor_isManifold_one g hr hnorm e
  let _ : RiemannianBundle (TangentSpace IP : F × {x : M // (e x).fst = 0} → Type _) :=
    ⟨(splittingProductMetric g hr hnorm e).toRiemannianMetric⟩
  intro p q
  have h := WithLp.prod_dist_sq_eq_add_sq (toLp 2 p) (toLp 2 q)
  change dist (toLp 2 p) (toLp 2 q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 at h
  rw [splittingProductMetric_riemannianEDist g hr hnorm e p q, ← dist_edist, ← h,
    Real.sqrt_sq dist_nonneg]

end DifferentialGeometry.Geometry.Metric.Splitting

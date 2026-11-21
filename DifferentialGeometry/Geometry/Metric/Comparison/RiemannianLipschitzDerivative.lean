module

public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  [SigmaCompactSpace M]

theorem norm_mvfderiv_le_of_lipschitz_rescale {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {f : M → F}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (hlip : ∀ y ∈ U, ∀ z ∈ U, ‖f y - f z‖ ≤ L * (R⁻¹ * dist y z)) (u : TangentSpace I x) :
    ‖mvfderiv I f x u‖ ≤
      L * Real.sqrt ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x u u) := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have h := DifferentialGeometry.Geometry.Comparison.norm_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
    g hmetric hU hx hf (L := L * R⁻¹)
    (mul_nonneg hL hRi.le) (fun y hy z hz => by
      calc ‖f y - f z‖ ≤ L * (R⁻¹ * dist y z) := hlip y hy z hz
        _ = L * R⁻¹ * dist y z := by ring) u
  rw [sqrt_scaleMetric_inner g hR x u]
  calc ‖mvfderiv I f x u‖ ≤ L * R⁻¹ * Real.sqrt (g.inner x u u) := h
    _ = L * (R⁻¹ * Real.sqrt (g.inner x u u)) := by ring

end DifferentialGeometry

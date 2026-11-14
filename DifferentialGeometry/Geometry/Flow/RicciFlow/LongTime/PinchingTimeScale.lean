module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyCurvatureBound
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Pinching

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace FILL910
section StaticPinching
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
theorem _root_.DifferentialGeometry.RicciFlow.LongTime.sqrt_normSq_rm_le_of_pinching_at_time_scale (g : SmoothRiemannianMetric ThreeModel X) (x : X)
    {a₀ t u s b CR : ℝ} (ha₀ : 0 ≤ a₀) (ht : 0 < t) (hu : t / 2 ≤ u) (hs : 0 < s)
    (_hb : 0 < b) (hsb : s ≤ b * Real.sqrt t) (hCR : 0 ≤ CR)
    (hfixed : InFixedHamiltonIveyRegion g (a₀ + u) x)
    (hscalar : metricScalarAt g x ≤ CR / s ^ 2) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      2 * Real.sqrt 3 * (CR / 2 + max CR (2 * Real.exp 4 * b ^ 2)) / s ^ 2 :=
  sqrt_normSq_rm_le_of_pinching_and_scalar_bound g x (by simp [ThreeSpace]) ha₀ ht hu hs hsb hCR
    ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion g (a₀ + u) x).mp hfixed) hscalar
end StaticPinching
end FILL910

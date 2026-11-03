module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Comparison.Volume.RecenteredBall
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Collapse
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem ballVolume_recentre_far (g : SmoothRiemannianMetric ThreeModel M)
    (hg : RiemannianMetricComplete g) (p x : M)
    {r w s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ 17 * r / 32)
    (hx : x ∈ riemannianBallOf g p (15 * r / 32))
    (hsec : ∀ z ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g z (-(r ^ 2)⁻¹))
    (hvol : ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤ ballVolume g p (r / 4)) :
    ENNReal.ofReal (w / 10 * (2 / 17) ^ 3 * s ^ 3 / Real.exp (25 / 16)) ≤
      ballVolume g x s := by
  exact DifferentialGeometry.Geometry.Comparison.Volume.ballVolume_recenter_of_sectionalBoundedBelow
    g hg (by simp [ThreeSpace]) p x hr hs hsr hx hsec hvol

end DifferentialGeometry.RicciFlow.LongTime

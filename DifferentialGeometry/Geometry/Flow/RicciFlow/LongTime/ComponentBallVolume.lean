module

public import DifferentialGeometry.Geometry.Comparison.Volume.BallVolumeLowerBoundOfSectionalCurvature
public import DifferentialGeometry.Geometry.Comparison.Volume.RecenteredBall
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Restriction
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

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

theorem ballVolume_small_of_sec_component (g : SmoothRiemannianMetric ThreeModel M)
    (hg : RiemannianMetricComplete g) (p : M)
    {q w s R : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ z ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g z (-(q ^ 2)))
    (hvol : ENNReal.ofReal (w * R ^ 3) ≤ Geometry.Collapse.ballVolume g p R) :
    ENNReal.ofReal (w * s ^ 3 / Real.exp (2 * q * R)) ≤ Geometry.Collapse.ballVolume g p s := by
  let C := connectedComponentOpen (I := ThreeModel) p
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := ThreeModel) p
  let : SigmaCompactSpace C :=
    (show IsClosed (C : Set M) from isClosed_connectedComponent).sigmaCompactSpace
  let pC : C := ⟨p, mem_connectedComponent⟩
  have hgC := Geometry.Metric.riemannianMetricComplete_restrictOpen_connCompOpen g p hg
  have hball (r : ℝ) : (Subtype.val : C → M) ⁻¹' riemannianBallOf g p r =
      riemannianBallOf (g.restrictOpen C) pC r := by
    ext z
    change riemannianEDistOf g p z < _ ↔
      riemannianEDistOf (g.restrictOpen C) pC z < _
    rw [Geometry.Metric.edistOf_restrictOpen_connCompOpen]
  have hvolume (r : ℝ) : Geometry.Collapse.ballVolume (g.restrictOpen C) pC r = Geometry.Collapse.ballVolume g p r := by
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    have hm := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset g C
      (Geometry.Metric.isOpen_riemannianBallOf g p r).measurableSet
      (Geometry.Metric.edistOf_ball_subset_connCompOpen g p r)
    simpa only [hball, Geometry.Collapse.ballVolume] using hm
  have hsecC : ∀ z ∈ riemannianBallOf (g.restrictOpen C) pC R,
      SectionalBoundedBelowAt (g.restrictOpen C) z (-(q ^ 2)) := by
    intro z hz
    rw [sectionalBoundedBelowAt_restrictOpen_iff]
    rw [← hball] at hz
    exact hsec z hz
  rw [← hvolume R] at hvol
  rw [← hvolume s]
  exact ballVolume_small_of_sec _ hgC (by simp [ThreeSpace]) pC hq hs hsR hsecC hvol

theorem ballVolume_recenter_lower (g : SmoothRiemannianMetric ThreeModel M)
    (hg : RiemannianMetricComplete g) (p x : M)
    {r w s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ 5 * r / 8)
    (hx : x ∈ riemannianBallOf g p (3 * r / 8))
    (hsec : ∀ z ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g z (-(r ^ 2)⁻¹))
    (hvol : ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤ Geometry.Collapse.ballVolume g p (r / 4)) :
    ENNReal.ofReal ((4 * w / 625) * s ^ 3 / Real.exp (5 / 4)) ≤ Geometry.Collapse.ballVolume g x s := by
  exact DifferentialGeometry.Geometry.Comparison.Volume.ballVolume_recenter_near_of_sectionalBoundedBelow
    g hg (by simp [ThreeSpace]) p x hr hs hsr hx hsec hvol

end DifferentialGeometry.RicciFlow.LongTime

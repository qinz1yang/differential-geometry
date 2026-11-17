module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BallCompact
public import DifferentialGeometry.Geometry.Curvature.OuterTransferRadius
public import DifferentialGeometry.Geometry.Metric.Volume.UniformBallVolume
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open Set Filter
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section CurvRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem exists_curvatureRadius_real (g : SmoothRiemannianMetric I M) (x : M) {c : ℝ}
    (hc : 0 < c)
    (hlow : ∀ q ∈ riemannianBallOf g x c, SectionalBoundedBelowAt g q (-(c ^ 2)⁻¹))
    (hup : ¬ SectionalBoundedBelowAt g x (-(1 / 8 : ℝ))) :
    ∃ r : ℝ, 0 < r ∧ curvatureRadius g x = ENNReal.ofReal r ∧ c ≤ r ∧ r ^ 2 ≤ 8 := by
  have h1 : ENNReal.ofReal c ≤ curvatureRadius g x :=
    le_iSup_of_le c (le_iSup_of_le hc (le_iSup_of_le hlow le_rfl))
  have h2 : curvatureRadius g x ≤ ENNReal.ofReal (Real.sqrt 8) := by
    have h8 : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h8' : (8 : ℝ)⁻¹ = 1 / 8 := by norm_num
    refine curvatureRadius_le_of_not_sectionalBoundedBelowAt g (p := x) (q := x)
      (R := Real.sqrt 8) (by positivity) ?_ ?_
    · rw [riemannianEDistOf_self]
      exact zero_le
    · rw [h8, h8']
      exact hup
  have hne : curvatureRadius g x ≠ ⊤ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
  set r : ℝ := (curvatureRadius g x).toReal with hr
  have hcr : curvatureRadius g x = ENNReal.ofReal r := by
    rw [hr, ENNReal.ofReal_toReal hne]
  have hcpos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
  have hrpos : 0 < r := by
    have : 0 < curvatureRadius g x := hcpos.trans_le h1
    rw [hr]; exact ENNReal.toReal_pos this.ne' hne
  obtain ⟨hr1, hr8⟩ := curvatureRadius_bounds g x hc hlow hup hrpos hcr
  exact ⟨r, hrpos, hcr, hr1, hr8⟩

end CurvRadius

theorem exists_uniform_ball_volume (H : FiniteVolumeHyperbolicModel.{u}) (R : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧ ∀ y ∈ riemannianBallOf H.metric H.basepoint R,
      ENNReal.ofReal v ≤ DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3)
        H.Carrier H.metric (riemannianBallOf H.metric y ρ) := by
  obtain ⟨v, hv, hvol⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_le_ballVolume_of_isCompact H.metric
      (isCompact_closedBall H R) hρ
  refine ⟨v, hv, fun y hy => hvol y ?_⟩
  change riemannianEDistOf H.metric H.basepoint y ≤ ENNReal.ofReal R
  exact le_of_lt hy

end DifferentialGeometry.RicciFlow.LongTime

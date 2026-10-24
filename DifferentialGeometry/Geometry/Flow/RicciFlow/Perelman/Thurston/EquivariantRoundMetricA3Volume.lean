import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceEntropyContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FiniteTime
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA3Volume

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Measure
open MeasureTheory Filter Topology Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

theorem surfaceFlow_exists_ball_volume_lower (hdim : Module.finrank ℝ E = 2)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)) (hS : IsSolutionOn S)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ioo 0 T, ∀ (x : M) (r : ℝ), 0 < r → r ≤ ρ → r ^ 2 ≤ t →
      (∀ u ∈ Icc (t - r ^ 2) t, ∀ y,
        r ^ 4 * normSq0S (S.family.metric u) y 4 (metricRm04At (S.family.metric u) y) ≤ 1) →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 2 ≤
        riemannianVolumeMeasure I M (S.family.metric t)
          {y | riemannianEDistOf (S.family.metric t) x y < ENNReal.ofReal r} := by
  obtain ⟨κ, hκ, -, hcol⟩ := no_local_collapsing hT S hS hρ
  refine ⟨κ, hκ, fun t ht x r hr hrρ hrt hcurv => ?_⟩
  let tt : RealTimeInterval.FlowTime (RealTimeInterval.closedOpen 0 T hT) :=
    ⟨t, (⟨ht.1.le, ht.2⟩ : t ∈ Ico 0 T)⟩
  let B : FlowMetricBall S tt := ⟨x, r, hr⟩
  have hctrl : B.IsRmControlled := by
    refine ⟨fun u hu => (⟨by linarith [hu.1], lt_of_le_of_lt hu.2 ht.2⟩ : u ∈ Ico 0 T),
      fun u hu y _ => ?_⟩
    exact hcurv u hu y
  have h := (hcol tt B hrρ hctrl).2
  rw [hdim] at h
  exact h

end DifferentialGeometry.Geometry

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundary.ContinuousFillBallPerturbation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundary.ContinuousFillBoundaryIntegralBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspCurvature.CurvatureBound

@[expose] public section

open DifferentialGeometry.Geometry.Hyperbolic

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Real
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.sliceBall_acceleration
    (M : PrescribedCuspMeridianTop cores) (t : ℝ) (ht : M.exterior.start ≤ t) (s : ℝ) :
    Real.sqrt ((cores.refMetric M.model t).inner (M.sliceBall t ht s)
        (covDerivAlong (cores.refMetric M.model t) (M.sliceBall t ht)
          (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall t ht) r 1) s)
        (covDerivAlong (cores.refMetric M.model t) (M.sliceBall t ht)
          (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall t ht) r 1) s)) =
      1 / 2 * (cores.refMetric M.model t).inner (M.sliceBall t ht s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall t ht) s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall t ht) s 1) :=
  horocycle_acceleration_restrictOpen (cores.ballOpen M.model t) M.smooth M.geodesic
    (M.slice_mem_ball t ht) s

theorem PrescribedCuspMeridianTop.curvature_bound_of_metric_error
    (M : PrescribedCuspMeridianTop cores) (t : ℝ) (ht : M.exterior.start ≤ t)
    (hacc : cores.accuracy t < 1) (h12 : cores.accuracy t ≤ 1 / 12) (s : ℝ) :
    Real.sqrt ((cores.pulledMetric M.model t (M.exterior.after_cores.trans ht) hacc).inner
        (M.sliceBall t ht s)
        (riemannianCurveCurvature
          (cores.pulledMetric M.model t (M.exterior.after_cores.trans ht) hacc)
          (M.sliceBall t ht) s)
        (riemannianCurveCurvature
          (cores.pulledMetric M.model t (M.exterior.after_cores.trans ht) hacc)
          (M.sliceBall t ht) s)) ≤ 1 := by
  have ht' : cores.start ≤ t := M.exterior.after_cores.trans ht
  have hpos : 0 < cores.accuracy t := cores.accuracy_pos t ht'
  have hA : 0 ≤ 3 / 2 * (1 + 2 * cores.accuracy t) ^ 3 * cores.accuracy t := by positivity
  refine (M.sqrt_curvature_pulled_le t ht hacc hA
    (fun x u w => cores.connection_difference_ball M.model t ht' hacc (by linarith) x u w)
    (fun r => (M.sliceBall_acceleration t ht r).le) s).trans ?_
  exact curvature_constant_le_one hpos h12

theorem PrescribedCuspMeridianTop.boundary_integral_lt_pi_of_accuracy_decay
    (M : PrescribedCuspMeridianTop cores) :
    ∃ T : ℝ, ∀ (t : ℝ) (ht : M.exterior.start ≤ t), T ≤ t →
      ∀ (U : ℂ → (postStage F.observation t).Carrier) {s : Set ℂ}, IsOpen s →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ U s → Metric.closedBall (0 : ℂ) 1 ⊆ s →
      (∀ q ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (postMetric F.observation t) U q) →
      ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → φ π = φ (-π) + 1 →
      U ∘ circleMap 0 1 = loopLift (M.transported t ht) ∘ φ →
      |∫ θ in -π..π, diskMapTraceBoundaryDensity (postMetric F.observation t) U
        (loopLift (M.transported t ht)) φ θ| < π :=
  M.boundary_integral_lt_pi fun t ht hacc h12 x =>
    (M.curvature_bound_of_metric_error t ht hacc h12.le x).trans (by norm_num)

end DifferentialGeometry.RicciFlow.LongTime

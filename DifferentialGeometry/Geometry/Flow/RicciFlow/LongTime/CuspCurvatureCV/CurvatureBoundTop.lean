import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.BallPerturbationTopWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.FinalAssemblyTopWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspCurvatureCV.CurvatureBound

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

theorem PrescribedCuspMeridianTop_CPQ.sliceBall_acceleration_CV
    (M : PrescribedCuspMeridianTop_CPQ cores) (t : ℝ) (ht : M.exterior.start ≤ t) (s : ℝ) :
    Real.sqrt ((cores.refMetric_BD M.model t).inner (M.sliceBall_TBD t ht s)
        (covDerivAlong (cores.refMetric_BD M.model t) (M.sliceBall_TBD t ht)
          (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall_TBD t ht) r 1) s)
        (covDerivAlong (cores.refMetric_BD M.model t) (M.sliceBall_TBD t ht)
          (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall_TBD t ht) r 1) s)) =
      1 / 2 * (cores.refMetric_BD M.model t).inner (M.sliceBall_TBD t ht s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall_TBD t ht) s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall_TBD t ht) s 1) :=
  horocycle_acceleration_restrictOpen_CV (cores.ballOpen_BD M.model t) M.smooth M.geodesic
    (M.slice_mem_ball_TBD t ht) s

theorem PrescribedCuspMeridianTop_CPQ.curvature_bound_of_metric_error_CV
    (M : PrescribedCuspMeridianTop_CPQ cores) (t : ℝ) (ht : M.exterior.start ≤ t)
    (hacc : cores.accuracy t < 1) (h12 : cores.accuracy t ≤ 1 / 12) (s : ℝ) :
    Real.sqrt ((cores.pulledMetric_BD M.model t (M.exterior.after_cores.trans ht) hacc).inner
        (M.sliceBall_TBD t ht s)
        (riemannianCurveCurvature
          (cores.pulledMetric_BD M.model t (M.exterior.after_cores.trans ht) hacc)
          (M.sliceBall_TBD t ht) s)
        (riemannianCurveCurvature
          (cores.pulledMetric_BD M.model t (M.exterior.after_cores.trans ht) hacc)
          (M.sliceBall_TBD t ht) s)) ≤ 1 := by
  have ht' : cores.start ≤ t := M.exterior.after_cores.trans ht
  have hpos : 0 < cores.accuracy t := cores.accuracy_pos t ht'
  have hA : 0 ≤ 3 / 2 * (1 + 2 * cores.accuracy t) ^ 3 * cores.accuracy t := by positivity
  refine (M.sqrt_curvature_pulled_le_TBD t ht hacc hA
    (fun x u w => cores.connection_difference_ball_CV M.model t ht' hacc (by linarith) x u w)
    (fun r => (M.sliceBall_acceleration_CV t ht r).le) s).trans ?_
  exact curvature_constant_le_one_CV hpos h12

theorem PrescribedCuspMeridianTop_CPQ.boundary_integral_lt_pi_unconditional_CV
    (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T : ℝ, ∀ (t : ℝ) (ht : M.exterior.start ≤ t), T ≤ t →
      ∀ (U : ℂ → (postStage F.observation t).Carrier) {s : Set ℂ}, IsOpen s →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ U s → Metric.closedBall (0 : ℂ) 1 ⊆ s →
      (∀ q ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (postMetric F.observation t) U q) →
      ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → φ π = φ (-π) + 1 →
      U ∘ circleMap 0 1 = loopLift (M.transported t ht) ∘ φ →
      |∫ θ in -π..π, diskMapTraceBoundaryDensity (postMetric F.observation t) U
        (loopLift (M.transported t ht)) φ θ| < π :=
  M.boundary_integral_lt_pi_TBD fun t ht hacc h12 x =>
    (M.curvature_bound_of_metric_error_CV t ht hacc h12.le x).trans (by norm_num)

end DifferentialGeometry.RicciFlow.LongTime
